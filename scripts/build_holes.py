#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
# Released under Apache-2.0 license as described in file LICENSE.
"""Build the proof-hole board for the ComparativeExpectations (Pedersen 2014) formalization.

Ported from the WeakPathwiseIto / Ananova–Cont 2026 board (scripts/build_holes.py),
including the transitive-blocked rule: a node is open only when every hard
predecessor is done (followed transitively). Soft edges are drawn but do not
affect status.

The node catalog, labels, files, details, and hard/soft edges come from the
ComparativeExpectations board catalog (holes-graph.json, tracked in git). They are not rediscovered from Lean
module imports, because this formalization's prove-first order is the paper's
logical dependency graph (infra tips, fidelity gaps), not the Lean import graph.
Verification state is the node-id list in holes-verified.json (seeded from the
done marks at the time of the port).

Status:
  * done     = listed in holes-verified.json, and every hard predecessor is done;
  * open     = not done and every hard predecessor is done (green); a
               startStep in the catalog is optional guidance;
  * blocked  = some hard predecessor is not done;
  * provisional = the declaration checks and has no sorry of its own, but it
                  is not done: it is waiting on a hard predecessor, or its only
                  non-standard axiom is sorryAx from a lemma it calls.
                  Hidden with the done nodes;
  * idk      = pinned "Blocked (IDK)": English audit stopped (don't-understand);
                not open work. Set node flag `"idk": true` in the catalog.

Outputs: HOLES.md, holes-graph.json, holes-edges.txt, and the JSON embedded
into holes.html.

    python3 scripts/axioms_check.py   # optional, after lake build
    python3 scripts/build_holes.py
    scripts/serve_holes.sh            # http://127.0.0.1:8772/holes.html
"""
from __future__ import annotations

import json
import re
from collections import Counter, defaultdict
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIB = "ComparativeExpectations"
LEAN_ROOT = ROOT / LIB
OUT_JSON = ROOT / "holes-graph.json"
OUT_HTML = ROOT / "holes.html"
OUT_MD = ROOT / "HOLES.md"
OUT_EDGES = ROOT / "holes-edges.txt"
AXIOMS_JSON = ROOT / "holes-axioms.json"
VERIFIED_JSON = ROOT / "holes-verified.json"
HTML_EMBED_MARKER = "/*HOLES_GRAPH_JSON*/"

SORRY_RE = re.compile(r"(?<![A-Za-z0-9_])sorry(?![A-Za-z0-9_])")
STATUSES = ("open", "blocked", "provisional", "done", "idk")
PAPER = ("Comparative Expectations (Arthur Paul Pedersen, Studia Logica 102 (2014), 811-848), "
         "formalized in Lean 4)")
TAG = "TRANSITIVE-BLOCKED"
IDK_TAG = "BLOCKED (IDK). "
SECTION_TITLES = {
    1: "Section 1: Formal preliminaries (Basic)",
    2: "Section 2: De Finetti's criterion of coherence (DeFinetti)",
    3: "Section 3: Coherent comparative previsions (Previsions)",
    4: "Section 4: Coherent comparative expectations (Expectations)",
    5: "Section 5: Fundamental Theorem of Comparative Expectations (Fundamental)",
    6: "Section 6: Discussion and Numerical Representation Theorem (Representation)",
}
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def load_verified() -> set[str]:
    if not VERIFIED_JSON.exists():
        raise SystemExit(f"missing {VERIFIED_JSON}; seed it from the previous done set")
    data = json.loads(VERIFIED_JSON.read_text(encoding="utf-8"))
    return set(data.get("verified") or data.get("ids") or [])


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def repo_sorry_count() -> int:
    total = 0
    if not LEAN_ROOT.exists():
        return 0
    files = list(LEAN_ROOT.rglob("*.lean"))
    if (ROOT / (LIB + ".lean")).is_file():
        files.append(ROOT / (LIB + ".lean"))
    for p in files:
        text = strip_lean_comments(p.read_text(encoding="utf-8", errors="replace"))
        total += len(SORRY_RE.findall(text))
    return total


KINDS = ("goal", "infra", "fid", "audit")


def kind_of(nid: str, stored: str | None = None) -> str:
    # ComparativeExpectations: the catalog records each node's kind explicitly
    # (paper results are goals; definitions and auxiliary lemmas are infra).
    if stored in KINDS:
        return stored
    if nid.startswith("infra_"):
        return "infra"
    if nid.startswith("fid_"):
        return "fid"
    if nid.startswith("audit_"):
        return "audit"
    return "goal"


def strip_status_tag(detail: str) -> str:
    if not detail:
        return ""
    detail = re.sub(r"^" + TAG + r" on [^.]+\. ", "", detail)
    if detail.startswith(IDK_TAG):
        detail = detail[len(IDK_TAG):]
    return detail


HIDDEN_STATUSES = {"done", "provisional"}


def hide_done_columns(nodes, edges):
    """Board columns of the Hide Done view, ALAP layout (Lars, Dec 2).

    Show open/blocked nodes; contract hard edges through hidden nodes.
    ASAP depth = longest path from a source (column 1 = no shown predecessor).  Each node is then
    placed exactly one column before its earliest-column dependent (as late as possible); a node
    with no dependent keeps its ASAP column.  Column 1 is the frontier.  Returns {id: column}.
    """
    shown = {n["id"] for n in nodes if n["status"] not in HIDDEN_STATUSES}
    succ = defaultdict(list)
    for e in edges:
        if e.get("kind") == "soft":
            continue
        succ[e["from"]].append(e["to"])
    ssucc = {u: set() for u in shown}
    for u in shown:
        seen, stack = set(), list(succ[u])
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            if v in shown:
                if v != u:
                    ssucc[u].add(v)
            else:
                stack.extend(succ[v])
    spred = {v: set() for v in shown}
    for u, vs in ssucc.items():
        for v in vs:
            spred[v].add(u)
    asap, alap = {}, {}

    def early(v):
        if v not in asap:
            asap[v] = 1
            asap[v] = 1 + max((early(u) for u in spred[v]), default=0)
        return asap[v]

    def late(v):
        if v not in alap:
            alap[v] = min(late(w) for w in ssucc[v]) - 1 if ssucc[v] else early(v)
        return alap[v]

    return {v: max(early(v), late(v)) for v in shown}


# --- Node discovery and own-sorry detection from the Lean sources (Dec 15, 2026) ---
# A board node's own sorry count is computed from its declaration in its 'file'
# (comments stripped), not carried over from the previous holes-graph.json.  A new
# node is registered from its file header: a Lean file AEC/SectionN/<id>.lean (aec convention; unused here) whose
# module doc has "- result:" and "- step:" lines and which declares theorem/lemma <id> is added to
# the catalog if it is not already there.  Its hard edges come from the sources: an
# edge new -> P when P's declaration mentions <id> (or P's file imports the new module
# and holds exactly one node), and Q -> new when the new declaration mentions node Q.

DECL_HEAD_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|def|abbrev|structure|instance|class|inductive)\s+([^\s:({\[]+)")
DECL_STOP_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(?:(?:theorem|lemma|def|abbrev|structure|instance|class|inductive|opaque)\b|end\b|"
    r"namespace\b|section\b)")
_SRC_CACHE: dict[str, str] = {}


def _stripped_source(file: str) -> str | None:
    if not file:
        return None
    if file not in _SRC_CACHE:
        p = ROOT / file
        if not p.is_file():
            return None
        _SRC_CACHE[file] = strip_lean_comments(p.read_text(encoding="utf-8", errors="replace"))
    return _SRC_CACHE[file]


def decl_body(nid: str, file: str) -> str | None:
    """Text of declaration nid in file (comments stripped), up to the next top-level item."""
    text = _stripped_source(file)
    if text is None:
        return None
    names = [nid] + ([nid.split(".")[-1]] if "." in nid else [])
    for name in names:
        for m in DECL_HEAD_RE.finditer(text):
            if m.group(2) == name:
                rest = text[m.end():]
                m2 = DECL_STOP_RE.search(rest)
                return rest[: m2.start()] if m2 else rest
    return None


def own_sorry_count(nid: str, file: str) -> int | None:
    body = decl_body(nid, file)
    return None if body is None else len(SORRY_RE.findall(body))


HEADER_FIELD_RE = re.compile(r"(?m)^- (result|source|step|excerpt):\s*(.*)$")


def _module(file: str) -> str:
    return ".".join(Path(file).with_suffix("").parts)


def discover_header_nodes(raw_nodes: list[dict], raw_edges: list[dict]):
    known = {n["id"] for n in raw_nodes}
    new_nodes: list[dict] = []
    for p in sorted(LEAN_ROOT.rglob("*.lean")):
        nid = p.stem
        if nid in known:
            continue
        raw = p.read_text(encoding="utf-8", errors="replace")
        doc = re.search(r"/-!(.*?)-/", raw, flags=re.S)
        if not doc:
            continue
        fields = dict(HEADER_FIELD_RE.findall(doc.group(1)))
        if not fields.get("result") or not fields.get("step"):
            continue
        file = str(p.relative_to(ROOT))
        text = _stripped_source(file) or ""
        # Only proof obligations (theorem/lemma) are registered automatically; a def or
        # structure needs a holes-verified.json entry and is added to the catalog by hand.
        if not any(m.group(2) == nid and m.group(1) in ("theorem", "lemma")
                   for m in DECL_HEAD_RE.finditer(text)):
            continue
        sec = re.match(r"Section(\d+)$", p.parent.name)
        result = fields["result"].split(",")[0].strip()
        step = fields["step"].strip().rstrip(".")
        new_nodes.append({
            "id": nid,
            "label": f"{result}: {step}",
            "section": int(sec.group(1)) if sec else None,
            "file": file,
            "detail": fields.get("excerpt") or fields.get("source") or "",
            "path": "main",
            "status": "open",
            "fromHeader": True,
        })
    nodes = raw_nodes + new_nodes
    have = {(e["from"], e["to"]) for e in raw_edges}
    edges = list(raw_edges)
    files_nodes: dict[str, list[str]] = defaultdict(list)
    for n in nodes:
        if n.get("file"):
            files_nodes[n["file"]].append(n["id"])
    ids = {n["id"] for n in nodes}
    for n in [x for x in nodes if x.get("fromHeader")]:
        nid, mod = n["id"], _module(n["file"])
        word = re.compile(r"(?<![A-Za-z0-9_.])" + re.escape(nid) + r"(?![A-Za-z0-9_'])")
        for m in nodes:
            if m["id"] == nid or not m.get("file"):
                continue
            body = decl_body(m["id"], m["file"]) or ""
            src = (ROOT / m["file"]).read_text(encoding="utf-8", errors="replace") \
                if (ROOT / m["file"]).is_file() else ""
            imports = re.search(r"(?m)^(?:public )?import " + re.escape(mod) + r"\s*$", src)
            if word.search(body) or (imports and len(files_nodes[m["file"]]) == 1):
                if (nid, m["id"]) not in have:
                    edges.append({"from": nid, "to": m["id"], "kind": "hard"})
                    have.add((nid, m["id"]))
        body = decl_body(nid, n["file"]) or ""
        for tok in set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", body)):
            if tok in ids and tok != nid and (tok, nid) not in have \
                    and (nid, tok) not in have:
                edges.append({"from": tok, "to": nid, "kind": "hard"})
                have.add((tok, nid))
    for n in new_nodes:
        print("board: registered new node from its file header:", n["id"])
    return nodes, edges


def build():
    if not OUT_JSON.exists():
        raise SystemExit(f"missing {OUT_JSON}; the ComparativeExpectations board catalog is required")
    prev = json.loads(OUT_JSON.read_text(encoding="utf-8"))
    raw_nodes = prev["nodes"]
    raw_edges = prev["edges"]
    raw_nodes, raw_edges = discover_header_nodes(raw_nodes, raw_edges)
    verified = load_verified()
    axioms: dict[str, list[str]] = {}
    kinds: dict[str, str] = {}
    if AXIOMS_JSON.exists():
        _ax = json.loads(AXIOMS_JSON.read_text(encoding="utf-8"))
        axioms = _ax.get("axioms", {})
        kinds = _ax.get("kinds", {})

    nodes: dict[str, dict] = {}
    for n in raw_nodes:
        i = n["id"]
        node = dict(n)  # preserve label, section, file, detail, path, flags, …
        node["kind"] = kind_of(i, n.get("kind"))
        node["paperGoal"] = node["kind"] == "goal"
        node["paper"] = node.get("label") or i
        node["sectionTitle"] = (
            SECTION_TITLES.get(node["section"], f"Section {node['section']}")
            if node.get("section") not in (None, "") else ""
        )
        node["verified"] = i in verified
        own = own_sorry_count(i, node.get("file") or "")
        # Own sorry from the declaration in its file; the stored value is kept only
        # for a node whose declaration cannot be located.
        node["sorryCount"] = own if own is not None else (node.get("sorryCount") or 0)
        node.pop("fromHeader", None)
        node["holes"] = node.get("holes") or []
        node.pop("retiredBlocker", None)
        if node.get("status") == "retired":
            node["status"] = "blocked"
        if i in axioms:
            node["axioms"] = axioms[i]
            node["declKind"] = kinds.get(i)
        nodes[i] = node

    hard_preds: dict[str, set[str]] = defaultdict(set)
    soft_edges: list[tuple[str, str]] = []
    hard_edges: list[tuple[str, str]] = []
    for e in raw_edges:
        a, b = e["from"], e["to"]
        kind = e.get("kind") or "hard"
        if kind == "soft":
            soft_edges.append((a, b, e.get("note")))
        else:
            hard_preds[b].add(a)
            hard_edges.append((a, b, e.get("note"), kind))

    status: dict[str, str] = {}
    memo_done: dict[str, bool] = {}

    def is_done(i: str, stack: tuple[str, ...] = ()) -> bool:
        if i in memo_done:
            return memo_done[i]
        if i not in nodes:
            memo_done[i] = False
            return False
        # Axiom-checked nodes with no sorryAx are done once deps are done,
        # even if not (yet) in the VERIFIED list.
        ax = nodes[i].get("axioms")
        # A node whose declaration depends on sorryAx or a non-standard axiom is
        # never done, even if listed in VERIFIED.
        if ax is not None and not set(ax) <= STANDARD_AXIOMS:
            memo_done[i] = False
            return False
        # Axiom-clean *theorems* count as verified without a VERIFIED entry; an
        # axiom-clean def/structure (e.g. a Prop-valued statement) does not.
        axiom_ok = (ax is not None and nodes[i].get("declKind") in ("theorem", "lemma"))
        if i not in verified and not axiom_ok:
            memo_done[i] = False
            return False
        if i in stack:
            memo_done[i] = False
            return False
        ok = all(is_done(p, stack + (i,)) for p in hard_preds[i])
        memo_done[i] = ok
        return ok

    for i, n in nodes.items():
        if is_done(i):
            status[i] = "done"
        else:
            preds_done = all(is_done(p) for p in hard_preds[i])
            status[i] = "open" if preds_done else "blocked"

    # Provisional: the proof checks and has no sorry of its own, but it is not
    # done. That includes a finished proof whose only extra axiom is sorryAx
    # inherited from a lemma it calls. Those stay off the board with the done nodes.
    inherited_axioms = STANDARD_AXIOMS | {"sorryAx"}
    for i, n in nodes.items():
        if status[i] not in ("open", "blocked"):
            continue
        ax = n.get("axioms")
        clean = ax is None or set(ax) <= STANDARD_AXIOMS
        own_sorry = n["sorryCount"] != 0
        checks = ax is not None and n.get("declKind") in ("theorem", "lemma")
        if own_sorry or not checks:
            if status[i] == "blocked" and not own_sorry and clean and i in verified:
                status[i] = "provisional"
            continue
        inherited = set(ax) <= inherited_axioms and "sorryAx" in set(ax)
        if status[i] == "blocked" and clean:
            status[i] = "provisional"
        elif inherited:
            status[i] = "provisional"

    # Pinned Blocked (IDK): English audit stopped; keep out of the open queue.
    for i, n in nodes.items():
        if n.get("idk") and status[i] != "done":
            status[i] = "idk"

    prev_status = {n["id"]: n.get("status") for n in raw_nodes}
    PROV_TAG = "PROVISIONAL (proof checks, no sorry of its own; waiting on dependencies or a sorry lemma). "

    for i, n in nodes.items():
        n["status"] = status[i]
        n["deps"] = sorted(hard_preds[i])
        n["blockers"] = (
            [] if status[i] == "done" else
            sorted(d for d in hard_preds[i] if not is_done(d))
        )
        detail = strip_status_tag(n.get("detail") or "")
        old_prov = "PROVISIONAL (verified or axiom-clean; waiting on dependencies). "
        for tag in (PROV_TAG, old_prov):
            while detail.startswith(tag):
                detail = detail[len(tag):]
        if status[i] == "idk":
            n["detail"] = IDK_TAG + detail
        elif status[i] == "blocked" and n["blockers"] and prev_status.get(i) == "open":
            n["detail"] = (
                f"{TAG} on {', '.join(n['blockers'])}. " + detail
            )
        elif status[i] == "provisional":
            n["detail"] = (
                PROV_TAG + detail
            )
        else:
            n["detail"] = detail

    counts = {s: sum(1 for n in nodes.values() if n["status"] == s) for s in STATUSES}
    goal_ids = [i for i, n in nodes.items() if n["kind"] == "goal"]
    infra_ids = [i for i, n in nodes.items() if n["kind"] != "goal"]
    def subcounts(ids):
        return {s: sum(1 for i in ids if nodes[i]["status"] == s) for s in STATUSES}

    goal_counts = subcounts(goal_ids)
    sub_counts = subcounts(infra_ids)

    edges_out = []
    for a, b, note, kind in hard_edges:
        e = {"from": a, "to": b, "kind": kind or "hard"}
        if note:
            e["note"] = note
        edges_out.append(e)
    for a, b, note in soft_edges:
        e = {"from": a, "to": b, "kind": "soft"}
        if note:
            e["note"] = note
        edges_out.append(e)

    flipped = []
    for i, n in nodes.items():
        old, new = prev_status.get(i), n["status"]
        if old != new:
            flipped.append({"id": i, "from": old, "to": new})

    notes = list(prev.get("notes") or [])
    port_note = (
        "Board engine ported from ../aec (2026-12-16), itself ported from Ananova-Cont / "
        "WeakPathwiseIto: scripts/build_holes.py recomputes status from the transitive "
        "hard-predecessor graph. Labels, files, details, and hard/soft edges are the "
        "ComparativeExpectations catalog in holes-graph.json. Verification state is "
        "holes-verified.json plus holes-axioms.json. Statement-level notes are in "
        "formalization.md. Serve with scripts/serve_holes.sh "
        "(default http://127.0.0.1:8772/holes.html)."
    )
    if port_note not in notes:
        notes = [port_note] + notes

    # Difficulty scores (holes-difficulty.json: id -> {score, tier, tierName, reason, features}).
    DIFF_JSON = ROOT / "holes-difficulty.json"
    difficulty_counts = {}
    if DIFF_JSON.exists():
        dd = json.loads(DIFF_JSON.read_text(encoding="utf-8"))
        for i, n in nodes.items():
            if n["status"] in ("open", "blocked", "idk"):
                if i in dd:
                    n["difficulty"] = dd[i]
                else:
                    print("warning: no difficulty entry for", n["status"], i)
        tiers = ("T1", "T2", "T3", "T4", "T5")
        difficulty_counts = {
            s: {t: sum(1 for n in nodes.values()
                       if n["status"] == s and n.get("difficulty", {}).get("tier") == t)
                for t in tiers}
            for s in ("open", "blocked", "idk")}

    return {
        "updated": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "paper": PAPER,
        "sorryCount": repo_sorry_count(),
        "doneCount": counts["done"],
        "counts": counts,
        "goalCounts": goal_counts,
        "subgoalCounts": sub_counts,
        "legend": {
            "open": "Every hard predecessor is done (a recorded start step is optional)",
            "blocked": "Waiting on a hard predecessor that is not done (transitive)",
            "provisional": "Proof checks and has no sorry of its own; waiting on unfinished dependencies or on sorryAx from a lemma it calls. Hidden with done nodes",
            "done": "Listed in holes-verified.json and every hard predecessor is done",
            "idk": "Blocked (IDK): English audit stopped (don't-understand); pinned via catalog flag idk=true",
        },
        "notes": notes,
        "statusChanges": flipped,
        "difficultyCounts": difficulty_counts,
        "nodes": [nodes[i] for i in sorted(nodes)],
        "edges": edges_out,
    }


def write_md(data):
    nodes = data["nodes"]
    c = data["counts"]
    by = {n["id"]: n for n in nodes}
    L = [
        "# Proof holes (ComparativeExpectations / Pedersen 2014)",
        "",
        "A **done** node is verified or axiom-clean with its hard prerequisites satisfied. "
        "An unfinished tip is **open** (green) when all its hard prerequisites are satisfied; "
        "a recorded first step is optional guidance. Difficulty "
        "scores are a heuristic for choosing among open tasks; they do not determine readiness. "
        "Soft edges do not affect status. Statement-level notes and deviations from the paper are in [`formalization.md`](formalization.md)."
        "",
        "",
        f"**Updated:** {data['updated']}\\",
        f"**`sorry` tokens in `ComparativeExpectations/` and `ComparativeExpectations.lean`:** {data['sorryCount']} · "
        f"{c.get('open', 0)} open · {c.get('blocked', 0)} blocked · "
        f"{c.get('idk', 0)} idk · "
        f"{c.get('done', 0)} done + {c.get('provisional', 0)} provisional · "
        f"{len(nodes)} nodes.",
        "",
        "**Live board:** [`holes.html`](holes.html) (graph embedded; or "
        "`scripts/serve_holes.sh` → http://127.0.0.1:8772/holes.html).",
        "",
        "```bash",
        "python3 scripts/axioms_check.py  # optional, after lake build → holes-axioms.json",
        "python3 scripts/build_holes.py   # refreshes HOLES.md, holes-graph.json, holes-edges.txt, holes.html",
        "python3 scripts/check_board_view.py",
        "scripts/serve_holes.sh           # http://127.0.0.1:8772/holes.html",
        "```",
        "",
        "## Status changes on last rebuild",
        "",
    ]
    ch = data.get("statusChanges") or []
    if ch:
        L += ["| Id | Was | Now |", "|---|---|---|"]
        for x in ch:
            L.append(f"| `{x['id']}` | {x['from']} | {x['to']} |")
    else:
        L.append("_None._")
    L += ["", "## Open now", ""]
    opens = [n for n in nodes if n["status"] == "open"]
    if opens:
        L += ["| Node | Kind | Label | File | Start here | Blocked by |",
              "|---|---|---|---|---|---|"]
        for n in opens:
            L.append(
                f"| `{n['id']}` | {n['kind']} | {n.get('label') or ''} | "
                f"`{n.get('file') or '—'}` | {n.get('startStep') or ''} | "
                f"{', '.join('`'+b+'`' for b in n.get('blockers') or [])} |"
            )
    else:
        L.append("_None._")
    L += ["", "## Blocked (IDK)", ""]
    idks = [n for n in nodes if n["status"] == "idk"]
    if idks:
        L += ["| Node | Kind | Label | File | Detail |", "|---|---|---|---|---|"]
        for n in idks:
            det = (n.get("detail") or "").replace("|", "\\|")
            if len(det) > 160:
                det = det[:157] + "..."
            L.append(
                f"| `{n['id']}` | {n['kind']} | {n.get('label') or ''} | "
                f"`{n.get('file') or '—'}` | {det} |"
            )
    else:
        L.append("_None._")
    L += ["", "## Paper results", "",
          "A done row certifies the Lean statement at the scope shown; see "
          "[formalization.md](formalization.md) for statement-level notes and deviations "
          "from the paper.", ""]
    L += ["| Status | Node | Label | File | Blocked by |", "|---|---|---|---|---|"]
    for n in nodes:
        if n["kind"] == "goal":
            L.append(
                f"| {n['status']} | `{n['id']}` | {n.get('label') or ''} | "
                f"`{n.get('file') or '—'}` | "
                f"{', '.join('`'+b+'`' for b in n.get('blockers') or [])} |"
            )
    # sections
    L += ["", "## All nodes by section", ""]
    def sec_key(s):
        try:
            return (0, int(s))
        except (TypeError, ValueError):
            return (1, str(s))
    sections = sorted({n.get("section") for n in nodes if n.get("section") is not None},
                      key=sec_key)
    for sec in sections:
        group = [n for n in nodes if n.get("section") == sec]
        L += [f"### {SECTION_TITLES.get(sec, "Section " + str(sec))}", ""]
        L += ["| Status | Node | Kind | Label | Blocked by |", "|---|---|---|---|---|"]
        for n in group:
            L.append(
                f"| {n['status']} | `{n['id']}` | {n['kind']} | {n.get('label') or ''} | "
                f"{', '.join('`'+b+'`' for b in n.get('blockers') or [])} |"
            )
        L.append("")
    OUT_MD.write_text("\n".join(L) + "\n", encoding="utf-8")


def write_edges(data):
    hard = [e for e in data["edges"] if e.get("kind") != "soft"]
    soft = [e for e in data["edges"] if e.get("kind") == "soft"]
    L = [
        f"# Nodes: (see holes-graph.json)  Hard edges: {len(hard)}  Soft edges: {len(soft)}",
        "# Convention: FROM --> TO means the English proof of TO requires FROM.",
        "# Status uses hard edges only, transitively. Regenerated by scripts/build_holes.py.",
        "",
    ]
    for e in sorted(hard, key=lambda e: (e["from"], e["to"])):
        L.append(f"{e['from']} --> {e['to']}")
    if soft:
        L.append("")
        L.append("# Soft edges (drawn, not used for status)")
        for e in sorted(soft, key=lambda e: (e["from"], e["to"])):
            L.append(f"# soft: {e['from']} --> {e['to']}")
    OUT_EDGES.write_text("\n".join(L) + "\n", encoding="utf-8")


def embed_html(data):
    if not OUT_HTML.exists():
        raise SystemExit("holes.html is missing; copy the viewer template first")
    html = OUT_HTML.read_text(encoding="utf-8")
    pat = re.compile(r"const EMBEDDED_HOLES_GRAPH = .*?; " + re.escape(HTML_EMBED_MARKER), re.S)
    blob = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    new = f"const EMBEDDED_HOLES_GRAPH = {blob}; {HTML_EMBED_MARKER}"
    html, k = pat.subn(lambda _m: new, html)
    if k != 1:
        raise SystemExit(f"holes.html: embed marker not found or not unique (k={k})")
    OUT_HTML.write_text(html, encoding="utf-8")


def main():
    data = build()
    cols = hide_done_columns(data["nodes"], data["edges"])
    for n in data["nodes"]:
        if n["id"] in cols:
            n["column"] = cols[n["id"]]
    by_id = {n["id"]: n for n in data["nodes"]}
    def open_cols(exclude_remaining: bool) -> dict[str, int]:
        return {
            i: c for i, c in cols.items()
            if by_id.get(i, {}).get("status") == "open"
            and (not exclude_remaining or not i.endswith("_remaining"))
        }
    oc = open_cols(True) or open_cols(False)
    if oc:
        m = min(oc.values())
        data["frontier"] = sorted(i for i, c in oc.items() if c == m)
    else:
        data["frontier"] = []
    data["columnCount"] = max(cols.values(), default=0)
    OUT_JSON.write_text(json.dumps(data, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    write_md(data)
    write_edges(data)
    embed_html(data)
    c = data["counts"]
    g, sc = data["goalCounts"], data["subgoalCounts"]
    print(
        f"{sum(1 for n in data['nodes'] if n['kind']=='goal')} paper results, "
        f"{sum(1 for n in data['nodes'] if n['kind']!='goal')} infra/fid/audit, "
        f"{data['sorryCount']} sorry; "
        f"all {c['open']} open / {c['blocked']} blocked / "
        f"{c.get('idk', 0)} idk / "
        f"{c['done']} done + {c['provisional']} provisional; "
        f"goals {g['open']} open / {g['blocked']} blocked / {g['done']} done; "
        f"infra {sc['open']} open / {sc['blocked']} blocked / {sc['done']} done"
    )
    ch = data.get("statusChanges") or []
    print(f"status changes vs previous catalog: {len(ch)}")
    for x in ch:
        print(f"  {x['from']} -> {x['to']}: {x['id']}")


if __name__ == "__main__":
    main()
