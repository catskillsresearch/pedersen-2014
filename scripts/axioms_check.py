#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
# Released under Apache-2.0 license as described in file LICENSE.
"""Optional axiom check for the ComparativeExpectations holes board.

After a successful `lake build`, try `#print axioms` for board nodes whose `id`
is a declaration in the node's `file`. Results go to holes-axioms.json. Nodes
that cannot be resolved are omitted and the board falls back to
holes-verified.json plus the hard-edge rule.

    python3 scripts/axioms_check.py
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIB = "ComparativeExpectations"
OUT = ROOT / "holes-axioms.json"
GRAPH = ROOT / "holes-graph.json"
LEAN_FILE = ROOT / ".lake" / "axioms" / "Axioms.lean"

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|def|abbrev|structure|instance|class)\s+([^\s:({\[]+)",
    re.M,
)
DEP_RE = re.compile(r"^'(.+?)' depends on axioms: \[([^\]]*)\]", re.M)
NONE_RE = re.compile(r"^'(.+?)' does not depend on any axioms", re.M)


def module_of(file: str) -> str | None:
    if not file or not file.endswith(".lean"):
        return None
    p = Path(file)
    if p.parts[0] != LIB:
        return None
    return ".".join((LIB,) + p.with_suffix("").parts[1:])


NS_RE = re.compile(r"^\s*namespace\s+([^\s]+)", re.M)


def decl_table(text: str) -> dict[str, tuple[str, str]]:
    """decl name -> (kind, enclosing namespace), tracking `namespace X` / `section` / `end`.

    The enclosing namespace (e.g. `ComparativeExpectations`) is needed because a board id names the
    declaration as written (`tpB_coherent_colors_formula2_demand`), not its full name.
    """
    stack: list[tuple[str, str]] = []  # ("ns", segment) or ("sec", "")
    table: dict[str, tuple[str, str]] = {}
    for line in text.split("\n"):
        m = re.match(r"\s*namespace\s+(\S+)", line)
        if m:
            for seg in m.group(1).split("."):
                stack.append(("ns", seg))
            continue
        # `@[expose] public section` (module system) is a section too; otherwise its `end`
        # would pop the enclosing namespace and misname later declarations.
        m = re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:(?:public|private)\s+)?section(\s+\S+)?\s*$", line)
        if m:
            stack.append(("sec", (m.group(1) or "").strip()))
            continue
        m = re.match(r"\s*end(\s+(\S+))?\s*$", line)
        if m:
            name = m.group(2)
            if name is None:
                if stack:
                    stack.pop()
            else:
                for _ in name.split("."):
                    if stack:
                        stack.pop()
            continue
        m = DECL_RE.match(line)
        if m:
            ns = ".".join(seg for kind, seg in stack if kind == "ns")
            table.setdefault(m.group(2), (m.group(1), ns))
    return table


def resolve_nodes():
    G = json.loads(GRAPH.read_text(encoding="utf-8"))
    # Also check nodes that build_holes.py will register from their file headers, so a
    # new stub has its axioms (and sorryAx) recorded on the run that adds it.
    sys.path.insert(0, str(ROOT / "scripts"))
    from build_holes import discover_header_nodes
    nodes, _ = discover_header_nodes(G["nodes"], G["edges"])
    cache: dict[str, set[str]] = {}
    out = []  # (board id, fully qualified Lean name, module)
    for n in nodes:
        f = n.get("file") or ""
        path = ROOT / f
        if not path.is_file():
            continue
        if f not in cache:
            text = path.read_text(encoding="utf-8", errors="replace")
            cache[f] = decl_table(text)
        nid = n["id"]
        # exact id, or last dotted/underscore segment matching a decl
        candidates = [nid]
        if "." in nid:
            candidates.append(nid.split(".")[-1])
        name = next((c for c in candidates if c in cache[f]), None)
        if not name:
            continue
        mod = module_of(f)
        if not mod:
            continue
        kind, ns = cache[f][name]
        out.append((nid, f"{ns}.{name}" if ns else f"{LIB}.{name}", mod, kind))
    return out


def main():
    resolved = resolve_nodes()
    if not resolved:
        print("axioms: no board nodes resolved to Lean declarations; skipped")
        return
    LEAN_FILE.parent.mkdir(parents=True, exist_ok=True)
    mods = sorted({r[2] for r in resolved})
    lines = [f"import {m}" for m in mods] + ["", "set_option maxErrors 100000", ""]
    lines += [f"#print axioms {r[1]}" for r in resolved]
    LEAN_FILE.write_text("\n".join(lines) + "\n", encoding="utf-8")
    res = subprocess.run(
        ["lake", "env", "lean", str(LEAN_FILE)],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    text = res.stdout + res.stderr
    found: dict[str, list[str]] = {}
    for m in DEP_RE.finditer(text):
        found[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in NONE_RE.finditer(text):
        found[m.group(1)] = []
    axioms = {r[0]: found[r[1]] for r in resolved if r[1] in found}
    kinds = {r[0]: r[3] for r in resolved if r[1] in found}
    missing = [r[0] for r in resolved if r[1] not in found]
    OUT.write_text(
        json.dumps({
            "generated": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "axioms": axioms,
            "kinds": kinds,
        }, indent=1, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    clean = sum(1 for a in axioms.values() if "sorryAx" not in a)
    print(
        f"axioms: {len(axioms)}/{len(resolved)} resolvable nodes checked, "
        f"{clean} sorry-free, {len(missing)} unresolved "
        f"({len(resolved)} of the board mapped to a declaration)"
    )
    if res.returncode != 0 and not axioms:
        print(text[-2000:], file=sys.stderr)
        sys.exit(res.returncode)


if __name__ == "__main__":
    main()
