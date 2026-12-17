#!/usr/bin/env python3
"""Board-sync check for holes-graph.json / holes-edges.txt / HOLES.md.

Prefer `python3 scripts/build_holes.py` and `python3 scripts/check_board_view.py`
as the live engine (ported from Ananova–Cont on 2026-12-02). This script still
checks catalog consistency:

  * a done or open node has an unsatisfied hard predecessor,
  * an edge names an unknown node,
  * a hard edge of holes-graph.json is missing from holes-edges.txt,
  * a node with a HOLES.md table row disagrees with it on status.
"""
import json, re, sys, os
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
g = json.load(open(os.path.join(root, "holes-graph.json")))
N = {n["id"]: n for n in g["nodes"]}
bad = []
for e in g["edges"]:
    for k in ("from", "to"):
        if e[k] not in N:
            bad.append(f"unknown node in edge: {e['from']} --> {e['to']}")
for e in g["edges"]:
    if e.get("kind") != "soft" and e["from"] in N and e["to"] in N:
        src, dst = N[e["from"]], N[e["to"]]
        if dst["status"] in ("done", "open") and src["status"] != "done":
            bad.append(f"{dst['status']} node {dst['id']} has unsatisfied hard predecessor {src['id']}")
txt = open(os.path.join(root, "holes-edges.txt")).read()
lines = set(l.strip() for l in txt.split("\n"))
for e in g["edges"]:
    if e.get("kind") != "soft" and f"{e['from']} --> {e['to']}" not in lines:
        bad.append(f"hard edge missing from holes-edges.txt: {e['from']} --> {e['to']}")
md = open(os.path.join(root, "HOLES.md")).read()
# New format: | status | `id` |
# Legacy format: | `id` | ... (**done**
for l in md.split("\n"):
    m = re.match(r"\| (open|blocked|provisional|done|idk) \| `([^`]+)` \|", l)
    if m and m.group(2) in N:
        if N[m.group(2)].get("status") != m.group(1):
            bad.append(f"HOLES.md row for {m.group(2)} disagrees with status {N[m.group(2)].get('status')}")
        continue
    m = re.match(r"\| `([^`]+)` \|", l)
    if m and m.group(1) in N:
        st = N[m.group(1)].get("status")
        says_done = "(**done**" in l
        if says_done != (st == "done") and ("**blocked**" in l or "**open**" in l or says_done):
            bad.append(f"HOLES.md row for {m.group(1)} disagrees with status {st}")
for b in bad:
    print("BOARD CHECK FAIL:", b)
print(f"board check: {len(bad)} problem(s); done={sum(1 for n in N.values() if n.get('status')=='done')}")
sys.exit(1 if bad else 0)
