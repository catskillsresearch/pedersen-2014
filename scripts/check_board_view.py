#!/usr/bin/env python3
"""Check the Hide Done board view (holes.html logic): contract the full hard-edge
dependency graph through hidden (done / provisional) nodes and verify that
every blocked node is downstream of an open frontier. Exit 1 if a
blocked node has no such upstream.
"""
import json
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
G = json.loads((ROOT / "holes-graph.json").read_text(encoding="utf-8"))
status = {n["id"]: n["status"] for n in G["nodes"]}
HIDDEN = {"done", "provisional"}
shown = {i for i, s in status.items() if s not in HIDDEN}
succ = defaultdict(list)
for e in G["edges"]:
    if e.get("kind") == "soft":
        continue
    succ[e["from"]].append(e["to"])
pred = defaultdict(set)
for u in shown:
    seen, stack = set(), list(succ[u])
    while stack:
        v = stack.pop()
        if v in seen:
            continue
        seen.add(v)
        if v in shown:
            if v != u:
                pred[v].add(u)
        else:
            stack.extend(succ[v])
bad = []
for v in sorted(shown):
    if status[v] != "blocked":
        continue
    seen, stack, ok = set(), list(pred[v]), False
    while stack and not ok:
        u = stack.pop()
        if u in seen:
            continue
        seen.add(u)
        ok = status[u] in ("open", "idk")
        stack.extend(pred[u])
    if not ok:
        bad.append(v)
par = {i: i for i in shown}
def find(x):
    while par[x] != x:
        par[x] = par[par[x]]
        x = par[x]
    return x
for v, us in pred.items():
    for u in us:
        par[find(u)] = find(v)
comps = len({find(i) for i in shown})
# ASAP depth, then ALAP layout (Lars, Dec 2): a node sits exactly one column before its
# earliest-column dependent; a node with no dependent keeps its ASAP column. Column 1 = frontier.
succs = defaultdict(set)
for v, us in pred.items():
    for u in us:
        succs[u].add(v)
asap, alap = {}, {}
def early(v):
    if v not in asap:
        asap[v] = 1
        asap[v] = 1 + max((early(u) for u in pred[v]), default=0)
    return asap[v]
def late(v):
    if v not in alap:
        alap[v] = (min(late(w) for w in succs[v]) - 1) if succs[v] else early(v)
    return alap[v]
depth = {v: max(early(v), late(v)) for v in shown}
def col(v):
    return depth[v]
cols = max((col(v) for v in shown), default=0)
print(f"board view: {cols} visible columns (ALAP layout, Hide Done), {len(shown)} shown, "
      f"{comps} components, {len(bad)} blocked nodes without an open tip upstream")
mism = [v for n in G["nodes"] for v in [n["id"]] if v in shown and n.get("column") != depth[v]]
for v in mism:
    print("  COLUMN MISMATCH with holes-graph.json:", v)
succv = defaultdict(set)
for v, us in pred.items():
    for u in us:
        succv[u].add(v)
height = {}
def ht(v):
    if v not in height:
        height[v] = 0
        height[v] = 1 + max((ht(w) for w in succv[v]), default=0)
    return height[v]
left = sorted((v for v in shown if col(v) == 1), key=lambda v: (-ht(v), v))
print("column 1 (open frontier first; idk pinned tips listed separately):")
for v in left:
    if status[v] == "open":
        print(f"  {ht(v):3d}  {status[v]:8s} {v}")
for v in left:
    if status[v] != "open":
        print(f"  {ht(v):3d}  {status[v]:8s} {v}")
for v in bad:
    print("  NO OPEN TIP UPSTREAM:", v)
sys.exit(1 if (bad or mism) else 0)
