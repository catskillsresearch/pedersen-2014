[![Lean 4](https://img.shields.io/github/actions/workflow/status/catskillsresearch/pedersen-2014/build.yml?label=Lean%204)](https://github.com/catskillsresearch/pedersen-2014/actions/workflows/build.yml)

# Comparative Expectations in Lean 4

A Lean 4 / Mathlib formalization of Arthur Paul Pedersen, "Comparative Expectations",
*Studia Logica* 102 (2014), 811-848 (DOI 10.1007/s11225-013-9539-7).

## Source

`sources/ComparativeExpectations_Searchable_Pedersen.pdf` is the paper (a searchable scan).
It is the reference text for the formalization: where a Lean statement and the paper disagree, the paper governs.
`sources/Slides_LogicOfMeasurableMajorities_ParikhSymposium_23Nov2026.pdf` is unrelated to this formalization.

Statement-level notes, corrections to the first-pass translation, and known deviations from the paper
are in [`formalization.md`](formalization.md). The AI models that contributed are listed in
[`model-cards.md`](model-cards.md).

## Build

Requires [elan](https://github.com/leanprover/elan); the toolchain is pinned in `lean-toolchain`
(`leanprover/lean4:v4.36.0-rc2`) and Mathlib is pinned to `v4.36.0-rc2` in `lakefile.toml`.

```bash
lake exe cache get   # download Mathlib's prebuilt oleans
lake build           # builds ComparativeExpectations and ComparativeExpectations/*
```

## Module map

| Module | Paper section | Main contents |
|---|---|---|
| `ComparativeExpectations.lean` | root | imports the six modules below |
| `ComparativeExpectations/Basic.lean` | Section 1, preliminaries | gambles, dominance notions, order properties on a set, extensions of relations, `OrderedFieldExtension`, K-linear spaces |
| `ComparativeExpectations/DeFinetti.lean` | Section 2 | Def. 2.1, Fact 2.2, Fact 2.3 (i)(a), (i)(b), (ii), Def. 2.4, Example 2.5 |
| `ComparativeExpectations/Previsions.lean` | Section 3 | Prop. 3.1 (DFZ), Def. 3.2 (DF1-DF3), Thm. 3.3 (1)-(3), Prop. 3.4 (DF3R) |
| `ComparativeExpectations/Expectations.lean` | Section 4 | Def. 4.1 (C), Def. 4.2 (Q1-Q3), Prop. 4.3 |
| `ComparativeExpectations/Fundamental.lean` | Section 5 | Lemma 5.1, Thm. 5.2, Thm. 5.3, Cor. 5.4, Prop. 5.5 |
| `ComparativeExpectations/Representation.lean` | Section 6 | Def. 6.1 (E1-E3), Thm. 6.2 (I iff II iff III) |

All files use the Lean module system (`module`, `public import`, `@[expose] public section`).

## Status

`lake build` succeeds with 0 errors and 0 warnings. There is no `sorry`, `admit`, `axiom` or
`native_decide` in the sources. Every main result (Facts 2.2-2.3, Example 2.5, Props. 3.1, 3.4, 4.3, 5.5,
Thm. 3.3 (1)-(3), Lemma 5.1, Thms. 5.2-5.3, Cor. 5.4, Thm. 6.2) depends only on `propext`,
`Classical.choice` and `Quot.sound`.

Theorem 6.2, II implies III, which the paper defers to Pedersen's companion manuscript, is proved here
by a finite-dimensional lexicographic representation glued together with an ultrapower
`Filter.Germ U ℝ`. The stronger Hahn-field power-series representation sketched on pp. 844-845 is not
formalized.

## Holes board

The proof-hole board (ported from the aec repository) tracks every public declaration and the paper
results as nodes of a dependency graph.

```bash
lake build
python3 scripts/axioms_check.py  # #print axioms for board nodes -> holes-axioms.json
python3 scripts/build_holes.py   # refreshes HOLES.md, holes-graph.json, holes-edges.txt, holes.html
python3 scripts/check_board.py
python3 scripts/check_board_view.py
scripts/serve_holes.sh           # http://127.0.0.1:8772/holes.html
```

As in aec, the board files (`holes-graph.json`, the catalog and input of `build_holes.py`,
`holes-verified.json`, the other `holes-*` files, `HOLES.md` and `holes.html`) are kept locally and not tracked.

## License

The Lean code, scripts and documentation of this repository are licensed under the Apache License,
Version 2.0 (see [`LICENSE`](LICENSE)), copyright 2026 Lars Warren Ericson (Catskills Research Company).
The PDFs in `sources/` are not covered by this license: they remain the property of their authors and
publishers (Pedersen's paper, *Studia Logica*, Springer).
