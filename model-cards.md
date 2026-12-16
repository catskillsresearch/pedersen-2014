# Model Cards

AI models that contributed to this Lean 4 formalization of
Arthur Paul Pedersen, *Comparative Expectations*, Studia Logica (2014).
Human lead: Lars Warren Ericson (Catskills Research Company).

| Model | Role | Date | Contribution |
|---|---|---|---|
| Gemini 4 Neon | First-pass translator | 2026-12-16 | Translated the paper into Lean 4 in a single pass (`ComparativeExpectations.lean`) and wrote the notes in `formalization.md`. The first pass did not compile: 126 errors against Mathlib v4.36.0-rc2. |
| Grok Bot (agent "Pedersen 2014") | Build setup and repair | 2026-12-16 | Set up the Lake project (`lakefile.toml`, toolchain, manifest, CI) from `../aec`, fixed compile errors, and checked statements against `sources/ComparativeExpectations_Searchable_Pedersen.pdf`. |

## Gemini 4 Neon

- **Input:** the paper PDF (`sources/ComparativeExpectations_Searchable_Pedersen.pdf`).
- **Output:** the initial `ComparativeExpectations.lean` (~3,500 lines) and `formalization.md`.
- **Known issues:** it claimed to have no `sorry`s, but nobody checked that by compiling. The file had renamed or missing Mathlib lemmas, failed rewrites, type mismatches, and timeouts.

## Grok Bot

- **Toolchain:** `leanprover/lean4:v4.36.0-rc2`, Mathlib `v4.36.0-rc2`.
- **Status:** completed 2026-12-16. `lake build` passes with 0 errors, and there is no `sorry`, `admit`, or new `axiom`. Every main result (Facts 2.2–2.3, Example 2.5, Props 3.1, 3.4, 4.3, 5.5, Thm 3.3, Lemma 5.1, Thms 5.2–5.3, Cor 5.4, Thm 6.2) depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- **Work:** set up the Lake build from `../aec`. Split the Gemini draft, which had never been compiled and failed with 126 errors, into six modules under `ComparativeExpectations/` (Basic, DeFinetti, Previsions, Expectations, Fundamental, Representation) and repaired them for current Mathlib.
- **Corrections:** fixed a sign error in the proof of Fact 2.3(i)(b). Restated Theorem 5.2's incomparability hypotheses on the relation restricted to X, to match the paper.
- **Verification:** checked every statement against the paper. Confirmed that Theorem 6.2's II⇒III proof is genuine: it builds finite-dimensional lexicographic functionals and glues them into an ultrapower field `Filter.Germ U ℝ`. Rewrote `formalization.md` to match.
- **Not formalized:** the stronger Hahn-field power-series representation that the paper sketches on pp. 844–845. The paper defers its proof to Pedersen's companion manuscript.
