# Palomar registration: Comparative Expectations

The seventeen results of Arthur Paul Pedersen, "Comparative Expectations",
*Studia Logica* 102 (2014), 811-848, are the
[comparison targets](comparator.json):

| Declaration | Claim |
| --- | --- |
| `ComparativeExpectations.fact_2_2` | Fact 2.2: a coherent price function is a finitely additive expectation. |
| `ComparativeExpectations.fact_2_3_i_a` | Fact 2.3 (i)(a): a coherent price function extends coherently to `K ∪ {f}`. |
| `ComparativeExpectations.fact_2_3_i_b` | Fact 2.3 (i)(b): the coherent extensions are exactly those with `P̂(f)` between the lower and upper bounds. |
| `ComparativeExpectations.fact_2_3_ii` | Fact 2.3 (ii): a coherent price function extends coherently to any larger collection of bounded gambles. |
| `ComparativeExpectations.example_2_5` | Example 2.5 (integer lottery): a de Finetti coherent price function that is strictly incoherent. |
| `ComparativeExpectations.proposition_3_1` | Proposition 3.1: de Finetti coherence iff (DFZ). |
| `ComparativeExpectations.theorem_3_3_1` | Theorem 3.3 (1): a coherent comparative prevision structure is ranked by a finitely additive expectation. |
| `ComparativeExpectations.theorem_3_3_2` | Theorem 3.3 (2): extension by one bounded gamble. |
| `ComparativeExpectations.theorem_3_3_3` | Theorem 3.3 (3): extension to any larger collection of bounded gambles. |
| `ComparativeExpectations.proposition_3_4` | Proposition 3.4: under (DF1) and (DF2), (DF3) iff (DF3R). |
| `ComparativeExpectations.proposition_4_3` | Proposition 4.3: (i) ⇒ (ii) ⇒ (iii), equivalent when complete. |
| `ComparativeExpectations.lemma_5_1` | Lemma 5.1: cycles in a K-linear coherent system are indifferences. |
| `ComparativeExpectations.theorem_5_2` | Theorem 5.2: two incomparable gambles become comparable in a coherent extension. |
| `ComparativeExpectations.theorem_5_3` | Theorem 5.3: extension to a weakly ordered coherent system on the same set. |
| `ComparativeExpectations.corollary_5_4` | Corollary 5.4: extension to a weakly ordered coherent system on any larger set. |
| `ComparativeExpectations.proposition_5_5` | Proposition 5.5: constructive extension to a preordered coherent system. |
| `ComparativeExpectations.theorem_6_2` | Theorem 6.2: I iff II iff III (numerical representation in an ordered field extension of ℝ). |

## Files

- [Challenge.lean](Challenge.lean) is one self-contained file whose only import is `Mathlib`. It fixes the 35 definitions and structures used in the seventeen statements, each a verbatim copy (docstrings included) of the declaration in `ComparativeExpectations/`. The definitions are concrete, **not** fillable `definition_names`. Only the seventeen theorem proofs are `sorry` in the Challenge.
- [Solution.lean](Solution.lean) imports [ComparativeExpectations.lean](ComparativeExpectations.lean), which supplies the real proofs under the same fully qualified names.
- [comparator.json](comparator.json): `theorem_names` = the seventeen names above; `definition_names` = `[]`; `permitted_axioms` = `propext`, `Classical.choice`, `Quot.sound`.
- [formalization.yaml](formalization.yaml): metadata, subject codes and the observations below.
- `vendor/palomar-policy/` is a local snapshot of the Palomar policy, ignored by git as in aec.

## Observations

1. The paper's results formalize as stated; no errors were found in the paper.
2. The paper implicitly assumes Ω nonempty; made explicit as `[Nonempty Ω]` in Fact 2.3, Theorem 3.3 (2)-(3) and Theorem 6.2.
3. Fact 2.2 is formalized without the boundedness assumption (more general); the Fact 2.3 bound sets allow n = 0, which differs only when K is empty.
4. Theorem 6.2, II ⇒ III: deferred by the paper to Pedersen's companion manuscript "Strictly coherent preferences, no holds barred" (2013); proved here independently via finite-dimensional lexicographic K-linear functionals glued by an ultrafilter into the ultrapower `Filter.Germ U ℝ`. The Hahn-field power-series refinement (pp. 844-845) is not formalized.
5. First pass by Gemini 4 Neon; repair and verification by Grok Bot ([model-cards.md](model-cards.md)). The first pass's errors were Gemini's, not the paper's: a sign error in the Fact 2.3 (i)(b) proof, and Theorem 5.2 incomparability stated on the unrestricted relation instead of the relation restricted to X.
6. Source manuscripts provided by the author; not reviewed by the author.

See also [formalization.md](formalization.md).

## Local checks

- `../palomar-preflight/palomar_preflight.sh --mechanical-only`: passed (comparator config, Challenge imports and size, build, type comparison, Comparator with nanoda and con-ron, sorry scan, axioms).
- `lake env lean Challenge.lean`, also from a directory outside the project: compiles; the only output is the seventeen expected "declaration uses `sorry`" warnings.
- `lake build Challenge Solution`: succeeds. Full `lake build`: 0 errors, 0 warnings.
- All seventeen compared Solution theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
- `python3 scripts/check_board.py`: 0 problems, 101 done.

## Running the preflight

From the repository root, with the toolkit checked out as the sibling `../palomar-preflight`:

```sh
../palomar-preflight/palomar_preflight.sh \
  --project-root "$PWD" \
  --sorry-paths "ComparativeExpectations Solution.lean" \
  --mechanical-only
```

The Challenge's seventeen `sorry` stubs are intended and are not in the `--sorry-paths`.

Local re-checks without the toolkit:

```sh
lake build
lake build Challenge Solution
../palomar-preflight/compare_challenge_solution_types.sh
../palomar-preflight/verify-comparator.sh
python3 scripts/check_board.py
```
