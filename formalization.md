# Lean 4 Formalization of Pedersen 2014 Comparative Expectations

Paper: Arthur Paul Pedersen, "Comparative Expectations", Studia Logica 102 (2014), 811-848
(sources/ComparativeExpectations_Searchable_Pedersen.pdf).

## Status (verified 2026-12-16)

- Toolchain: Lean leanprover/lean4:v4.36.0-rc2, Mathlib v4.36.0-rc2.
- lake build: succeeds, 0 errors. Zero sorry / admit / axiom / native_decide in the sources.
- #print axioms for every main result (fact_2_2, fact_2_3_i_a, fact_2_3_i_b, fact_2_3_ii,
  example_2_5, proposition_3_1, theorem_3_3_1/2/3, proposition_3_4, proposition_4_3, lemma_5_1,
  theorem_5_2, theorem_5_3, corollary_5_4, proposition_5_5, theorem_6_2) reports only
  [propext, Classical.choice, Quot.sound].

History: the first pass (Gemini 4 Neon, single file) claimed zero sorry but had never been
compiled; it produced 126 errors on the first lake build. Grok Bot split it into modules,
repaired it for the current Lean/Mathlib, fixed one genuine mathematical error in a proof,
and adjusted one statement (see below).

## Module structure

- ComparativeExpectations.lean: root, imports the modules below.
- ComparativeExpectations/Basic.lean: gambles, dominance notions, order properties, extensions,
  OrderedFieldExtension, K-linear spaces, small helper lemmas.
- ComparativeExpectations/DeFinetti.lean: Section 2 (Def 2.1, Fact 2.2, Fact 2.3, P4, Def 2.4,
  regularity, Example 2.5).
- ComparativeExpectations/Previsions.lean: Section 3 (Prop 3.1 / DFZ, Def 3.2 DF1-DF3,
  Thm 3.3, Prop 3.4 / DF3R).
- ComparativeExpectations/Expectations.lean: Section 4 (Def 4.1 criterion (C), Def 4.2 Q1-Q3,
  Prop 4.3).
- ComparativeExpectations/Fundamental.lean: Section 5 (Lemma 5.1, Thm 5.2, Thm 5.3, Cor 5.4,
  Prop 5.5).
- ComparativeExpectations/Representation.lean: Section 6 (Def 6.1 E1-E3, Thm 6.2 I <=> II <=> III).

## Corrections and deviations from the paper

1. Theorem 5.2 (statement change): the first pass assumed "not R f g" and "not R g f" for the raw
   relation R on all gambles. In the paper the relation lives on X, so incomparability is now
   stated for restrictRel X R (pairs outside X are automatically incomparable). This is the
   faithful and slightly more general form; the old version survives as the private lemma
   theorem_5_2_core.
2. Fact 2.3 (i)(b) (proof bug, statement unchanged): in the a < 0 case the first pass used the
   wrong sign for the coefficients and constant. Fixed to -(c_i / a) and
   c0 = Phat f + eps/(-a) + sum (c_i/a) P(g_i).
3. Fact 2.2: the Lean statement drops the paper's hypothesis that the gambles are bounded
   (a more general result; it is still proved).
4. The lower/upper prevision sets of Fact 2.3 allow n = 0 terms (the paper says n > 0). They
   differ only when the collection K is empty, where the paper's sets would be empty.
5. Nonempty Omega is assumed where it is needed: Fact 2.3 (all parts), Theorem 3.3 parts 2 and 3,
   and Theorem 6.2. (Otherwise 1 = 0 and (P1)/(E1) fail.)
6. Theorem 6.2, II => III: the paper defers this to Pedersen [35] (Hahn embedding into a Hahn
   field). The formalization proves it directly and differently: a finite-dimensional
   lexicographic representation (strong induction on finrank using Dedekind-cut functionals),
   which gives, for every finite set S of gambles, a real K-linear functional E_S with
   E_S(1) = 1 that represents the order on S. These are glued by an ultrafilter on
   Finset L that refines atTop, yielding the ultrapower Filter.Germ U R as the ordered field
   extension F and E : L -> F. This is a genuine proof of statement III as stated (some totally
   ordered field extension of R). The stronger Hahn-field power-series form discussed on
   pp. 844-845 is not formalized.

## External papers referenced for proofs in Pedersen (2014)

1. Fact 2.2 and Fact 2.3 are stated without proof in the paper, citing de Finetti [14, 16, 17].
   Both are proved from first principles here.
2. The remark after Lemma 5.1 cites Suzumura [46] for consistency versus extendability to a weak
   order; the paper's own Theorems 5.2-5.3 prove extendability directly, as does the Lean code.
3. Theorem 6.2, II => III is deferred in the paper to Pedersen [35], "Strictly coherent
   preferences, no holds barred" (manuscript, 2013); see item 6 above for how it is proved here.
