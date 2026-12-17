module

public import Mathlib

/-!
# Palomar challenge: Comparative Expectations (Pedersen, Studia Logica 2014)

The seventeen theorem statements below are the only holes. The definitions and structures
that occur in their types are fixed, independently of the solution; each is a verbatim copy
(docstrings included) of the declaration in `ComparativeExpectations/`. The definitions are
concrete, not fillable `definition_names`. Only the seventeen theorem proofs are `sorry`
in the Challenge. See `PALOMAR_PREFLIGHT.md`.
-/

@[expose] public section

open scoped BigOperators Classical

universe u

namespace ComparativeExpectations

variable {α : Type*} {Ω : Type u}

/-- Constant gamble `t` assigning `t` to every state `ω ∈ Ω` (p. 820). -/
def constGamble (t : ℝ) : Ω → ℝ := fun _ => t

/-- Indicator function of an event `S ⊆ Ω` (p. 820). -/
noncomputable def indicatorGamble (S : Set Ω) : Ω → ℝ :=
  fun ω => if ω ∈ S then 1 else 0

/-- Reflexivity of a binary relation `R` on a set `X`. -/
def IsReflexiveOn (X : Set α) (R : α → α → Prop) : Prop :=
  ∀ x ∈ X, R x x

/-- Completeness of a binary relation `R` on a set `X`. -/
def IsCompleteOn (X : Set α) (R : α → α → Prop) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, R x y ∨ R y x

/-- Transitivity of a binary relation `R` on a set `X`. -/
def IsTransitiveOn (X : Set α) (R : α → α → Prop) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, R x y → R y z → R x z

/-- A binary relation on `X` is a weak order iff it is complete and transitive (p. 820). -/
def IsWeakOrderOn (X : Set α) (R : α → α → Prop) : Prop :=
  IsCompleteOn X R ∧ IsTransitiveOn X R

/-- A binary relation on `X` is a preorder iff it is reflexive and transitive (p. 820). -/
def IsPreorderOn (X : Set α) (R : α → α → Prop) : Prop :=
  IsReflexiveOn X R ∧ IsTransitiveOn X R

/-- Strict part `x ≻ y` of a preference relation `≿` (p. 820). -/
def strictRel (R : α → α → Prop) (x y : α) : Prop :=
  R x y ∧ ¬ R y x

/-- Symmetric (indifference) part `x ≈ y` of a preference relation `≿` (p. 820). -/
def indiffRel (R : α → α → Prop) (x y : α) : Prop :=
  R x y ∧ R y x

/-- `(Y, R')` extends `(X, R)` iff `X ⊆ Y`, `R ⊆ R'`, and `≻ ⊆ ≻'` on `X` (p. 820). -/
def ExtendsOn (X : Set α) (R : α → α → Prop) (Y : Set α) (R' : α → α → Prop) : Prop :=
  X ⊆ Y ∧
  (∀ x ∈ X, ∀ y ∈ X, R x y → R' x y) ∧
  (∀ x ∈ X, ∀ y ∈ X, strictRel R x y → strictRel R' x y)

/-- An ordered field extension of `ℝ` (pp. 820–821, 843). -/
structure OrderedFieldExtension where
  F : Type u
  [field : Field F]
  [linearOrder : LinearOrder F]
  [strictOrderedRing : IsStrictOrderedRing F]
  emb : ℝ →+* F
  emb_strictMono : StrictMono emb

attribute [instance] OrderedFieldExtension.field
attribute [instance] OrderedFieldExtension.linearOrder
attribute [instance] OrderedFieldExtension.strictOrderedRing

/-- A `K`-linear space `L` of `ℝ^Ω` for a subfield `K ⊆ ℝ` (p. 821). -/
def IsKLinearSpace (K : Subfield ℝ) (L : Set (Ω → ℝ)) : Prop :=
  ∀ f ∈ L, ∀ g ∈ L, ∀ r ∈ K, ∀ t ∈ K, (fun ω => r * f ω + t * g ω) ∈ L

/-- A `K`-linear space `L` of `ℝ^Ω` is unital if `1 ∈ L` (p. 821). -/
def IsUnitalKLinearSpace (K : Subfield ℝ) (L : Set (Ω → ℝ)) : Prop :=
  IsKLinearSpace K L ∧ constGamble (Ω := Ω) 1 ∈ L

/-- Pointwise dominance `f ≥ g` (p. 821). -/
def Dominates (f g : Ω → ℝ) : Prop :=
  ∀ ω, g ω ≤ f ω

/-- Simple dominance `f ▶ g` (p. 821). -/
def SimplyDominates (f g : Ω → ℝ) : Prop :=
  ∀ ω, g ω < f ω

/-- Uniform simple dominance `f ⋙ g` (p. 821). -/
def UniformlySimplyDominates (f g : Ω → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ SimplyDominates f (fun ω => g ω + ε)

/-- Weak dominance `f > g` (p. 821). -/
def WeaklyDominates (f g : Ω → ℝ) : Prop :=
  Dominates f g ∧ ∃ ω, g ω < f ω

/-- A gamble `f : Ω → ℝ` is bounded if `∃ n : ℕ, ∀ ω, |f ω| ≤ n` (footnote 4, p. 822). -/
def IsBoundedGamble (f : Ω → ℝ) : Prop :=
  ∃ n : ℕ, ∀ ω, |f ω| ≤ (n : ℝ)

/-- Every gamble in `K` is bounded. -/
def IsBoundedCollection (K : Set (Ω → ℝ)) : Prop :=
  ∀ f ∈ K, IsBoundedGamble f

/-- **Definition 2.1** (p. 823): De Finetti's criterion of coherence for a price function `P` on `K`. -/
def IsDeFinettiCoherent (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) : Prop :=
  ¬ ∃ (n : ℕ) (_ : 0 < n) (f : Fin n → Ω → ℝ) (_ : ∀ i, f i ∈ K) (c : Fin n → ℝ),
    UniformlySimplyDominates (constGamble 0) (fun ω => ∑ i : Fin n, c i * (f i ω - P (f i)))

/-- Properties (P1), (P2), (P3) of a finitely additive expectation on `K` (p. 823). -/
structure IsFinitelyAdditiveExpectation (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) : Prop where
  p1 : constGamble 1 ∈ K → P (constGamble 1) = 1
  p2 : ∀ f ∈ K, ∀ g ∈ K, ∀ r s : ℝ,
    (fun ω => r * f ω + s * g ω) ∈ K →
    P (fun ω => r * f ω + s * g ω) = r * P f + s * P g
  p3 : ∀ f ∈ K, ∀ g ∈ K, UniformlySimplyDominates f g → P g < P f

/-- Lower prevision set `ℒ(P, f)` (p. 824). -/
def lowerPrevisionSet (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) (f : Ω → ℝ) : Set ℝ :=
  { r : ℝ | ∃ (n : ℕ) (c₀ : ℝ) (c : Fin n → ℝ) (g : Fin n → Ω → ℝ),
    (∀ i, g i ∈ K) ∧
    Dominates f (fun ω => c₀ + ∑ i : Fin n, c i * g i ω) ∧
    r = c₀ + ∑ i : Fin n, c i * P (g i) }

/-- Upper prevision set `𝒰(P, f)` (p. 824). -/
def upperPrevisionSet (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) (f : Ω → ℝ) : Set ℝ :=
  { r : ℝ | ∃ (n : ℕ) (c₀ : ℝ) (c : Fin n → ℝ) (g : Fin n → Ω → ℝ),
    (∀ i, g i ∈ K) ∧
    Dominates (fun ω => c₀ + ∑ i : Fin n, c i * g i ω) f ∧
    r = c₀ + ∑ i : Fin n, c i * P (g i) }

/-- **Definition 2.4** (Shimony [41], p. 826): Strict coherence of a price function `P` on `K`. -/
def IsStrictlyCoherent (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) : Prop :=
  ¬ ∃ (n : ℕ) (_ : 0 < n) (f : Fin n → Ω → ℝ) (_ : ∀ i, f i ∈ K) (c : Fin n → ℝ),
    WeaklyDominates (constGamble 0) (fun ω => ∑ i : Fin n, c i * (f i ω - P (f i)))

/-- **Definition 2.4** (p. 826): Strictly incoherent price function. -/
def IsStrictlyIncoherent (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) : Prop :=
  ¬ IsStrictlyCoherent K P

/-- Numerical principle of simple dominance (P5, p. 827). -/
def SatisfiesSimpleDominance (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) : Prop :=
  ∀ f ∈ K, ∀ g ∈ K, SimplyDominates f g → P g < P f

/-- Condition (DFZ) (Proposition 3.1, p. 830). -/
def SatisfiesDFZ (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) : Prop :=
  ¬ ∃ (m n : ℕ) (_ : 0 < m) (_ : 0 < n)
    (f : Fin m → Ω → ℝ) (_ : ∀ i, f i ∈ K)
    (g : Fin n → Ω → ℝ) (_ : ∀ j, g j ∈ K),
    UniformlySimplyDominates
      (fun ω => (∑ i : Fin m, P (f i)) + ∑ j : Fin n, g j ω)
      (fun ω => (∑ i : Fin m, f i ω) + ∑ j : Fin n, P (g j))

/-- A collection `C` of gambles consists solely of constant gambles. -/
def IsConstantCollection (C : Set (Ω → ℝ)) : Prop :=
  ∀ g ∈ C, ∃ c : ℝ, g = constGamble c

/-- Condition (DF3) (dF Coherence, Definition 3.2, p. 831). -/
def SatisfiesDF3 (G : Set (Ω → ℝ)) (R : (Ω → ℝ) → (Ω → ℝ) → Prop) : Prop :=
  ¬ ∃ (n : ℕ) (_ : 0 < n) (f g : Fin n → Ω → ℝ)
    (_ : ∀ i, f i ∈ G) (_ : ∀ i, g i ∈ G),
    (∀ i, R (f i) (g i)) ∧
    Dominates (fun ω => ∑ i : Fin n, g i ω) (fun ω => ∑ i : Fin n, f i ω) ∧
    ((∃ i, strictRel R (f i) (g i)) ∨
     UniformlySimplyDominates (fun ω => ∑ i : Fin n, g i ω) (fun ω => ∑ i : Fin n, f i ω))

/-- **Definition 3.2** (p. 831): A coherent comparative prevision structure `(𝒢[K, C], ≿)`. -/
structure IsCoherentComparativePrevisionStructure
    (K C : Set (Ω → ℝ)) (R : (Ω → ℝ) → (Ω → ℝ) → Prop) : Prop where
  K_bounded : IsBoundedCollection K
  C_const : IsConstantCollection C
  df1 : IsCompleteOn (K ∪ C) R
  df2 : ∀ f ∈ K, ∃ c : ℝ, constGamble c ∈ C ∧ indiffRel R f (constGamble c)
  df3 : SatisfiesDF3 (K ∪ C) R

/-- Condition (DF3ℝ) (Proposition 3.4, p. 834). -/
def SatisfiesDF3R (G : Set (Ω → ℝ)) (R : (Ω → ℝ) → (Ω → ℝ) → Prop) : Prop :=
  ¬ ∃ (n : ℕ) (_ : 0 < n) (f g : Fin n → Ω → ℝ)
    (_ : ∀ i, f i ∈ G) (_ : ∀ i, g i ∈ G) (c : Fin n → ℝ) (_ : ∀ i, 0 < c i),
    (∀ i, R (f i) (g i)) ∧
    Dominates (fun ω => ∑ i : Fin n, c i * g i ω) (fun ω => ∑ i : Fin n, c i * f i ω) ∧
    ((∃ i, strictRel R (f i) (g i)) ∨
     UniformlySimplyDominates (fun ω => ∑ i : Fin n, c i * g i ω)
       (fun ω => ∑ i : Fin n, c i * f i ω))

/-- **Definition 4.1** (p. 836): A `K`-linear coherent system of comparative expectations
`(X, ≿)` satisfies Condition (C) Coherence. -/
def IsKLinearCoherentSystem (K : Subfield ℝ) (X : Set (Ω → ℝ))
    (R : (Ω → ℝ) → (Ω → ℝ) → Prop) : Prop :=
  ¬ ∃ (n : ℕ) (_ : 0 < n) (f g : Fin n → Ω → ℝ)
    (_ : ∀ i, f i ∈ X) (_ : ∀ i, g i ∈ X)
    (c : Fin n → ℝ) (_ : ∀ i, c i ∈ K ∧ 0 < c i),
    (∀ i, R (f i) (g i)) ∧
    Dominates (fun ω => ∑ i : Fin n, c i * g i ω) (fun ω => ∑ i : Fin n, c i * f i ω) ∧
    ((∃ i, strictRel R (f i) (g i)) ∨
     WeaklyDominates (fun ω => ∑ i : Fin n, c i * g i ω) (fun ω => ∑ i : Fin n, c i * f i ω))

/-- **Definition 4.2** (p. 838): A `K`-linear comparative expectation structure `(ℒ, ≿)`. -/
structure IsKLinearComparativeExpectationStructure (K : Subfield ℝ) (L : Set (Ω → ℝ))
    (R : (Ω → ℝ) → (Ω → ℝ) → Prop) : Prop where
  isLin : IsKLinearSpace K L
  q1 : ∀ f ∈ L, ∀ f' ∈ L, ∀ g ∈ L, ∀ g' ∈ L,
    R f g → R f' g' → R (fun ω => f ω + f' ω) (fun ω => g ω + g' ω)
  q2 : ∀ f ∈ L, ∀ g ∈ L, ∀ r ∈ K, 0 < r →
    R f g → R (fun ω => r * f ω) (fun ω => r * g ω)
  q3 : ∀ f ∈ L, ∀ g ∈ L, WeaklyDominates f g → ¬ R g f

/-- Helper: Coherence is unaffected by restricting `R` to `X × X`. -/
def restrictRel (X : Set (Ω → ℝ)) (R : (Ω → ℝ) → (Ω → ℝ) → Prop) :
    (Ω → ℝ) → (Ω → ℝ) → Prop :=
  fun x y => x ∈ X ∧ y ∈ X ∧ R x y

/-- **Definition 6.1** (p. 843): A `K`-linear finitely additive expectation `𝔼 : ℒ → 𝔽`
over a unital `K`-linear space `ℒ` of `ℝ^Ω`, taking values in an ordered field extension `𝔽` of `ℝ`. -/
structure IsKLinearFinitelyAdditiveExpectation (K : Subfield ℝ) (L : Set (Ω → ℝ))
    (F : OrderedFieldExtension.{u}) (E : (Ω → ℝ) → F.F) : Prop where
  isUnital : IsUnitalKLinearSpace K L
  e1 : E (constGamble 1) = 1
  e2 : ∀ f ∈ L, ∀ g ∈ L, ∀ r ∈ K, ∀ s ∈ K,
    E (fun ω => r * f ω + s * g ω) = F.emb r * E f + F.emb s * E g
  e3 : ∀ f ∈ L, ∀ g ∈ L, WeaklyDominates f g → E g < E f

/-! ### The compared statements -/

/-- **Fact 2.2** (de Finetti [14, 16, 17], p. 824): Any coherent price function is a
finitely additive expectation. -/
theorem fact_2_2 (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ)
    (hcoh : IsDeFinettiCoherent K P) :
    IsFinitelyAdditiveExpectation K P := by
  sorry

/-- **Fact 2.3 (i)(a)** (Fundamental Theorem of Prevision, de Finetti [14, 16, 17], p. 824):
Any coherent price function `P` on `K` can be extended to a coherent price function on `K ∪ {f}`
for any bounded gamble `f`. -/
theorem fact_2_3_i_a [Nonempty Ω] {K : Set (Ω → ℝ)} {P : (Ω → ℝ) → ℝ}
    (hcoh : IsDeFinettiCoherent K P) {f : Ω → ℝ} (hf : IsBoundedGamble f) :
    ∃ Phat : (Ω → ℝ) → ℝ, (∀ g ∈ K, Phat g = P g) ∧ IsDeFinettiCoherent (K ∪ {f}) Phat := by
  sorry

/-- **Fact 2.3 (i)(b)** (Fundamental Theorem of Prevision, de Finetti [14, 16, 17], pp. 824–825):
An extension `P̂` of a coherent price function `P` to `K ∪ {f}` is coherent iff
`P̂(f) ∈ [sup ℒ(P, f), inf 𝒰(P, f)]`. -/
theorem fact_2_3_i_b [Nonempty Ω] {K : Set (Ω → ℝ)} {P Phat : (Ω → ℝ) → ℝ}
    (hcoh : IsDeFinettiCoherent K P) {f : Ω → ℝ} (hf : IsBoundedGamble f)
    (hext : ∀ g ∈ K, Phat g = P g) :
    IsDeFinettiCoherent (K ∪ {f}) Phat ↔
      Phat f ∈ Set.Icc (sSup (lowerPrevisionSet K P f)) (sInf (upperPrevisionSet K P f)) := by
  sorry

/-- **Fact 2.3 (ii)** (Corollary of Fundamental Theorem of Prevision, de Finetti [14, 16, 17], p. 825):
Any coherent price function `P` on `K` can be extended to a coherent price function on any
collection `Y ⊇ K` of bounded gambles. -/
theorem fact_2_3_ii [Nonempty Ω] {K Y : Set (Ω → ℝ)} {P : (Ω → ℝ) → ℝ}
    (hKY : K ⊆ Y) (hY : IsBoundedCollection Y) (hcoh : IsDeFinettiCoherent K P) :
    ∃ Phat : (Ω → ℝ) → ℝ, (∀ g ∈ K, Phat g = P g) ∧ IsDeFinettiCoherent Y Phat := by
  sorry

/-- **Example 2.5** (Integer Lottery, pp. 827–828, including footnote 7):
There exists a coherent price function `P` on all bounded gambles on `ℕ` assigning `0` to
every singleton event `{n}`, such that for `f(n) = -1 / (n + 1)` we have `0 ▶ f` yet
`P(f) = 0`, violating simple dominance (P5) and strict coherence. -/
theorem example_2_5 :
    let B : Set (ℕ → ℝ) := { g | IsBoundedGamble g }
    let f : ℕ → ℝ := fun n => -(1 / ((n : ℝ) + 1))
    ∃ P : (ℕ → ℝ) → ℝ,
      IsDeFinettiCoherent B P ∧
      (∀ n : ℕ, P (indicatorGamble {n}) = 0) ∧
      IsBoundedGamble f ∧
      SimplyDominates (constGamble 0) f ∧
      P f = 0 ∧
      ¬ SatisfiesSimpleDominance B P ∧
      IsStrictlyIncoherent B P := by
  sorry

/-- **Proposition 3.1** (p. 830): For a collection `K` of bounded gambles, a price function `P`
on `K` is coherent iff it satisfies `(DFZ)`. -/
theorem proposition_3_1 (K : Set (Ω → ℝ)) (hK : IsBoundedCollection K) (P : (Ω → ℝ) → ℝ) :
    IsDeFinettiCoherent K P ↔ SatisfiesDFZ K P := by
  sorry

/-- **Theorem 3.3 (1)** (p. 832): Qualitative reformulation of Fact 2.2. -/
theorem theorem_3_3_1 {K C : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (h : IsCoherentComparativePrevisionStructure K C R) :
    ∃ P : (Ω → ℝ) → ℝ,
      IsFinitelyAdditiveExpectation (K ∪ C) P ∧
      (∀ f ∈ K ∪ C, constGamble (P f) ∈ C ∧ indiffRel R f (constGamble (P f))) ∧
      (∀ f ∈ K ∪ C, ∀ g ∈ K ∪ C, R f g ↔ P g ≤ P f) := by
  sorry

/-- **Theorem 3.3 (2)** (p. 832): Qualitative reformulation of de Finetti's Fundamental
Theorem of Prevision (Fact 2.3(i)(a)). -/
theorem theorem_3_3_2 [Nonempty Ω] {K C : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (h : IsCoherentComparativePrevisionStructure K C R)
    {f : Ω → ℝ} (hf : IsBoundedGamble f) :
    ∃ (Phat : (Ω → ℝ) → ℝ) (R' : (Ω → ℝ) → (Ω → ℝ) → Prop),
      IsCoherentComparativePrevisionStructure (K ∪ {f}) (C ∪ {constGamble (Phat f)}) R' ∧
      ExtendsOn (K ∪ C) R ((K ∪ {f}) ∪ (C ∪ {constGamble (Phat f)})) R' := by
  sorry

/-- **Theorem 3.3 (3)** (p. 832): Qualitative reformulation of Fact 2.3(ii). -/
theorem theorem_3_3_3 [Nonempty Ω] {K C Y : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (h : IsCoherentComparativePrevisionStructure K C R)
    (hKY : K ⊆ Y) (hY : IsBoundedCollection Y) :
    ∃ (Phat : (Ω → ℝ) → ℝ) (R' : (Ω → ℝ) → (Ω → ℝ) → Prop),
      let C' : Set (Ω → ℝ) := C ∪ { g | ∃ f ∈ Y, g = constGamble (Phat f) }
      IsCoherentComparativePrevisionStructure Y C' R' ∧
      ExtendsOn (K ∪ C) R (Y ∪ C') R' := by
  sorry

/-- **Proposition 3.4** (p. 834): Under `(DF1)` and `(DF2)` (for bounded `K` and constant `C`),
`(𝒢, ≿)` satisfies `(DF3)` iff it satisfies `(DF3ℝ)`. -/
theorem proposition_3_4 {K C : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hKbdd : IsBoundedCollection K) (hCconst : IsConstantCollection C)
    (hdf1 : IsCompleteOn (K ∪ C) R)
    (hdf2 : ∀ f ∈ K, ∃ c : ℝ, constGamble c ∈ C ∧ indiffRel R f (constGamble c)) :
    SatisfiesDF3 (K ∪ C) R ↔ SatisfiesDF3R (K ∪ C) R := by
  sorry

/-- **Proposition 4.3** (p. 839): Implications `(i) ⇒ (ii) ⇒ (iii)` for a `K`-linear space `ℒ`,
and pairwise equivalence under completeness. -/
theorem proposition_4_3 (K : Subfield ℝ) (L : Set (Ω → ℝ)) (hL : IsKLinearSpace K L)
    (R : (Ω → ℝ) → (Ω → ℝ) → Prop) :
    ((IsReflexiveOn L R ∧ IsKLinearComparativeExpectationStructure K L R) →
      (IsPreorderOn L R ∧ IsKLinearComparativeExpectationStructure K L R)) ∧
    ((IsPreorderOn L R ∧ IsKLinearComparativeExpectationStructure K L R) →
      (IsPreorderOn L R ∧ IsKLinearCoherentSystem K L R)) ∧
    (IsCompleteOn L R →
      ((IsReflexiveOn L R ∧ IsKLinearComparativeExpectationStructure K L R) ↔
        (IsPreorderOn L R ∧ IsKLinearComparativeExpectationStructure K L R)) ∧
      ((IsPreorderOn L R ∧ IsKLinearComparativeExpectationStructure K L R) ↔
        (IsPreorderOn L R ∧ IsKLinearCoherentSystem K L R))) := by
  sorry

/-- **Lemma 5.1** (Suzumura consistency, p. 839):
If `(X, ≿)` is a `K`-linear coherent system of comparative expectations and `g_0 ≿ g_1 ≿ … ≿ g_n = g_0`
in `X`, then `g_i ≈ g_{i+1}` for every `i < n`. -/
theorem lemma_5_1 {K : Subfield ℝ} {X : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hcoh : IsKLinearCoherentSystem K X R)
    {n : ℕ} (hn : 0 < n) (g : Fin (n + 1) → Ω → ℝ)
    (hgX : ∀ i : Fin (n + 1), g i ∈ X)
    (hcyc : g (Fin.last n) = g 0)
    (hchain : ∀ i : Fin n, R (g i.castSucc) (g i.succ)) :
    ∀ i : Fin n, indiffRel R (g i.castSucc) (g i.succ) := by
  sorry

/-- **Theorem 5.2** (Fundamental Theorem of Comparative Expectations, p. 840):
Any K-linear coherent system (X, ≿) with f ⋡ g and g ⋡ f can be extended to a
K-linear coherent system (X ∪ {f, g}, ≿') such that either f ≿' g or g ≿' f.
Since the paper's relation ≿ lives on X, incomparability is stated for the restriction
of R to X (pairs outside X are automatically incomparable). -/
theorem theorem_5_2 {K : Subfield ℝ} {X : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hcoh : IsKLinearCoherentSystem K X R)
    {f g : Ω → ℝ} (hfg : ¬ restrictRel X R f g) (hgf : ¬ restrictRel X R g f) :
    ∃ R' : (Ω → ℝ) → (Ω → ℝ) → Prop,
      IsKLinearCoherentSystem K (X ∪ {f, g}) R' ∧
      ExtendsOn X R (X ∪ {f, g}) R' ∧
      (R' f g ∨ R' g f) := by
  sorry

/-- **Theorem 5.3** (p. 841): Every `K`-linear coherent system `(X, ≿)` can be extended
to a weakly ordered `K`-linear coherent system `(X, ≿')`. -/
theorem theorem_5_3 {K : Subfield ℝ} {X : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hcoh : IsKLinearCoherentSystem K X R) :
    ∃ R' : (Ω → ℝ) → (Ω → ℝ) → Prop,
      IsWeakOrderOn X R' ∧
      IsKLinearCoherentSystem K X R' ∧
      ExtendsOn X R X R' := by
  sorry

/-- **Corollary 5.4** (p. 841): Any `K`-linear coherent system `(X, ≿)` can be extended to a
weakly ordered `K`-linear coherent system `(Y, ≿')` for any `Y ⊇ X`. -/
theorem corollary_5_4 {K : Subfield ℝ} {X Y : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hcoh : IsKLinearCoherentSystem K X R) (hXY : X ⊆ Y) :
    ∃ R' : (Ω → ℝ) → (Ω → ℝ) → Prop,
      IsWeakOrderOn Y R' ∧
      IsKLinearCoherentSystem K Y R' ∧
      ExtendsOn X R Y R' := by
  sorry

/-- **Proposition 5.5** (p. 841): Constructive extension (without Zorn's Lemma) of a
`K`-linear coherent system `(X, ≿)` to a preordered `K`-linear coherent system `(X, ≿')`
via reflexive-transitive closure. -/
theorem proposition_5_5 {K : Subfield ℝ} {X : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hcoh : IsKLinearCoherentSystem K X R) :
    ∃ R' : (Ω → ℝ) → (Ω → ℝ) → Prop,
      IsPreorderOn X R' ∧
      IsKLinearCoherentSystem K X R' ∧
      ExtendsOn X R X R' := by
  sorry

/-- **Theorem 6.2** (Numerical Representation Theorem, p. 843):
For a unital `K`-linear space `ℒ` of `ℝ^Ω` (with nonempty `Ω`) and a binary relation `≿` on `ℒ`,
the following are equivalent:
- **I.** `(ℒ, ≿)` is a weakly ordered `K`-linear coherent system of comparative expectations;
- **II.** `(ℒ, ≿)` is a weakly ordered `K`-linear comparative expectation structure;
- **III.** There is an ordered field extension `𝔽` of `ℝ` and a `K`-linear finitely additive
  expectation `𝔼 : ℒ → 𝔽` representing `≿` (i.e., `f ≿ g ↔ 𝔼(f) ≥ 𝔼(g)` for all `f, g ∈ ℒ`).

*(Note: Theorem 6.2 is proved here in full with no `sorry`s via finite-dimensional lexicographic
Archimedean decomposition and an ultraproduct field extension. The additional Hahn-field formal
power series refinement discussed informally on pp. 844–845 belongs to Pedersen [35].)* -/
theorem theorem_6_2 [Nonempty Ω] (K : Subfield ℝ) (L : Set (Ω → ℝ))
    (hL : IsUnitalKLinearSpace K L) (R : (Ω → ℝ) → (Ω → ℝ) → Prop) :
    ((IsWeakOrderOn L R ∧ IsKLinearCoherentSystem K L R) ↔
      (IsWeakOrderOn L R ∧ IsKLinearComparativeExpectationStructure K L R)) ∧
    ((IsWeakOrderOn L R ∧ IsKLinearComparativeExpectationStructure K L R) ↔
      ∃ (F : OrderedFieldExtension.{u}) (E : (Ω → ℝ) → F.F),
        IsKLinearFinitelyAdditiveExpectation K L F E ∧
        ∀ f ∈ L, ∀ g ∈ L, R f g ↔ E g ≤ E f) := by
  sorry

end ComparativeExpectations
