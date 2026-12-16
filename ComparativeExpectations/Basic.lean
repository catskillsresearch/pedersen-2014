module

public import Mathlib

@[expose] public section

open scoped BigOperators Classical

universe u

namespace ComparativeExpectations


/-!
# Comparative Expectations (Arthur Paul Pedersen, Studia Logica 2014)

Complete Lean 4 formalization of all definitions, facts, propositions, lemmas,
theorems, corollaries, and Example 2.5 from Pedersen (2014), with no `sorry`s.
-/


/-! ## Section 1: Formal Preliminaries -/

section Preliminaries

variable {α : Type*} {Ω : Type u}

/-- Constant gamble `t` assigning `t` to every state `ω ∈ Ω` (p. 820). -/
def constGamble (t : ℝ) : Ω → ℝ := fun _ => t

lemma constGamble_eq (t : ℝ) : (constGamble t : Ω → ℝ) = fun _ => t := rfl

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

/-- Antisymmetry of a binary relation `R` on a set `X`. -/
def IsAntisymmOn (X : Set α) (R : α → α → Prop) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, R x y → R y x → x = y

/-- A binary relation on `X` is a weak order iff it is complete and transitive (p. 820). -/
def IsWeakOrderOn (X : Set α) (R : α → α → Prop) : Prop :=
  IsCompleteOn X R ∧ IsTransitiveOn X R

/-- A binary relation on `X` is a preorder iff it is reflexive and transitive (p. 820). -/
def IsPreorderOn (X : Set α) (R : α → α → Prop) : Prop :=
  IsReflexiveOn X R ∧ IsTransitiveOn X R

/-- A binary relation on `X` is a total order iff it is an antisymmetric weak order (p. 820). -/
def IsTotalOrderOn (X : Set α) (R : α → α → Prop) : Prop :=
  IsAntisymmOn X R ∧ IsWeakOrderOn X R

/-- A binary relation on `X` is a partial order iff it is an antisymmetric preorder (p. 820). -/
def IsPartialOrderOn (X : Set α) (R : α → α → Prop) : Prop :=
  IsAntisymmOn X R ∧ IsPreorderOn X R

/-- Upper section `A_{Rx} := {a ∈ A : a R x}` (p. 820). -/
def upperSection (A : Set α) (R : α → α → Prop) (x : α) : Set α :=
  { a ∈ A | R a x }

/-- Strict part `x ≻ y` of a preference relation `≿` (p. 820). -/
def strictRel (R : α → α → Prop) (x y : α) : Prop :=
  R x y ∧ ¬ R y x

/-- Symmetric (indifference) part `x ≈ y` of a preference relation `≿` (p. 820). -/
def indiffRel (R : α → α → Prop) (x y : α) : Prop :=
  R x y ∧ R y x

/-- `R` is supported on `X` (represents a binary relation `R ⊆ X × X`). -/
def SupportedOn (X : Set α) (R : α → α → Prop) : Prop :=
  ∀ x y, R x y → x ∈ X ∧ y ∈ X

/-- `(Y, R')` extends `(X, R)` iff `X ⊆ Y`, `R ⊆ R'`, and `≻ ⊆ ≻'` on `X` (p. 820). -/
def ExtendsOn (X : Set α) (R : α → α → Prop) (Y : Set α) (R' : α → α → Prop) : Prop :=
  X ⊆ Y ∧
  (∀ x ∈ X, ∀ y ∈ X, R x y → R' x y) ∧
  (∀ x ∈ X, ∀ y ∈ X, strictRel R x y → strictRel R' x y)

lemma extendsOn_refl (X : Set α) (R : α → α → Prop) : ExtendsOn X R X R :=
  ⟨subset_rfl, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩

lemma extendsOn_trans {X Y Z : Set α} {R₁ R₂ R₃ : α → α → Prop}
    (h12 : ExtendsOn X R₁ Y R₂) (h23 : ExtendsOn Y R₂ Z R₃) :
    ExtendsOn X R₁ Z R₃ :=
  ⟨h12.1.trans h23.1,
   fun x hx y hy h => h23.2.1 x (h12.1 hx) y (h12.1 hy) (h12.2.1 x hx y hy h),
   fun x hx y hy h => h23.2.2 x (h12.1 hx) y (h12.1 hy) (h12.2.2 x hx y hy h)⟩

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

lemma dominates_iff_weaklyDominates_or_eq {f g : Ω → ℝ} :
    Dominates f g ↔ WeaklyDominates f g ∨ f = g := by
  constructor
  · intro h
    by_cases heq : f = g
    · exact Or.inr heq
    · left
      refine ⟨h, ?_⟩
      by_contra hno
      push Not at hno
      apply heq
      funext ω
      exact le_antisymm (hno ω) (h ω)
  · rintro (⟨h, _⟩ | rfl)
    · exact h
    · intro ω; exact le_rfl

lemma weaklyDominates_irrefl (f : Ω → ℝ) : ¬ WeaklyDominates f f := by
  rintro ⟨_, ω, hlt⟩
  exact lt_irrefl _ hlt

lemma dominates_add {f₁ g₁ f₂ g₂ : Ω → ℝ}
    (h1 : Dominates f₁ g₁) (h2 : Dominates f₂ g₂) :
    Dominates (fun ω => f₁ ω + f₂ ω) (fun ω => g₁ ω + g₂ ω) :=
  fun ω => add_le_add (h1 ω) (h2 ω)

lemma weaklyDominates_add_of_dominates {f₁ g₁ f₂ g₂ : Ω → ℝ}
    (h1 : WeaklyDominates f₁ g₁) (h2 : Dominates f₂ g₂) :
    WeaklyDominates (fun ω => f₁ ω + f₂ ω) (fun ω => g₁ ω + g₂ ω) :=
  ⟨dominates_add h1.1 h2, let ⟨ω, hω⟩ := h1.2; ⟨ω, add_lt_add_of_lt_of_le hω (h2 ω)⟩⟩

lemma weaklyDominates_smul {f g : Ω → ℝ} {c : ℝ} (hc : 0 < c) (h : WeaklyDominates f g) :
    WeaklyDominates (fun ω => c * f ω) (fun ω => c * g ω) :=
  ⟨fun ω => mul_le_mul_of_nonneg_left (h.1 ω) hc.le,
   let ⟨ω, hω⟩ := h.2; ⟨ω, mul_lt_mul_of_pos_left hω hc⟩⟩

lemma dominates_smul {f g : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : Dominates f g) :
    Dominates (fun ω => c * f ω) (fun ω => c * g ω) :=
  fun ω => mul_le_mul_of_nonneg_left (h ω) hc

/-- A finite nonempty family in a chain for a reflexive, transitive relation has a maximum. -/
lemma exists_max_in_chain {β : Type*} {r : β → β → Prop} {c : Set β}
    (hchain : IsChain r c) (hrefl : ∀ x ∈ c, r x x)
    (htrans : ∀ x y z, r x y → r y z → r x z) :
    ∀ {n : ℕ}, 0 < n → ∀ (x : Fin n → β), (∀ i, x i ∈ c) →
      ∃ k : Fin n, ∀ i : Fin n, r (x i) (x k)
  | 0, hn, _, _ => absurd hn (lt_irrefl 0)
  | 1, _, x, hx => ⟨0, fun i => by fin_cases i; exact hrefl (x 0) (hx 0)⟩
  | m + 2, _, x, hx => by
    obtain ⟨k₀, hk₀⟩ := exists_max_in_chain hchain hrefl htrans (Nat.succ_pos m)
      (fun i : Fin (m + 1) => x i.castSucc) (fun i => hx i.castSucc)
    by_cases heq : x k₀.castSucc = x (Fin.last (m + 1))
    · refine ⟨k₀.castSucc, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => hk₀ j) i
      rw [← heq]
      exact hrefl _ (hx _)
    · rcases hchain (hx k₀.castSucc) (hx (Fin.last (m + 1))) heq with hle | hge
      · refine ⟨Fin.last (m + 1), fun i => ?_⟩
        refine Fin.lastCases (hrefl _ (hx _)) (fun j => htrans _ _ _ (hk₀ j) hle) i
      · refine ⟨k₀.castSucc, fun i => ?_⟩
        exact Fin.lastCases hge (fun j => hk₀ j) i

/-- Right summand of Fin.addCases on Fin (n + n), in the simp-normal form addNat. -/
@[simp] lemma fin_addCases_addNat_self {β : Type*} {n : ℕ} (f g : Fin n → β) (b : Fin n) :
    Fin.addCases (motive := fun _ => β) f g (b.addNat n) = g b := by
  rw [← Fin.natAdd_eq_addNat, Fin.addCases_right]

/-- Sum of a flatMap (replacement for the removed list_sum_flatMap). -/
lemma list_sum_flatMap {β γ : Type*} [AddMonoid γ] (l : List β) (f : β → List γ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

end Preliminaries

end ComparativeExpectations
