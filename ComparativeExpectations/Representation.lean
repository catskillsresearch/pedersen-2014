module

public import ComparativeExpectations.Fundamental

@[expose] public section

open scoped BigOperators Classical

universe u

namespace ComparativeExpectations

/-! ## Section 6: Discussion & Numerical Representation Theorem -/

section NumericalRepresentation

variable {Ω : Type u}

/-- An ordered field `F` is Archimedean if for every nonzero `r ∈ F`, `∃ n : ℕ, 0 < n ∧ 1 / n ≤ |r|` (p. 842). -/
def IsArchimedeanOrderedField (F : Type*) [Field F] [LinearOrder F] : Prop :=
  ∀ r : F, r ≠ 0 → ∃ n : ℕ, 0 < n ∧ (1 : F) / (n : F) ≤ |r|

/-- Non-Archimedean ordered field (p. 842). -/
def IsNonArchimedeanOrderedField (F : Type*) [Field F] [LinearOrder F] : Prop :=
  ¬ IsArchimedeanOrderedField F

/-- Infinitesimal number in a totally ordered field: nonzero `ε` with `|ε| < 1 / n` for all `n > 0` (p. 842). -/
def IsInfinitesimal {F : Type*} [Field F] [LinearOrder F] (ε : F) : Prop :=
  ε ≠ 0 ∧ ∀ n : ℕ, 0 < n → |ε| < (1 : F) / (n : F)

/-- Unlimited number in a totally ordered field: `H` with `n < |H|` for all `n > 0` (p. 842). -/
def IsUnlimited {F : Type*} [Field F] [LinearOrder F] (H : F) : Prop :=
  ∀ n : ℕ, 0 < n → (n : F) < |H|

/-- **Definition 6.1** (p. 843): A `K`-linear finitely additive expectation `𝔼 : ℒ → 𝔽`
over a unital `K`-linear space `ℒ` of `ℝ^Ω`, taking values in an ordered field extension `𝔽` of `ℝ`. -/
structure IsKLinearFinitelyAdditiveExpectation (K : Subfield ℝ) (L : Set (Ω → ℝ))
    (F : OrderedFieldExtension.{u}) (E : (Ω → ℝ) → F.F) : Prop where
  isUnital : IsUnitalKLinearSpace K L
  e1 : E (constGamble 1) = 1
  e2 : ∀ f ∈ L, ∀ g ∈ L, ∀ r ∈ K, ∀ s ∈ K,
    E (fun ω => r * f ω + s * g ω) = F.emb r * E f + F.emb s * E g
  e3 : ∀ f ∈ L, ∀ g ∈ L, WeaklyDominates f g → E g < E f

/-- Strict positivity property `(E>)` (p. 843): `f > 0 → 𝔼(f) > 0`. -/
def SatisfiesStrictPositivity (L : Set (Ω → ℝ))
    (F : OrderedFieldExtension.{u}) (E : (Ω → ℝ) → F.F) : Prop :=
  ∀ f ∈ L, WeaklyDominates f (constGamble 0) → (0 : F.F) < E f

/-- Equivalence of `(E3)` and `(E>)` in the presence of `(E2)` (p. 843). -/
lemma e3_iff_strictPositivity {K : Subfield ℝ} {L : Set (Ω → ℝ)}
    (hL : IsUnitalKLinearSpace K L)
    (F : OrderedFieldExtension.{u}) (E : (Ω → ℝ) → F.F)
    (he2 : ∀ f ∈ L, ∀ g ∈ L, ∀ r ∈ K, ∀ s ∈ K,
      E (fun ω => r * f ω + s * g ω) = F.emb r * E f + F.emb s * E g) :
    (∀ f ∈ L, ∀ g ∈ L, WeaklyDominates f g → E g < E f) ↔
      SatisfiesStrictPositivity L F E := by
  have h0L : constGamble (Ω := Ω) 0 ∈ L := isKLinearSpace_zero hL.1 hL.2
  have hE0 : E (constGamble 0) = 0 := by
    have := he2 (constGamble 0) h0L (constGamble 0) h0L 0 K.zero_mem 0 K.zero_mem
    simpa [constGamble_eq] using this
  constructor
  · intro he3 f hf hwd
    simpa only [hE0] using he3 f hf (constGamble 0) h0L hwd
  · intro hsp f hf g hg hwd
    have hdiffL : (fun ω => f ω - g ω) ∈ L := by
      have := hL.1 f hf g hg 1 K.one_mem (-1) (K.neg_mem K.one_mem)
      simpa [sub_eq_add_neg] using this
    have hdiff_wd : WeaklyDominates (fun ω => f ω - g ω) (constGamble 0) :=
      ⟨fun ω => by simpa [constGamble] using sub_nonneg.mpr (hwd.1 ω),
       let ⟨ω, hω⟩ := hwd.2; ⟨ω, by simpa [constGamble] using sub_pos.mpr hω⟩⟩
    have hpos := hsp _ hdiffL hdiff_wd
    have hEdiff : E (fun ω => f ω - g ω) = E f - E g := by
      have := he2 f hf g hg 1 K.one_mem (-1) (K.neg_mem K.one_mem)
      have hfun : (fun ω => 1 * f ω + (-1) * g ω) = (fun ω => f ω - g ω) := by funext ω; ring
      rw [hfun, map_one, map_neg, map_one] at this
      simpa [sub_eq_add_neg] using this
    rw [hEdiff] at hpos
    exact sub_pos.mp hpos

/-! ### Auxiliary lemmas for Theorem 6.2 (Finite-dimensional lexicographic representation + ultraproduct) -/

section RepProof

/-- Lexicographic positivity of a finite list of real numbers. -/
private def LexPos : List ℝ → Prop
  | [] => False
  | a :: t => 0 < a ∨ (a = 0 ∧ LexPos t)

private lemma lexPos_neg_not_lexPos : ∀ l : List ℝ, LexPos l → ¬ LexPos (l.map (- ·))
  | [], h => by simp [LexPos] at h
  | a :: t, Or.inl ha => by
    rintro (h1 | ⟨h2, _⟩) <;> linarith
  | a :: t, Or.inr ⟨ha0, ht⟩ => by
    subst ha0
    rintro (h1 | ⟨_, h2⟩)
    · linarith
    · exact lexPos_neg_not_lexPos t ht h2

private lemma lexPos_or_zero_or_neg : ∀ l : List ℝ,
    LexPos l ∨ (∀ x ∈ l, x = 0) ∨ LexPos (l.map (- ·))
  | [] => Or.inr (Or.inl fun _ h => nomatch h)
  | a :: t => by
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · exact Or.inr (Or.inr (Or.inl (neg_pos.mpr hlt)))
    · rcases lexPos_or_zero_or_neg t with hpos | hzero | hneg
      · exact Or.inl (Or.inr ⟨rfl, hpos⟩)
      · exact Or.inr (Or.inl fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxt
          · rfl
          · exact hzero x hxt)
      · exact Or.inr (Or.inr (Or.inr ⟨neg_zero, hneg⟩))
    · exact Or.inl (Or.inl hgt)

/-- Polynomial evaluation `∑ ε^j * l[j]` is strictly positive for sufficiently small `ε > 0`
whenever `l` is lexicographically positive. -/
private lemma exists_pos_eval_of_lexPos : ∀ l : List ℝ, LexPos l →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      0 < ∑ j : Fin l.length, ε ^ (j : ℕ) * l.get j
  | [], h => False.elim h
  | a :: t, Or.inl ha => by
    let M : ℝ := 1 + ∑ j : Fin t.length, |t.get j|
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ j : Fin t.length, |t.get j| := Finset.sum_nonneg fun j _ => abs_nonneg _
      linarith
    let δ : ℝ := min (1 / 2) (a / (2 * M))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    refine ⟨δ, hδ_pos, fun ε hε_pos hε_lt => ?_⟩
    have hε_half : ε < 1 / 2 := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hε_a : ε < a / (2 * M) := lt_of_lt_of_le hε_lt (min_le_right _ _)
    change 0 < ∑ j : Fin (t.length + 1), ε ^ (j : ℕ) * (a :: t).get j
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, List.get_eq_getElem, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ]
    have htail : |∑ j : Fin t.length, ε ^ ((j : ℕ) + 1) * t.get j| ≤ ε * M := by
      calc |∑ j : Fin t.length, ε ^ ((j : ℕ) + 1) * t.get j|
          ≤ ∑ j : Fin t.length, |ε ^ ((j : ℕ) + 1) * t.get j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin t.length, ε ^ ((j : ℕ) + 1) * |t.get j| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_pos (pow_pos hε_pos _)]
        _ ≤ ∑ j : Fin t.length, ε * |t.get j| := by
            refine Finset.sum_le_sum fun j _ => ?_
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            rw [pow_succ']
            have hpow : ε ^ (j : ℕ) ≤ 1 := pow_le_one₀ hε_pos.le (by linarith)
            nlinarith
        _ = ε * ∑ j : Fin t.length, |t.get j| := by rw [← Finset.mul_sum]
        _ ≤ ε * M := by
            apply mul_le_mul_of_nonneg_left _ hε_pos.le
            dsimp only [M]; linarith
    have hεM : ε * M < a / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp hε_a
      linarith
    have hlow := (abs_le.mp htail).1
    simp only [List.get_eq_getElem] at hlow
    linarith
  | a :: t, Or.inr ⟨ha0, ht⟩ => by
    subst ha0
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_eval_of_lexPos t ht
    refine ⟨δ, hδ_pos, fun ε hε_pos hε_lt => ?_⟩
    change 0 < ∑ j : Fin (t.length + 1), ε ^ (j : ℕ) * (0 :: t).get j
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, List.get_eq_getElem, List.getElem_cons_zero,
      zero_add, Fin.val_succ, List.getElem_cons_succ]
    have hfac : ∑ j : Fin t.length, ε ^ ((j : ℕ) + 1) * t[(j : ℕ)] =
        ε * ∑ j : Fin t.length, ε ^ (j : ℕ) * t.get j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [List.get_eq_getElem, pow_succ']
      ring
    rw [hfac]
    exact mul_pos hε_pos (hδ ε hε_pos hε_lt)

/-- A `K`-vector space with a complete, transitive, translation-invariant, positively `K`-homogeneous
preorder `le` (abstracting `(ℒ, ≿)` on a unital `K`-linear space `ℒ`). -/
private structure OrderedKVec (K : Subfield ℝ) (V : Type*) [AddCommGroup V] [Module K V] where
  R : V → V → Prop
  complete : ∀ u v, R u v ∨ R v u
  trans : ∀ u v w, R u v → R v w → R u w
  add_compat : ∀ u u' v v', R u v → R u' v' → R (u + u') (v + v')
  smul_compat : ∀ u v (r : K), (0 : ℝ) < (r : ℝ) → R u v → R (r • u) (r • v)

private lemma OrderedKVec.refl {K : Subfield ℝ} {V : Type*} [AddCommGroup V] [Module K V]
    (O : OrderedKVec K V) (v : V) : O.R v v :=
  (O.complete v v).elim id id

private lemma OrderedKVec.iff_sub_nonneg {K : Subfield ℝ} {V : Type*} [AddCommGroup V] [Module K V]
    (O : OrderedKVec K V) (u v : V) : O.R u v ↔ O.R (u - v) 0 := by
  constructor
  · intro h
    simpa [sub_eq_add_neg] using O.add_compat u (-v) v (-v) h (O.refl (-v))
  · intro h
    simpa [sub_add_cancel] using O.add_compat (u - v) v 0 v h (O.refl v)

private lemma OrderedKVec.strict_iff_sub_pos {K : Subfield ℝ} {V : Type*} [AddCommGroup V] [Module K V]
    (O : OrderedKVec K V) (u v : V) : strictRel O.R u v ↔ strictRel O.R (u - v) 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(O.iff_sub_nonneg u v).mp h1, fun h => h2 ?_⟩
    have := O.add_compat 0 v (u - v) v h (O.refl v)
    simpa [sub_add_cancel] using this
  · rintro ⟨h1, h2⟩
    refine ⟨(O.iff_sub_nonneg u v).mpr h1, fun h => h2 ?_⟩
    have := O.add_compat v (-v) u (-v) h (O.refl (-v))
    simpa [sub_eq_add_neg] using this

private lemma OrderedKVec.pos_add_nonneg {K : Subfield ℝ} {V : Type*} [AddCommGroup V] [Module K V]
    (O : OrderedKVec K V) {u v : V} (hu : strictRel O.R u 0) (hv : O.R v 0) :
    strictRel O.R (u + v) 0 := by
  refine ⟨by simpa using O.add_compat u v 0 0 hu.1 hv, fun h => ?_⟩
  have h1 : O.R (-u) v := by
    have := O.add_compat 0 (-u) (u + v) (-u) h (O.refl (-u))
    simpa [add_comm, add_assoc] using this
  have h2 : O.R (-u) 0 := O.trans (-u) v 0 h1 hv
  have h3 : O.R 0 u := by
    have := O.add_compat (-u) u 0 u h2 (O.refl u)
    simpa using this
  exact hu.2 h3

private lemma OrderedKVec.neg_iff {K : Subfield ℝ} {V : Type*} [AddCommGroup V] [Module K V]
    (O : OrderedKVec K V) (u : V) : O.R (-u) 0 ↔ O.R 0 u := by
  constructor
  · intro h
    simpa using O.add_compat (-u) u 0 u h (O.refl u)
  · intro h
    simpa using O.add_compat 0 (-u) u (-u) h (O.refl (-u))

private lemma OrderedKVec.smul_pos_strict {K : Subfield ℝ} {V : Type*} [AddCommGroup V] [Module K V]
    (O : OrderedKVec K V) {u : V} {r : K} (hr : (0 : ℝ) < (r : ℝ)) (hu : strictRel O.R u 0) :
    strictRel O.R (r • u) 0 := by
  refine ⟨by simpa using O.smul_compat u 0 r hr hu.1, fun h => hu.2 ?_⟩
  have hinv_pos : (0 : ℝ) < ((r⁻¹ : K) : ℝ) := by
    simp only [Subfield.coe_inv]; exact inv_pos.mpr hr
  have h1 := O.smul_compat 0 (r • u) r⁻¹ hinv_pos h
  have hr_ne : r ≠ 0 := by intro he; rw [he] at hr; simp at hr
  rw [smul_zero, smul_smul, inv_mul_cancel₀ hr_ne, one_smul] at h1
  exact h1

private lemma OrderedKVec.smul_neg_iff {K : Subfield ℝ} {V : Type*} [AddCommGroup V] [Module K V]
    (O : OrderedKVec K V) (u : V) (r : K) (hr : (r : ℝ) < 0) :
    O.R (r • u) 0 ↔ O.R 0 u := by
  have hnr : (0 : ℝ) < ((-r : K) : ℝ) := by
    simp only [Subfield.coe_neg]; linarith
  have hnr_ne : -r ≠ 0 := by intro he; rw [he] at hnr; simp at hnr
  constructor
  · intro h
    have h1 : O.R 0 ((-r) • u) := by
      have : r • u = -((-r) • u) := by rw [neg_smul, neg_neg]
      rw [this] at h
      exact (O.neg_iff _).mp h
    have hinv_pos : (0 : ℝ) < (((-r)⁻¹ : K) : ℝ) := by
      simp only [Subfield.coe_inv]; exact inv_pos.mpr hnr
    have h2 := O.smul_compat 0 ((-r) • u) (-r)⁻¹ hinv_pos h1
    rw [smul_zero, smul_smul, inv_mul_cancel₀ hnr_ne, one_smul] at h2
    exact h2
  · intro h
    have h1 : O.R 0 ((-r) • u) := by simpa using O.smul_compat 0 u (-r) hnr h
    have : r • u = -((-r) • u) := by rw [neg_smul, neg_neg]
    rw [this]
    exact (O.neg_iff _).mpr h1

private lemma OrderedKVec.indiff_smul {K : Subfield ℝ} {V : Type*} [AddCommGroup V] [Module K V]
    (O : OrderedKVec K V) {u : V} (hu : indiffRel O.R u 0) (r : K) :
    indiffRel O.R (r • u) 0 := by
  rcases lt_trichotomy (r : ℝ) 0 with hlt | heq | hgt
  · exact ⟨(O.smul_neg_iff u r hlt).mpr hu.2, by
      rw [← O.neg_iff, ← neg_smul]
      have hpos : (0 : ℝ) < ((-r : K) : ℝ) := by simp only [Subfield.coe_neg]; linarith
      simpa using O.smul_compat u 0 (-r) hpos hu.1⟩
  · have hr0 : r = 0 := Subtype.ext heq
    rw [hr0, zero_smul]; exact ⟨O.refl 0, O.refl 0⟩
  · exact ⟨by simpa using O.smul_compat u 0 r hgt hu.1,
           by simpa using O.smul_compat 0 u r hgt hu.2⟩

private lemma OrderedKVec.indiff_add {K : Subfield ℝ} {V : Type*} [AddCommGroup V] [Module K V]
    (O : OrderedKVec K V) {u v : V} (hu : indiffRel O.R u 0) (hv : indiffRel O.R v 0) :
    indiffRel O.R (u + v) 0 :=
  ⟨by simpa using O.add_compat u v 0 0 hu.1 hv.1,
   by simpa using O.add_compat 0 0 u v hu.2 hv.2⟩

/-- Restrict an `OrderedKVec` structure to a `K`-submodule `W`. -/
private def OrderedKVec.restrict {K : Subfield ℝ} {V : Type*} [AddCommGroup V] [Module K V]
    (O : OrderedKVec K V) (W : Submodule K V) : OrderedKVec K W where
  R u v := O.R u.1 v.1
  complete u v := O.complete u.1 v.1
  trans u v w := O.trans u.1 v.1 w.1
  add_compat u u' v v' := O.add_compat u.1 u'.1 v.1 v'.1
  smul_compat u v r hr := O.smul_compat u.1 v.1 r hr

/-- Every finite-dimensional `OrderedKVec K W` admits a finite list of `K`-linear functionals
`ψ : List (W →ₗ[K] ℝ)` representing the strict part of `O.R` lexicographically!
Proved by strong induction on `Module.finrank K W`. -/
private lemma exists_lex_rep_finDim {K : Subfield ℝ} :
    ∀ (d : ℕ) {W : Type u} [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = d →
      ∀ (O : OrderedKVec K W),
        ∃ (ψ : List (W →ₗ[K] ℝ)),
          ∀ w : W,
            (strictRel O.R w 0 ↔ LexPos (ψ.map fun φ => φ w)) ∧
            (indiffRel O.R w 0 ↔ ∀ φ ∈ ψ, φ w = 0) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro W _ _ _ hd O
    -- Case 1: every w ∈ W is indifferent to 0
    by_cases hall : ∀ w : W, indiffRel O.R w 0
    · refine ⟨[], fun w => ⟨?_, ?_⟩⟩
      · constructor
        · intro hst; exact absurd (hall w).2 hst.2
        · intro h; simp [LexPos] at h
      · exact ⟨fun _ _ h => by simp at h, fun _ => hall w⟩
    · -- Case 2: there exists some strictly positive element; find a maximal Archimedean element u₀ > 0
      -- In fact, pick a finite basis b of W and take the largest |b i| under O.R!
      push Not at hall
      let b := Module.finBasis K W
      have hd_pos : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        have hsub : Subsingleton W := Module.finrank_zero_iff.mp (hd.trans hd0)
        obtain ⟨w, hw⟩ := hall
        have hw0 : w = 0 := Subsingleton.elim w 0
        rw [hw0] at hw
        exact hw ⟨O.refl 0, O.refl 0⟩
      -- Absolute value in (W, O.R): absW w is w if w ≿ 0 else -w
      let absW : W → W := fun w => if O.R w 0 then w else -w
      have habsW_nonneg : ∀ w : W, O.R (absW w) 0 := by
        intro w
        dsimp only [absW]
        split_ifs with h
        · exact h
        · exact (O.neg_iff w).mpr ((O.complete w 0).resolve_left h)
      have habsW_ge : ∀ w : W, O.R (absW w) w ∧ O.R (absW w) (-w) := by
        intro w
        dsimp only [absW]
        split_ifs with h
        · refine ⟨O.refl w, O.trans w 0 (-w) h ?_⟩
          have h1 : O.R 0 (-w) := by
            have := O.add_compat w (-w) 0 (-w) h (O.refl (-w))
            simpa using this
          exact h1
        · have h0w : O.R 0 w := (O.complete w 0).resolve_left h
          have hnw0 : O.R (-w) 0 := (O.neg_iff w).mpr h0w
          exact ⟨O.trans (-w) 0 w hnw0 h0w, O.refl (-w)⟩
      -- Define u₀ = ∑ i, absW (b i); then u₀ > 0 and every w ∈ W is bounded by some n • u₀!
      let u₀ : W := ∑ i : Fin (Module.finrank K W), absW (b i)
      have hu₀_nonneg : O.R u₀ 0 := by
        have hsum : ∀ (s : Finset (Fin (Module.finrank K W))), O.R (∑ i ∈ s, absW (b i)) 0 := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simpa using O.refl 0
          | cons a s _ ihs =>
            rw [Finset.sum_cons]
            simpa using O.add_compat (absW (b a)) (∑ i ∈ s, absW (b i)) 0 0 (habsW_nonneg (b a)) ihs
        exact hsum Finset.univ
      -- Every element w ∈ W is Archimedean-bounded by u₀: ∃ n : ℕ, O.R ((n : K) • u₀) w
      have hu₀_dom : ∀ w : W, ∃ N : ℕ, O.R (((N : ℕ) : K) • u₀) w ∧ O.R (((N : ℕ) : K) • u₀) (-w) := by
        intro w
        have hw_repr : w = ∑ i : Fin (Module.finrank K W), b.repr w i • b i :=
          (b.sum_repr w).symm
        let M : ℕ := 1 + ∑ i : Fin (Module.finrank K W), Nat.ceil |(b.repr w i : ℝ)|
        have hM_ge : ∀ i : Fin (Module.finrank K W), |(b.repr w i : ℝ)| ≤ (M : ℝ) := by
          intro i
          have h1 : |(b.repr w i : ℝ)| ≤ (Nat.ceil |(b.repr w i : ℝ)| : ℝ) := Nat.le_ceil _
          have h2 : Nat.ceil |(b.repr w i : ℝ)| ≤ M := by
            have := Finset.single_le_sum (fun j _ => Nat.zero_le (Nat.ceil |(b.repr w j : ℝ)|))
              (Finset.mem_univ i)
            omega
          exact h1.trans (Nat.cast_le.mpr h2)
        -- For each i, O.R ((M : K) • absW (b i)) (c • b i) whenever |c| ≤ M
        have hterm : ∀ (v : W) (c : K), |(c : ℝ)| ≤ (M : ℝ) → O.R ((M : K) • absW v) (c • v) := by
          intro v c hc
          have hM_pos : (0 : ℝ) < ((M : K) : ℝ) := by
            push_cast; exact Nat.cast_pos.mpr (by omega)
          rcases lt_trichotomy (c : ℝ) 0 with hlt | heq | hgt
          · have hnc_pos : (0 : ℝ) < ((-c : K) : ℝ) := by simp only [Subfield.coe_neg]; linarith
            have h1 : O.R ((-c) • absW v) ((-c) • (-v)) :=
              O.smul_compat (absW v) (-v) (-c) hnc_pos (habsW_ge v).2
            have h1' : O.R ((-c) • absW v) (c • v) := by
              have : (-c) • (-v) = c • v := by rw [neg_smul, smul_neg, neg_neg]
              rwa [this] at h1
            have hdiff_nn : 0 ≤ ((M : K) : ℝ) - ((-c : K) : ℝ) := by
              push_cast
              have := (abs_le.mp hc).1
              linarith
            have h2 : O.R ((M : K) • absW v) ((-c) • absW v) := by
              rw [O.iff_sub_nonneg, ← sub_smul]
              rcases eq_or_lt_of_le hdiff_nn with hzero | hpos
              · have hsub0 : (M : K) - (-c) = 0 := Subtype.ext (by
                  simp only [Subfield.coe_sub, Subfield.coe_zero]; linarith)
                rw [hsub0, zero_smul]; exact O.refl 0
              · simpa using O.smul_compat (absW v) 0 ((M : K) - (-c)) hpos (habsW_nonneg v)
            exact O.trans _ _ _ h2 h1'
          · have hc0 : c = 0 := Subtype.ext heq
            rw [hc0, zero_smul]
            simpa using O.smul_compat (absW v) 0 (M : K) hM_pos (habsW_nonneg v)
          · have h1 : O.R (c • absW v) (c • v) :=
              O.smul_compat (absW v) v c hgt (habsW_ge v).1
            have hdiff_nn : 0 ≤ ((M : K) : ℝ) - (c : ℝ) := by
              push_cast
              have := (abs_le.mp hc).2
              linarith
            have h2 : O.R ((M : K) • absW v) (c • absW v) := by
              rw [O.iff_sub_nonneg, ← sub_smul]
              rcases eq_or_lt_of_le hdiff_nn with hzero | hpos
              · have hsub0 : (M : K) - c = 0 := Subtype.ext (by
                  simp only [Subfield.coe_sub, Subfield.coe_zero]; linarith)
                rw [hsub0, zero_smul]; exact O.refl 0
              · simpa using O.smul_compat (absW v) 0 ((M : K) - c) hpos (habsW_nonneg v)
            exact O.trans _ _ _ h2 h1
        have hsum_le : ∀ (s : Finset (Fin (Module.finrank K W))) (coeff : Fin (Module.finrank K W) → K),
            (∀ i ∈ s, |(coeff i : ℝ)| ≤ (M : ℝ)) →
            O.R (∑ i ∈ s, (M : K) • absW (b i)) (∑ i ∈ s, coeff i • b i) := by
          intro s coeff hcoeff
          induction s using Finset.cons_induction with
          | empty => simpa using O.refl 0
          | cons a s _ ihs =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact O.add_compat _ _ _ _
              (hterm (b a) (coeff a) (hcoeff a (Finset.mem_cons_self a s)))
              (ihs fun i hi => hcoeff i (Finset.mem_cons_of_mem hi))
        refine ⟨M, ?_, ?_⟩
        · have h1 := hsum_le Finset.univ (fun i => b.repr w i) (fun i _ => hM_ge i)
          rw [← Finset.smul_sum, ← hw_repr] at h1
          exact h1
        · have h1 := hsum_le Finset.univ (fun i => -(b.repr w i)) (fun i _ => by
            simp only [Subfield.coe_neg, abs_neg]; exact hM_ge i)
          have hneg : ∑ i : Fin (Module.finrank K W), (-(b.repr w i)) • b i = -w := by
            conv_rhs => rw [hw_repr]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => by rw [neg_smul]
          rw [← Finset.smul_sum, hneg] at h1
          exact h1
      -- Show u₀ is strictly positive (else all w ∈ W are indifferent to 0!)
      have hu₀_pos : strictRel O.R u₀ 0 := by
        refine ⟨hu₀_nonneg, fun h0u₀ => ?_⟩
        obtain ⟨w, hw⟩ := hall
        apply hw
        obtain ⟨N, hNw, hNnw⟩ := hu₀_dom w
        have hNu₀_indiff : indiffRel O.R ((N : K) • u₀) 0 :=
          O.indiff_smul ⟨hu₀_nonneg, h0u₀⟩ (N : K)
        have h0w : O.R 0 w := O.trans 0 ((N : K) • u₀) w hNu₀_indiff.2 hNw
        have h0nw : O.R 0 (-w) := O.trans 0 ((N : K) • u₀) (-w) hNu₀_indiff.2 hNnw
        have hw0 : O.R w 0 := by
          have := (O.neg_iff (-w)).mpr h0nw
          simpa using this
        exact ⟨hw0, h0w⟩
      -- Define the Dedekind cut functional φ : W → ℝ with φ(u₀) = 1
      let lowerCut (w : W) : Set ℝ :=
        { r : ℝ | ∃ q : ℚ, (q : ℝ) = r ∧ O.R w ((q : K) • u₀) }
      have hcut_ne : ∀ w : W, (lowerCut w).Nonempty := by
        intro w
        obtain ⟨N, _, hNnw⟩ := hu₀_dom w
        refine ⟨-(N : ℝ), -(N : ℚ), by push_cast; rfl, ?_⟩
        have h1 : O.R w (-(((N : ℕ) : K) • u₀)) := by
          have := O.add_compat (((N : ℕ) : K) • u₀) (w - ((N : ℕ) : K) • u₀)
            (-w) (w - ((N : ℕ) : K) • u₀) hNnw (O.refl _)
          have hL : (((N : ℕ) : K) • u₀) + (w - ((N : ℕ) : K) • u₀) = w := by abel
          have hR : (-w) + (w - ((N : ℕ) : K) • u₀) = -(((N : ℕ) : K) • u₀) := by abel
          rwa [hL, hR] at this
        have hcast : ((-(N : ℚ) : ℚ) : K) = -(((N : ℕ) : K)) := by push_cast; rfl
        rw [hcast, neg_smul]
        exact h1
      have hcut_bdd : ∀ w : W, BddAbove (lowerCut w) := by
        intro w
        obtain ⟨N, hNw, _⟩ := hu₀_dom w
        refine ⟨(N : ℝ), ?_⟩
        rintro r ⟨q, rfl, hqw⟩
        by_contra hlt
        push Not at hlt
        have hdiff_pos : (0 : ℝ) < (((q : K) - ((N : ℕ) : K) : K) : ℝ) := by
          push_cast
          linarith
        have h1 : O.R (((N : ℕ) : K) • u₀) ((q : K) • u₀) :=
          O.trans _ w _ hNw hqw
        have h2 : O.R 0 (((q : K) - ((N : ℕ) : K)) • u₀) := by
          rw [sub_smul]
          have := O.add_compat (((N : ℕ) : K) • u₀) (-(((N : ℕ) : K) • u₀))
            ((q : K) • u₀) (-(((N : ℕ) : K) • u₀)) h1 (O.refl _)
          simpa [sub_eq_add_neg] using this
        have h3 := O.smul_pos_strict hdiff_pos hu₀_pos
        exact h3.2 h2
      let φ_fn : W → ℝ := fun w => sSup (lowerCut w)
      -- Characterization of φ_fn via rational bounds
      have hφ_gt_rat : ∀ (w : W) (q : ℚ), (q : ℝ) < φ_fn w → O.R w ((q : K) • u₀) := by
        intro w q hlt
        obtain ⟨r, ⟨q', rfl, hq'⟩, hqq'⟩ := exists_lt_of_lt_csSup (hcut_ne w) hlt
        have hdiff_pos : (0 : ℝ) < (((q' : K) - (q : K) : K) : ℝ) := by
          push_cast; linarith
        have hstep : O.R ((q' : K) • u₀) ((q : K) • u₀) := by
          rw [O.iff_sub_nonneg, ← sub_smul]
          simpa using O.smul_compat u₀ 0 ((q' : K) - (q : K)) hdiff_pos hu₀_pos.1
        exact O.trans w ((q' : K) • u₀) ((q : K) • u₀) hq' hstep
      have hφ_lt_rat : ∀ (w : W) (q : ℚ), φ_fn w < (q : ℝ) → O.R ((q : K) • u₀) w := by
        intro w q hlt
        have hnot : ¬ O.R w ((q : K) • u₀) := by
          intro hle
          have hmem : (q : ℝ) ∈ lowerCut w := ⟨q, rfl, hle⟩
          have := le_csSup (hcut_bdd w) hmem
          linarith
        exact (O.complete w ((q : K) • u₀)).resolve_left hnot
      -- φ_fn is monotonic with respect to O.R
      have hφ_mono : ∀ u v : W, O.R u v → φ_fn v ≤ φ_fn u := by
        intro u v huv
        apply csSup_le (hcut_ne v)
        rintro r ⟨q, rfl, hq⟩
        exact le_csSup (hcut_bdd u) ⟨q, rfl, O.trans u v ((q : K) • u₀) huv hq⟩
      -- φ_fn(u₀) = 1
      have hφ_u₀ : φ_fn u₀ = 1 := by
        apply le_antisymm
        · apply csSup_le (hcut_ne u₀)
          rintro r ⟨q, rfl, hq⟩
          by_contra hlt
          push Not at hlt
          have hdiff_pos : (0 : ℝ) < (((q : K) - 1 : K) : ℝ) := by
            push_cast; linarith
          have hst := O.smul_pos_strict hdiff_pos hu₀_pos
          have hrev : O.R 0 (((q : K) - 1) • u₀) := by
            rw [sub_smul, one_smul]
            have := O.add_compat u₀ (-u₀) ((q : K) • u₀) (-u₀) hq (O.refl (-u₀))
            simpa [sub_eq_add_neg] using this
          exact hst.2 hrev
        · exact le_csSup (hcut_bdd u₀) ⟨1, by simp, by simp [O.refl]⟩
      -- φ_fn is additive
      have hφ_add : ∀ u v : W, φ_fn (u + v) = φ_fn u + φ_fn v := by
        intro u v
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          set δ := (φ_fn (u + v) - (φ_fn u + φ_fn v)) / 3 with hδ_def
          have hδ : 0 < δ := by linarith
          obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show φ_fn u < φ_fn u + δ by linarith)
          obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show φ_fn v < φ_fn v + δ by linarith)
          have hu1 := hφ_lt_rat u q₁ hq₁a
          have hv1 := hφ_lt_rat v q₂ hq₂a
          have huv1 : O.R (((q₁ + q₂ : ℚ) : K) • u₀) (u + v) := by
            have hcast : ((q₁ + q₂ : ℚ) : K) • u₀ = (q₁ : K) • u₀ + (q₂ : K) • u₀ := by
              rw [Rat.cast_add, add_smul]
            rw [hcast]
            exact O.add_compat _ _ _ _ hu1 hv1
          obtain ⟨q₃, hq₃a, hq₃b⟩ := exists_rat_btwn (show (q₁ : ℝ) + (q₂ : ℝ) < φ_fn (u + v) by linarith)
          have huv2 := hφ_gt_rat (u + v) q₃ hq₃b
          have htr := O.trans _ (u + v) _ huv1 huv2
          have hdiff_pos : (0 : ℝ) < (((q₃ : K) - ((q₁ + q₂ : ℚ) : K) : K) : ℝ) := by
            push_cast; linarith
          have hst := O.smul_pos_strict hdiff_pos hu₀_pos
          have hrev : O.R 0 (((q₃ : K) - ((q₁ + q₂ : ℚ) : K)) • u₀) := by
            rw [sub_smul]
            have := O.add_compat (((q₁ + q₂ : ℚ) : K) • u₀) (-(((q₁ + q₂ : ℚ) : K) • u₀))
              ((q₃ : K) • u₀) (-(((q₁ + q₂ : ℚ) : K) • u₀)) htr (O.refl _)
            simpa [sub_eq_add_neg] using this
          exact hst.2 hrev
        · by_contra hlt
          push Not at hlt
          set δ := ((φ_fn u + φ_fn v) - φ_fn (u + v)) / 3 with hδ_def
          have hδ : 0 < δ := by linarith
          obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show φ_fn u - δ < φ_fn u by linarith)
          obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show φ_fn v - δ < φ_fn v by linarith)
          have hu1 := hφ_gt_rat u q₁ hq₁b
          have hv1 := hφ_gt_rat v q₂ hq₂b
          have huv1 : O.R (u + v) (((q₁ + q₂ : ℚ) : K) • u₀) := by
            have hcast : ((q₁ + q₂ : ℚ) : K) • u₀ = (q₁ : K) • u₀ + (q₂ : K) • u₀ := by
              rw [Rat.cast_add, add_smul]
            rw [hcast]
            exact O.add_compat _ _ _ _ hu1 hv1
          have hmem : ((q₁ + q₂ : ℚ) : ℝ) ∈ lowerCut (u + v) := ⟨q₁ + q₂, rfl, huv1⟩
          have hle := le_csSup (hcut_bdd (u + v)) hmem
          push_cast at hle
          have hle' : ((q₁ : ℝ) + q₂) ≤ φ_fn (u + v) := hle
          linarith
      -- φ_fn(0) = 0 and φ_fn(-w) = -φ_fn(w)
      have hφ_zero : φ_fn 0 = 0 := by
        have := hφ_add 0 0; simp only [add_zero] at this; linarith
      have hφ_neg : ∀ w : W, φ_fn (-w) = -φ_fn w := by
        intro w
        have := hφ_add w (-w)
        rw [add_neg_cancel, hφ_zero] at this
        linarith
      -- φ_fn is K-linear: φ_fn(r • w) = r * φ_fn(w)
      have hφ_smul_pos : ∀ (r : K) (w : W), (0 : ℝ) < (r : ℝ) → φ_fn (r • w) = (r : ℝ) * φ_fn w := by
        intro r w hr
        have hr_ne : r ≠ 0 := by intro h0; rw [h0] at hr; simp at hr
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn (show (r : ℝ) * φ_fn w < φ_fn (r • w) by exact hgt)
          have h1 : O.R (r • w) ((q : K) • u₀) := hφ_gt_rat (r • w) q hqb
          -- Pick rational p with φ_fn w < p < q / r
          have hlt' : φ_fn w < (q : ℝ) / (r : ℝ) := (lt_div_iff₀ hr).mpr (by linarith)
          obtain ⟨p, hpa, hpb⟩ := exists_rat_btwn hlt'
          have h2 : O.R ((p : K) • u₀) w := hφ_lt_rat w p hpa
          have h3 : O.R ((r * (p : K)) • u₀) (r • w) := by
            rw [mul_smul]; exact O.smul_compat _ _ r hr h2
          have htr := O.trans _ (r • w) _ h3 h1
          have hdiff_pos : (0 : ℝ) < (((q : K) - r * (p : K) : K) : ℝ) := by
            push_cast
            have := (lt_div_iff₀ hr).mp hpb
            linarith
          have hst := O.smul_pos_strict hdiff_pos hu₀_pos
          have hrev : O.R 0 (((q : K) - r * (p : K)) • u₀) := by
            rw [sub_smul]
            have := O.add_compat ((r * (p : K)) • u₀) (-((r * (p : K)) • u₀))
              ((q : K) • u₀) (-((r * (p : K)) • u₀)) htr (O.refl _)
            simpa [sub_eq_add_neg] using this
          exact hst.2 hrev
        · by_contra hlt
          push Not at hlt
          obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn (show φ_fn (r • w) < (r : ℝ) * φ_fn w by exact hlt)
          have h1 : O.R ((q : K) • u₀) (r • w) := hφ_lt_rat (r • w) q hqa
          have hlt' : (q : ℝ) / (r : ℝ) < φ_fn w := (div_lt_iff₀ hr).mpr (by linarith)
          obtain ⟨p, hpa, hpb⟩ := exists_rat_btwn hlt'
          have h2 : O.R w ((p : K) • u₀) := hφ_gt_rat w p hpb
          have h3 : O.R (r • w) ((r * (p : K)) • u₀) := by
            rw [mul_smul]; exact O.smul_compat _ _ r hr h2
          have htr := O.trans _ (r • w) _ h1 h3
          have hdiff_pos : (0 : ℝ) < (((r * (p : K) - (q : K)) : K) : ℝ) := by
            push_cast
            have := (div_lt_iff₀ hr).mp hpa
            linarith
          have hst := O.smul_pos_strict hdiff_pos hu₀_pos
          have hrev : O.R 0 (((r * (p : K) - (q : K))) • u₀) := by
            rw [sub_smul]
            have := O.add_compat ((q : K) • u₀) (-((q : K) • u₀))
              ((r * (p : K)) • u₀) (-((q : K) • u₀)) htr (O.refl _)
            simpa [sub_eq_add_neg] using this
          exact hst.2 hrev
      have hφ_smul : ∀ (r : K) (w : W), φ_fn (r • w) = (r : ℝ) * φ_fn w := by
        intro r w
        rcases lt_trichotomy (r : ℝ) 0 with hlt | heq | hgt
        · have hnr : (0 : ℝ) < ((-r : K) : ℝ) := by simp only [Subfield.coe_neg]; linarith
          have h1 := hφ_smul_pos (-r) w hnr
          rw [neg_smul, hφ_neg] at h1
          simp only [Subfield.coe_neg] at h1
          linarith
        · have hr0 : r = 0 := Subtype.ext heq
          rw [hr0, zero_smul, hφ_zero, Subfield.coe_zero, zero_mul]
        · exact hφ_smul_pos r w hgt
      -- Key property: φ_fn w > 0 → strictRel O.R w 0
      have hφ_pos_implies_strict : ∀ w : W, 0 < φ_fn w → strictRel O.R w 0 := by
        intro w hpos
        obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hpos
        have h1 : O.R w ((q : K) • u₀) := hφ_gt_rat w q hqb
        have hq_pos : (0 : ℝ) < ((q : K) : ℝ) := by push_cast; exact hqa
        have h2 : strictRel O.R ((q : K) • u₀) 0 := O.smul_pos_strict hq_pos hu₀_pos
        refine ⟨O.trans w ((q : K) • u₀) 0 h1 h2.1, fun h0w => h2.2 (O.trans 0 w ((q : K) • u₀) h0w h1)⟩
      -- Package φ_fn as a K-linear map φ : W →ₗ[K] ℝ
      let φ : W →ₗ[K] ℝ :=
        { toFun := φ_fn
          map_add' := hφ_add
          map_smul' := fun r w => by simp only [RingHom.id_apply]; rw [hφ_smul r w]; rfl }
      -- Consider W' = LinearMap.ker φ; since φ u₀ = 1 ≠ 0, W' < ⊤ so finrank K W' < d!
      let W' : Submodule K W := LinearMap.ker φ
      have hW'_ne_top : W' ≠ ⊤ := by
        intro htop
        have hu₀_mem : u₀ ∈ W' := htop.symm ▸ Submodule.mem_top
        have h0 : φ u₀ = 0 := hu₀_mem
        change φ_fn u₀ = 0 at h0
        linarith [hφ_u₀]
      have hfinrank_lt : Module.finrank K W' < d := by
        rw [← hd]
        exact Submodule.finrank_lt hW'_ne_top
      -- Apply strong induction hypothesis to (W', O.restrict W')
      obtain ⟨ψ', hψ'⟩ := ih (Module.finrank K W') hfinrank_lt rfl (O.restrict W')
      -- Extend each functional in ψ' from W' to W via LinearMap.exists_extend
      have hext : ∀ χ : W' →ₗ[K] ℝ, ∃ χ_ext : W →ₗ[K] ℝ, χ_ext.comp W'.subtype = χ :=
        fun χ => LinearMap.exists_extend χ
      let ψ_tail : List (W →ₗ[K] ℝ) := ψ'.map fun χ => (hext χ).choose
      have hψ_tail_eq : ∀ (w : W'),
          (ψ_tail.map fun f => f w.1) = (ψ'.map fun χ => χ w) := by
        intro w
        dsimp only [ψ_tail]
        rw [List.map_map]
        refine List.map_congr_left fun χ _ => ?_
        exact LinearMap.congr_fun (hext χ).choose_spec w
      -- Assemble ψ := φ :: ψ_tail
      refine ⟨φ :: ψ_tail, fun w => ?_⟩
      constructor
      · constructor
        · intro hst
          have hφ_nn : 0 ≤ φ w := by
            have := hφ_mono w 0 hst.1
            simpa [φ, hφ_zero] using this
          rcases eq_or_lt_of_le hφ_nn with hφ0 | hφpos
          · right
            refine ⟨hφ0.symm, ?_⟩
            have hwW' : w ∈ W' := hφ0.symm
            have hst' : strictRel (O.restrict W').R ⟨w, hwW'⟩ 0 := hst
            have hlex' := (hψ' ⟨w, hwW'⟩).1.mp hst'
            rw [← hψ_tail_eq ⟨w, hwW'⟩] at hlex'
            exact hlex'
          · exact Or.inl hφpos
        · rintro (hφpos | ⟨hφ0, hlex⟩)
          · exact hφ_pos_implies_strict w hφpos
          · have hwW' : w ∈ W' := hφ0
            rw [hψ_tail_eq ⟨w, hwW'⟩] at hlex
            exact (hψ' ⟨w, hwW'⟩).1.mpr hlex
      · constructor
        · intro hind
          have hφ0 : φ w = 0 := by
            have h1 := hφ_mono w 0 hind.1
            have h2 := hφ_mono 0 w hind.2
            simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, hφ_zero] at h1 h2 ⊢
            linarith
          have hwW' : w ∈ W' := hφ0
          have hind' : indiffRel (O.restrict W').R ⟨w, hwW'⟩ 0 := hind
          have htail0 := (hψ' ⟨w, hwW'⟩).2.mp hind'
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf_tail
          · exact hφ0
          · obtain ⟨χ, hχ_mem, rfl⟩ := List.mem_map.mp hf_tail
            have heq := LinearMap.congr_fun (hext χ).choose_spec ⟨w, hwW'⟩
            simpa only [LinearMap.comp_apply, Submodule.coe_subtype, htail0 χ hχ_mem] using heq
        · intro hall0
          have hφ0 : φ w = 0 := hall0 φ (List.mem_cons_self)
          have hwW' : w ∈ W' := hφ0
          have htail0 : ∀ χ ∈ ψ', χ ⟨w, hwW'⟩ = 0 := by
            intro χ hχ
            have hmem : (hext χ).choose ∈ ψ_tail := List.mem_map.mpr ⟨χ, hχ, rfl⟩
            have h0 := hall0 _ (List.mem_cons_of_mem _ hmem)
            have heq := LinearMap.congr_fun (hext χ).choose_spec ⟨w, hwW'⟩
            simpa only [LinearMap.comp_apply, Submodule.coe_subtype] using heq.symm.trans h0
          exact (hψ' ⟨w, hwW'⟩).2.mpr htail0

/-- Every finite-dimensional `OrderedKVec K W` with a distinguished unit `e > 0` admits,
for every finite subset `S ⊆ W`, a real-valued `K`-linear functional `E : W →ₗ[K] ℝ` with
`E e = 1` that agrees strictly with `O.R` on all elements of `S`. -/
private lemma exists_real_functional_on_finset {K : Subfield ℝ} {W : Type u}
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (O : OrderedKVec K W) (e : W) (he : strictRel O.R e 0) (S : Finset W) :
    ∃ E : W →ₗ[K] ℝ,
      E e = 1 ∧
      ∀ w ∈ S, (strictRel O.R w 0 → 0 < E w) ∧ (indiffRel O.R w 0 → E w = 0) := by
  obtain ⟨ψ, hψ⟩ := exists_lex_rep_finDim (Module.finrank K W) rfl O
  have he_lex : LexPos (ψ.map fun φ => φ e) := (hψ e).1.mp he
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_pos_eval_of_lexPos _ he_lex
  -- For each w ∈ S with strictRel O.R w 0, pick δ_w > 0 making the polynomial positive on (0, δ_w)
  let Spos : Finset W := S.filter (fun w => strictRel O.R w 0)
  have hδ_w : ∀ w ∈ Spos, ∃ δ : ℝ, 0 < δ ∧
      ∀ ε : ℝ, 0 < ε → ε < δ →
        0 < ∑ j : Fin ψ.length, ε ^ (j : ℕ) * (ψ.get j) w := by
    intro w hw
    have hst : strictRel O.R w 0 := (Finset.mem_filter.mp hw).2
    obtain ⟨δ, hδp, hδ⟩ := exists_pos_eval_of_lexPos _ ((hψ w).1.mp hst)
    refine ⟨δ, hδp, fun ε hεp hεlt => ?_⟩
    have h1 := hδ ε hεp hεlt
    have hlen : (ψ.map fun φ => φ w).length = ψ.length := List.length_map _
    have hsum_eq : (∑ j : Fin (ψ.map fun φ => φ w).length, ε ^ (j : ℕ) * (ψ.map fun φ => φ w).get j) =
        ∑ j : Fin ψ.length, ε ^ (j : ℕ) * (ψ.get j) w := by
      refine Finset.sum_bij (fun j _ => j.cast hlen) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by ext; simpa using congrArg Fin.val h)
        (fun b _ => ⟨b.cast hlen.symm, Finset.mem_univ _, by ext; simp⟩)
        (fun j _ => by simp)
    rwa [hsum_eq] at h1
  -- Take ε smaller than δ₀ and every δ_w for w ∈ Spos
  let δ_min : ℝ := Finset.inf' (insert δ₀ (Spos.attach.image fun w => (hδ_w w.1 w.2).choose))
    (Finset.insert_nonempty _ _) id
  have hδ_min_pos : 0 < δ_min := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · exact hδ₀_pos
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx_img
      exact (hδ_w w.1 w.2).choose_spec.1
  set ε : ℝ := δ_min / 2 with hε_def
  have hε_pos : 0 < ε := by positivity
  have hε_lt_δ₀ : ε < δ₀ := by
    have hle : δ_min ≤ δ₀ := Finset.inf'_le id (Finset.mem_insert_self _ _)
    linarith
  have hε_lt_w : ∀ w (hw : w ∈ Spos), ε < (hδ_w w hw).choose := by
    intro w hw
    have hmem : (hδ_w w hw).choose ∈ insert δ₀ (Spos.attach.image fun x => (hδ_w x.1 x.2).choose) :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩)
    have hle : δ_min ≤ (hδ_w w hw).choose := Finset.inf'_le id hmem
    linarith
  -- Define raw linear map E₀(w) = ∑ j, ε^j * (ψ.get j) w
  let E₀ : W →ₗ[K] ℝ := ∑ j : Fin ψ.length, (ε ^ (j : ℕ)) • (ψ.get j)
  have hE₀_apply : ∀ w : W, E₀ w = ∑ j : Fin ψ.length, ε ^ (j : ℕ) * (ψ.get j) w := by
    intro w
    simp [E₀, LinearMap.sum_apply, smul_eq_mul]
  have hE₀_e_pos : 0 < E₀ e := by
    rw [hE₀_apply e]
    have h1 := hδ₀ ε hε_pos hε_lt_δ₀
    have hlen : (ψ.map fun φ => φ e).length = ψ.length := List.length_map _
    have hsum_eq : (∑ j : Fin (ψ.map fun φ => φ e).length, ε ^ (j : ℕ) * (ψ.map fun φ => φ e).get j) =
        ∑ j : Fin ψ.length, ε ^ (j : ℕ) * (ψ.get j) e := by
      refine Finset.sum_bij (fun j _ => j.cast hlen) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by ext; simpa using congrArg Fin.val h)
        (fun b _ => ⟨b.cast hlen.symm, Finset.mem_univ _, by ext; simp⟩)
        (fun j _ => by simp)
    rwa [hsum_eq] at h1
  -- Normalize: E := (E₀ e)⁻¹ • E₀
  let E : W →ₗ[K] ℝ := (E₀ e)⁻¹ • E₀
  refine ⟨E, ?_, fun w hw => ⟨?_, ?_⟩⟩
  · simp [E, inv_mul_cancel₀ (ne_of_gt hE₀_e_pos)]
  · intro hst
    have hw_pos : w ∈ Spos := Finset.mem_filter.mpr ⟨hw, hst⟩
    have hpos_w : 0 < E₀ w := by
      rw [hE₀_apply w]
      exact (hδ_w w hw_pos).choose_spec.2 ε hε_pos (hε_lt_w w hw_pos)
    simp only [E, LinearMap.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hE₀_e_pos) hpos_w
  · intro hind
    have hall0 := (hψ w).2.mp hind
    have hE₀_0 : E₀ w = 0 := by
      rw [hE₀_apply w]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hall0 (ψ.get j) (List.get_mem _ _), mul_zero]
    simp [E, hE₀_0]

/-- Ultraproduct ordered field extension of `ℝ` over an index type `I` with an ultrafilter `U`. -/
private noncomputable def ultraproductField {I : Type u} (U : Ultrafilter I) :
    OrderedFieldExtension.{u} := by
  let F := Filter.Germ (U : Filter I) ℝ
  letI : LinearOrder F := Filter.Germ.instLinearOrder
  letI : Field F := Filter.Germ.instField
  letI : IsStrictOrderedRing F := Filter.Germ.instIsStrictOrderedRing
  exact
    { F := F
      field := inferInstance
      linearOrder := inferInstance
      strictOrderedRing := inferInstance
      emb :=
        { toFun := fun r => (r : F)
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      emb_strictMono := fun a b hab => Filter.Germ.coe_lt.mpr (Filter.Eventually.of_forall fun _ => hab) }

/-- For a finite set S in an ordered K-vector space with a strictly positive unit e, there is
a real-valued K-linear functional normalised at e that represents the order on S. -/
private lemma exists_functional_rep_on_finset {K : Subfield ℝ} {V : Type u}
    [AddCommGroup V] [Module K V]
    (O : OrderedKVec K V) (e : V) (he_pos : strictRel O.R e 0) (S : Finset V) :
    ∃ E_S : V →ₗ[K] ℝ, E_S e = 1 ∧ ∀ u ∈ S, ∀ v ∈ S, O.R u v ↔ E_S v ≤ E_S u := by
  let T : Finset V := insert e (S ∪ (S ×ˢ S).image (fun p => p.1 - p.2))
  let W : Submodule K V := Submodule.span K (T : Set V)
  haveI : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Finset.finite_toSet T)
  have heW : e ∈ W := Submodule.subset_span (Finset.mem_insert_self e _)
  let eW : W := ⟨e, heW⟩
  have heW_pos : strictRel (O.restrict W).R eW 0 := he_pos
  let T_W : Finset W := T.attach.image fun x => ⟨x.1, Submodule.subset_span x.2⟩
  obtain ⟨E_W, hE_We, hE_W_rep⟩ :=
    exists_real_functional_on_finset (O.restrict W) eW heW_pos T_W
  obtain ⟨E_S, hE_S_ext⟩ := LinearMap.exists_extend E_W
  have hE_S_eq : ∀ x : W, E_S x.1 = E_W x :=
    fun x => LinearMap.congr_fun hE_S_ext x
  refine ⟨E_S, by rw [← hE_We]; exact hE_S_eq eW, fun u hu v hv => ?_⟩
  have huvT : u - v ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩))
  have hvuT : v - u ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(v, u), Finset.mem_product.mpr ⟨hv, hu⟩, rfl⟩))
  have huv_W : ⟨u - v, Submodule.subset_span huvT⟩ ∈ T_W :=
    Finset.mem_image.mpr ⟨⟨u - v, huvT⟩, Finset.mem_attach _ _, rfl⟩
  have hvu_W : ⟨v - u, Submodule.subset_span hvuT⟩ ∈ T_W :=
    Finset.mem_image.mpr ⟨⟨v - u, hvuT⟩, Finset.mem_attach _ _, rfl⟩
  constructor
  · intro huv
    by_cases hvu : O.R v u
    · have hind : indiffRel (O.restrict W).R ⟨u - v, Submodule.subset_span huvT⟩ 0 :=
        ⟨(O.iff_sub_nonneg u v).mp huv, by
          have h1 := (O.iff_sub_nonneg v u).mp hvu
          have h2 : v - u = -(u - v) := by abel
          rw [h2] at h1
          exact (O.neg_iff (u - v)).mp h1⟩
      have h0 := (hE_W_rep _ huv_W).2 hind
      rw [← hE_S_eq ⟨u - v, Submodule.subset_span huvT⟩, map_sub] at h0
      linarith
    · have hst : strictRel (O.restrict W).R ⟨u - v, Submodule.subset_span huvT⟩ 0 :=
        (O.strict_iff_sub_pos u v).mp ⟨huv, hvu⟩
      have hpos := (hE_W_rep _ huv_W).1 hst
      rw [← hE_S_eq ⟨u - v, Submodule.subset_span huvT⟩, map_sub] at hpos
      linarith
  · intro hle
    by_contra hnot
    have hvu : O.R v u := (O.complete u v).resolve_left hnot
    have hst : strictRel (O.restrict W).R ⟨v - u, Submodule.subset_span hvuT⟩ 0 :=
      (O.strict_iff_sub_pos v u).mp ⟨hvu, hnot⟩
    have hpos := (hE_W_rep _ hvu_W).1 hst
    rw [← hE_S_eq ⟨v - u, Submodule.subset_span hvuT⟩, map_sub] at hpos
    linarith

end RepProof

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
  -- I ↔ II follows immediately from Proposition 4.3
  have h12 : (IsWeakOrderOn L R ∧ IsKLinearCoherentSystem K L R) ↔
      (IsWeakOrderOn L R ∧ IsKLinearComparativeExpectationStructure K L R) := by
    have hp43 := proposition_4_3 K L hL.1 R
    constructor
    · rintro ⟨hwo, hcoh⟩
      have hpre : IsPreorderOn L R := ⟨fun x hx => (hwo.1 x hx x hx).elim id id, hwo.2⟩
      exact ⟨hwo, ((hp43.2.2 hwo.1).2.mpr ⟨hpre, hcoh⟩).2⟩
    · rintro ⟨hwo, hstruct⟩
      have hpre : IsPreorderOn L R := ⟨fun x hx => (hwo.1 x hx x hx).elim id id, hwo.2⟩
      exact ⟨hwo, (hp43.2.1 ⟨hpre, hstruct⟩).2⟩
  -- III ⇒ II is straightforward
  have h32 : (∃ (F : OrderedFieldExtension.{u}) (E : (Ω → ℝ) → F.F),
        IsKLinearFinitelyAdditiveExpectation K L F E ∧
        ∀ f ∈ L, ∀ g ∈ L, R f g ↔ E g ≤ E f) →
      (IsWeakOrderOn L R ∧ IsKLinearComparativeExpectationStructure K L R) := by
    rintro ⟨F, E, hE, hrep⟩
    refine ⟨⟨fun f hf g hg => ?_, fun f hf g hg k hk hfg hgk => ?_⟩, hL.1, ?_, ?_, ?_⟩
    · rcases le_total (E g) (E f) with h1 | h2
      · exact Or.inl ((hrep f hf g hg).mpr h1)
      · exact Or.inr ((hrep g hg f hf).mpr h2)
    · exact (hrep f hf k hk).mpr (((hrep g hg k hk).mp hgk).trans ((hrep f hf g hg).mp hfg))
    · intro f hf f' hf' g hg g' hg' hfg hfg'
      have h1 := (hrep f hf g hg).mp hfg
      have h2 := (hrep f' hf' g' hg').mp hfg'
      have hfadd := isKLinearSpace_add hL.1 hf hf'
      have hgadd := isKLinearSpace_add hL.1 hg hg'
      rw [hrep _ hfadd _ hgadd]
      have hEf := hE.e2 f hf f' hf' 1 K.one_mem 1 K.one_mem
      have hEg := hE.e2 g hg g' hg' 1 K.one_mem 1 K.one_mem
      simp only [one_mul, map_one] at hEf hEg
      rw [hEf, hEg]
      exact add_le_add h1 h2
    · intro f hf g hg r hrK hrpos hfg
      have h1 := (hrep f hf g hg).mp hfg
      have hrf := isKLinearSpace_smul hL.1 hf hrK
      have hrg := isKLinearSpace_smul hL.1 hg hrK
      rw [hrep _ hrf _ hrg]
      have hEf := hE.e2 f hf f hf r hrK 0 K.zero_mem
      have hEg := hE.e2 g hg g hg r hrK 0 K.zero_mem
      simp only [zero_mul, add_zero, map_zero] at hEf hEg
      rw [hEf, hEg]
      have hFr_pos : (0 : F.F) < F.emb r := by
        simpa only [map_zero] using F.emb_strictMono hrpos
      exact mul_le_mul_of_nonneg_left h1 hFr_pos.le
    · intro f hf g hg hwd hgf
      have h1 := (hrep g hg f hf).mp hgf
      have h2 := hE.e3 f hf g hg hwd
      exact not_lt_of_ge h1 h2
  -- II ⇒ III via finite-dimensional lexicographic representations + ultraproduct
  have h23 : (IsWeakOrderOn L R ∧ IsKLinearComparativeExpectationStructure K L R) →
      ∃ (F : OrderedFieldExtension.{u}) (E : (Ω → ℝ) → F.F),
        IsKLinearFinitelyAdditiveExpectation K L F E ∧
        ∀ f ∈ L, ∀ g ∈ L, R f g ↔ E g ≤ E f := by
    rintro ⟨hwo, hstruct⟩
    -- Package L as a K-submodule V_L of (Ω → ℝ)
    let V_L : Submodule K (Ω → ℝ) :=
      { carrier := L
        add_mem' := fun hf hg => isKLinearSpace_add hL.1 hf hg
        zero_mem' := isKLinearSpace_zero hL.1 hL.2
        smul_mem' := fun r _ hf => isKLinearSpace_smul hL.1 hf r.2 }
    -- Package (V_L, R) as an OrderedKVec K V_L
    let O : OrderedKVec K V_L :=
      { R := fun u v => R u.1 v.1
        complete := fun u v => hwo.1 u.1 u.2 v.1 v.2
        trans := fun u v w => hwo.2 u.1 u.2 v.1 v.2 w.1 w.2
        add_compat := fun u u' v v' => hstruct.q1 u.1 u.2 u'.1 u'.2 v.1 v.2 v'.1 v'.2
        smul_compat := fun u v r hr => hstruct.q2 u.1 u.2 v.1 v.2 r.1 r.2 hr }
    let e : V_L := ⟨constGamble 1, hL.2⟩
    have he_pos : strictRel O.R e 0 := by
      have hwd : WeaklyDominates (constGamble (Ω := Ω) 1) (constGamble 0) :=
        ⟨fun _ => zero_le_one, let ⟨ω₀⟩ := ‹Nonempty Ω›; ⟨ω₀, zero_lt_one⟩⟩
      have hnot : ¬ R (constGamble 0) (constGamble 1) :=
        hstruct.q3 (constGamble 1) hL.2 (constGamble 0) (isKLinearSpace_zero hL.1 hL.2) hwd
      exact ⟨(hwo.1 _ hL.2 _ (isKLinearSpace_zero hL.1 hL.2)).resolve_right hnot, hnot⟩
    -- Index set I = Finset V_L; for each finite set S ⊆ V_L, pick a K-linear functional E_S : V_L →ₗ[K] ℝ
    -- that has E_S e = 1 and represents O.R strictly on all differences {u - v | u, v ∈ S}
    let I := Finset V_L
    have hE_S : ∀ S : I, ∃ E_S : V_L →ₗ[K] ℝ,
        E_S e = 1 ∧
        ∀ u ∈ S, ∀ v ∈ S, R u.1 v.1 ↔ E_S v ≤ E_S u :=
      fun S => exists_functional_rep_on_finset O e he_pos S
    let E_fam : I → (V_L →ₗ[K] ℝ) := fun S => (hE_S S).choose
    have hE_fam_e : ∀ S : I, E_fam S e = 1 := fun S => (hE_S S).choose_spec.1
    have hE_fam_rep : ∀ S : I, ∀ u ∈ S, ∀ v ∈ S, R u.1 v.1 ↔ E_fam S v ≤ E_fam S u :=
      fun S => (hE_S S).choose_spec.2
    -- Take an ultrafilter U extending Filter.atTop on I = Finset V_L
    let U : Ultrafilter I := Ultrafilter.of (Filter.atTop : Filter I)
    have hU_le : (U : Filter I) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
    let F : OrderedFieldExtension.{u} := ultraproductField U
    let E : (Ω → ℝ) → F.F := fun f =>
      if hf : f ∈ L then
        (Filter.Germ.ofFun (fun S : I => E_fam S ⟨f, hf⟩) : Filter.Germ (U : Filter I) ℝ)
      else 0
    have hE_mem : ∀ (u : V_L), E u.1 =
        (Filter.Germ.ofFun (fun S : I => E_fam S u) : Filter.Germ (U : Filter I) ℝ) := by
      intro u; exact dite_eq_left u.2
    have hE_rep : ∀ f ∈ L, ∀ g ∈ L, R f g ↔ E g ≤ E f := by
      intro f hf g hg
      let u : V_L := ⟨f, hf⟩
      let v : V_L := ⟨g, hg⟩
      change R u.1 v.1 ↔ E v.1 ≤ E u.1
      rw [hE_mem u, hE_mem v]
      let S₀ : I := {u, v}
      have hEv : ∀ᶠ S : I in (U : Filter I), S₀ ⊆ S := hU_le (Filter.eventually_ge_atTop S₀)
      constructor
      · intro huv
        exact Filter.Germ.coe_le.mpr (hEv.mono fun S hS =>
          (hE_fam_rep S u (hS (Finset.mem_insert_self u {v}))
            v (hS (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))).mp huv)
      · intro hle
        have hle_ev : ∀ᶠ S : I in (U : Filter I), E_fam S v ≤ E_fam S u :=
          Filter.Germ.coe_le.mp hle
        have hboth : ∀ᶠ S : I in (U : Filter I), S₀ ⊆ S ∧ E_fam S v ≤ E_fam S u :=
          hEv.and hle_ev
        obtain ⟨S, hS, hS_le⟩ := hboth.exists
        exact (hE_fam_rep S u (hS (Finset.mem_insert_self u {v}))
          v (hS (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))).mpr hS_le
    refine ⟨F, E, ⟨hL, ?_, ?_, ?_⟩, hE_rep⟩
    · -- (E1): E(1) = 1
      change E e.1 = 1
      rw [hE_mem e]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun S => hE_fam_e S)
    · -- (E2): K-linearity
      intro f hf g hg r hrK s hsK
      let u : V_L := ⟨f, hf⟩
      let v : V_L := ⟨g, hg⟩
      let rK : K := ⟨r, hrK⟩
      let sK : K := ⟨s, hsK⟩
      let w : V_L := rK • u + sK • v
      have hw_val : w.1 = fun ω => r * f ω + s * g ω := rfl
      rw [← hw_val, hE_mem w, hE_mem u, hE_mem v]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun S => by
        change E_fam S (rK • u + sK • v) = r * E_fam S u + s * E_fam S v
        rw [map_add, LinearMap.map_smul, LinearMap.map_smul]
        rfl)
    · -- (E3): Weak dominance
      intro f hf g hg hwd
      have hnot_gf : ¬ R g f := hstruct.q3 f hf g hg hwd
      have hnot_le : ¬ E f ≤ E g := fun hle => hnot_gf ((hE_rep g hg f hf).mpr hle)
      exact lt_of_not_ge hnot_le
  exact ⟨h12, ⟨h23, h32⟩⟩

end NumericalRepresentation

end ComparativeExpectations
