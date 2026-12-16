module

public import ComparativeExpectations.Basic

@[expose] public section

open scoped BigOperators Classical

universe u

namespace ComparativeExpectations

/-! ## Section 2: De Finetti's Criterion of Coherence -/

section DeFinetti

variable {Ω : Type u}

/-- A gamble `f : Ω → ℝ` is bounded if `∃ n : ℕ, ∀ ω, |f ω| ≤ n` (footnote 4, p. 822). -/
def IsBoundedGamble (f : Ω → ℝ) : Prop :=
  ∃ n : ℕ, ∀ ω, |f ω| ≤ (n : ℝ)

/-- Every gamble in `K` is bounded. -/
def IsBoundedCollection (K : Set (Ω → ℝ)) : Prop :=
  ∀ f ∈ K, IsBoundedGamble f

lemma isBoundedGamble_const (c : ℝ) : IsBoundedGamble (constGamble (Ω := Ω) c) := by
  obtain ⟨n, hn⟩ := exists_nat_ge |c|
  exact ⟨n, fun _ => hn⟩

lemma isBoundedGamble_indicator (E : Set Ω) : IsBoundedGamble (indicatorGamble E) := by
  refine ⟨1, fun ω => ?_⟩
  simp only [indicatorGamble]
  split_ifs <;> norm_num

/-- **Definition 2.1** (p. 823): De Finetti's criterion of coherence for a price function `P` on `K`. -/
def IsDeFinettiCoherent (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) : Prop :=
  ¬ ∃ (n : ℕ) (_ : 0 < n) (f : Fin n → Ω → ℝ) (_ : ∀ i, f i ∈ K) (c : Fin n → ℝ),
    UniformlySimplyDominates (constGamble 0) (fun ω => ∑ i : Fin n, c i * (f i ω - P (f i)))

/-- **Definition 2.1** (p. 823): Incoherent price function. -/
def IsDeFinettiIncoherent (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) : Prop :=
  ¬ IsDeFinettiCoherent K P

/-- Properties (P1), (P2), (P3) of a finitely additive expectation on `K` (p. 823). -/
structure IsFinitelyAdditiveExpectation (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) : Prop where
  p1 : constGamble 1 ∈ K → P (constGamble 1) = 1
  p2 : ∀ f ∈ K, ∀ g ∈ K, ∀ r s : ℝ,
    (fun ω => r * f ω + s * g ω) ∈ K →
    P (fun ω => r * f ω + s * g ω) = r * P f + s * P g
  p3 : ∀ f ∈ K, ∀ g ∈ K, UniformlySimplyDominates f g → P g < P f

/-- **Fact 2.2** (de Finetti [14, 16, 17], p. 824): Any coherent price function is a
finitely additive expectation. -/
theorem fact_2_2 (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ)
    (hcoh : IsDeFinettiCoherent K P) :
    IsFinitelyAdditiveExpectation K P := by
  constructor
  · -- (P1): P(1) = 1
    intro h1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply hcoh
      refine ⟨1, Nat.zero_lt_one, ![constGamble 1], fun i => by fin_cases i; exact h1, ![-1],
        (1 - P (constGamble 1)) / 2, by linarith, fun ω => ?_⟩
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero, constGamble]
      linarith
    · apply hcoh
      refine ⟨1, Nat.zero_lt_one, ![constGamble 1], fun i => by fin_cases i; exact h1, ![1],
        (P (constGamble 1) - 1) / 2, by linarith, fun ω => ?_⟩
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero, constGamble]
      linarith
  · -- (P2): P(r f + s g) = r P(f) + s P(g)
    intro f hf g hg r s hcomb
    by_contra hne
    set h : Ω → ℝ := fun ω => r * f ω + s * g ω
    set Δ : ℝ := P h - (r * P f + s * P g)
    have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hne
    rcases lt_or_gt_of_ne hΔ with hlt | hgt
    · apply hcoh
      refine ⟨3, by decide, ![h, f, g], fun i => by fin_cases i <;> assumption, ![-1, r, s],
        -Δ / 2, by linarith, fun ω => ?_⟩
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, constGamble, h, Δ]
      linarith
    · apply hcoh
      refine ⟨3, by decide, ![h, f, g], fun i => by fin_cases i <;> assumption, ![1, -r, -s],
        Δ / 2, by linarith, fun ω => ?_⟩
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, constGamble, h, Δ]
      linarith
  · -- (P3): f ⋙ g → P(g) < P(f)
    intro f hf g hg ⟨ε, hε, hdom⟩
    by_contra hle
    push Not at hle
    apply hcoh
    refine ⟨2, by decide, ![f, g], fun i => by fin_cases i <;> assumption, ![-1, 1],
      ε / 2, by linarith, fun ω => ?_⟩
    have hω := hdom ω
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, constGamble]
    linarith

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

lemma lowerPrevisionSet_nonempty (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) {f : Ω → ℝ}
    (hf : IsBoundedGamble f) : (lowerPrevisionSet K P f).Nonempty := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨-(M : ℝ), 0, -(M : ℝ), Fin.elim0, Fin.elim0, fun i => i.elim0, fun ω => ?_, ?_⟩
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have := (abs_le.mp (hM ω)).1
    exact this
  · simp

lemma upperPrevisionSet_nonempty (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) {f : Ω → ℝ}
    (hf : IsBoundedGamble f) : (upperPrevisionSet K P f).Nonempty := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨(M : ℝ), 0, (M : ℝ), Fin.elim0, Fin.elim0, fun i => i.elim0, fun ω => ?_, ?_⟩
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have := (abs_le.mp (hM ω)).2
    exact this
  · simp

lemma lowerPrevision_le_upperPrevision [Nonempty Ω] {K : Set (Ω → ℝ)} {P : (Ω → ℝ) → ℝ}
    (hcoh : IsDeFinettiCoherent K P) (f : Ω → ℝ)
    {r s : ℝ} (hr : r ∈ lowerPrevisionSet K P f) (hs : s ∈ upperPrevisionSet K P f) :
    r ≤ s := by
  obtain ⟨m, c₀, c, g, hgK, hlow, rfl⟩ := hr
  obtain ⟨n, d₀, d, h, hhK, hupp, rfl⟩ := hs
  by_contra hgt
  push Not at hgt
  by_cases hmn : m + n = 0
  · have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm; subst hn
    obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    have h1 := hlow ω₀
    have h2 := hupp ω₀
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1 h2 hgt
    linarith
  · have hpos : 0 < m + n := Nat.pos_of_ne_zero hmn
    apply hcoh
    refine ⟨m + n, hpos, Fin.addCases g h, fun i => ?_, Fin.addCases c (fun j => -d j),
      ((c₀ + ∑ i, c i * P (g i)) - (d₀ + ∑ j, d j * P (h j))) / 2, by linarith, fun ω => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simpa using hgK i
      · simpa using hhK j
    · have h1 := hlow ω
      have h2 := hupp ω
      beta_reduce
      rw [Fin.sum_univ_add]
      have hL : (∑ i : Fin m, Fin.addCases c (fun j => -d j) (Fin.castAdd n i) *
          (Fin.addCases g h (Fin.castAdd n i) ω - P (Fin.addCases g h (Fin.castAdd n i)))) =
          ∑ i : Fin m, c i * (g i ω - P (g i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      have hR : (∑ j : Fin n, Fin.addCases c (fun j => -d j) (Fin.natAdd m j) *
          (Fin.addCases g h (Fin.natAdd m j) ω - P (Fin.addCases g h (Fin.natAdd m j)))) =
          ∑ j : Fin n, (-d j) * (h j ω - P (h j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp
      rw [hL, hR]
      have hsum1 : ∑ i : Fin m, c i * (g i ω - P (g i)) =
          (∑ i : Fin m, c i * g i ω) - ∑ i : Fin m, c i * P (g i) := by
        simp [mul_sub, Finset.sum_sub_distrib]
      have hsum2 : ∑ j : Fin n, (-d j) * (h j ω - P (h j)) =
          (∑ j : Fin n, d j * P (h j)) - ∑ j : Fin n, d j * h j ω := by
        have : ∀ j : Fin n, (-d j) * (h j ω - P (h j)) = d j * P (h j) - d j * h j ω := by
          intro j; ring
        simp [this, Finset.sum_sub_distrib]
      rw [hsum1, hsum2]
      simp only [constGamble]
      linarith

lemma lowerPrevisionSet_bddAbove [Nonempty Ω] {K : Set (Ω → ℝ)} {P : (Ω → ℝ) → ℝ}
    (hcoh : IsDeFinettiCoherent K P) {f : Ω → ℝ} (hf : IsBoundedGamble f) :
    BddAbove (lowerPrevisionSet K P f) := by
  obtain ⟨s, hs⟩ := upperPrevisionSet_nonempty K P hf
  exact ⟨s, fun _ hr => lowerPrevision_le_upperPrevision hcoh f hr hs⟩

lemma upperPrevisionSet_bddBelow [Nonempty Ω] {K : Set (Ω → ℝ)} {P : (Ω → ℝ) → ℝ}
    (hcoh : IsDeFinettiCoherent K P) {f : Ω → ℝ} (hf : IsBoundedGamble f) :
    BddBelow (upperPrevisionSet K P f) := by
  obtain ⟨r, hr⟩ := lowerPrevisionSet_nonempty K P hf
  exact ⟨r, fun _ hs => lowerPrevision_le_upperPrevision hcoh f hr hs⟩

lemma sSup_lower_le_sInf_upper [Nonempty Ω] {K : Set (Ω → ℝ)} {P : (Ω → ℝ) → ℝ}
    (hcoh : IsDeFinettiCoherent K P) {f : Ω → ℝ} (hf : IsBoundedGamble f) :
    sSup (lowerPrevisionSet K P f) ≤ sInf (upperPrevisionSet K P f) :=
  csSup_le (lowerPrevisionSet_nonempty K P hf) fun _ hr =>
    le_csInf (upperPrevisionSet_nonempty K P hf) fun _ hs =>
      lowerPrevision_le_upperPrevision hcoh f hr hs

/-- **Fact 2.3 (i)(b)** (Fundamental Theorem of Prevision, de Finetti [14, 16, 17], pp. 824–825):
An extension `P̂` of a coherent price function `P` to `K ∪ {f}` is coherent iff
`P̂(f) ∈ [sup ℒ(P, f), inf 𝒰(P, f)]`. -/
theorem fact_2_3_i_b [Nonempty Ω] {K : Set (Ω → ℝ)} {P Phat : (Ω → ℝ) → ℝ}
    (hcoh : IsDeFinettiCoherent K P) {f : Ω → ℝ} (hf : IsBoundedGamble f)
    (hext : ∀ g ∈ K, Phat g = P g) :
    IsDeFinettiCoherent (K ∪ {f}) Phat ↔
      Phat f ∈ Set.Icc (sSup (lowerPrevisionSet K P f)) (sInf (upperPrevisionSet K P f)) := by
  constructor
  · intro hcoh'
    refine ⟨csSup_le (lowerPrevisionSet_nonempty K P hf) ?_,
            le_csInf (upperPrevisionSet_nonempty K P hf) ?_⟩
    · rintro r ⟨n, c₀, c, g, hgK, hlow, rfl⟩
      by_contra hlt
      push Not at hlt
      apply hcoh'
      refine ⟨n + 1, Nat.succ_pos n,
        Fin.snoc g f,
        fun i => by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hgK],
        Fin.snoc c (-1),
        ((c₀ + ∑ i, c i * P (g i)) - Phat f) / 2, by linarith, fun ω => ?_⟩
      beta_reduce
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, constGamble]
      have heq : ∑ i : Fin n, c i * (g i ω - Phat (g i)) =
          (∑ i : Fin n, c i * g i ω) - ∑ i : Fin n, c i * P (g i) := by
        have : ∀ i : Fin n, c i * (g i ω - Phat (g i)) = c i * g i ω - c i * P (g i) := by
          intro i; rw [hext (g i) (hgK i)]; ring
        simp [this, Finset.sum_sub_distrib]
      rw [heq]
      have hω := hlow ω
      linarith
    · rintro s ⟨n, d₀, d, h, hhK, hupp, rfl⟩
      by_contra hlt
      push Not at hlt
      apply hcoh'
      refine ⟨n + 1, Nat.succ_pos n,
        Fin.snoc h f,
        fun i => by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hhK],
        Fin.snoc (fun j => -d j) 1,
        (Phat f - (d₀ + ∑ j, d j * P (h j))) / 2, by linarith, fun ω => ?_⟩
      beta_reduce
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, constGamble]
      have heq : ∑ j : Fin n, (-d j) * (h j ω - Phat (h j)) =
          (∑ j : Fin n, d j * P (h j)) - ∑ j : Fin n, d j * h j ω := by
        have : ∀ j : Fin n, (-d j) * (h j ω - Phat (h j)) = d j * P (h j) - d j * h j ω := by
          intro j; rw [hext (h j) (hhK j)]; ring
        simp [this, Finset.sum_sub_distrib]
      rw [heq]
      have hω := hupp ω
      linarith
  · rintro ⟨hlowB, huppB⟩
    rintro ⟨k, hk, g, hgmem, c, ε, hε, hdom⟩
    let I : Finset (Fin k) := Finset.univ.filter (fun i => g i = f)
    let J : Finset (Fin k) := Finset.univ.filter (fun i => g i ≠ f)
    have hsplit : ∀ ω, ∑ i : Fin k, c i * (g i ω - Phat (g i)) =
        (∑ i ∈ I, c i) * (f ω - Phat f) + ∑ j ∈ J, c j * (g j ω - P (g j)) := by
      intro ω
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => g i = f)
        (fun i => c i * (g i ω - Phat (g i)))).symm
      rw [hpart]
      congr 1
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hgi : g i = f := (Finset.mem_filter.mp hi).2
        rw [hgi]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hgj : g j ≠ f := (Finset.mem_filter.mp hj).2
        have hgjK : g j ∈ K := (hgmem j).resolve_right (by simpa [Set.mem_singleton_iff] using hgj)
        rw [hext (g j) hgjK]
    set a : ℝ := ∑ i ∈ I, c i
    have hJmem : ∀ j ∈ J, g j ∈ K := fun j hj =>
      (hgmem j).resolve_right (by simpa [Set.mem_singleton_iff] using (Finset.mem_filter.mp hj).2)
    let e : Fin J.card ≃ { j : Fin k // j ∈ J } := J.equivFin.symm
    have hJsum : ∀ (F : Fin k → ℝ), ∑ j ∈ J, F j = ∑ i : Fin J.card, F (e i).1 := by
      intro F
      rw [← Finset.sum_coe_sort J F]
      exact (Equiv.sum_comp e (fun x : { j : Fin k // j ∈ J } => F x.1)).symm
    rcases lt_trichotomy a 0 with ha_neg | ha_zero | ha_pos
    · -- a < 0: derive contradiction with sSup ℒ(P, f) ≤ Phat f
      set c₀ : ℝ := Phat f + ε / (-a) + ∑ i : Fin J.card, (c (e i).1 / a) * P (g (e i).1)
      have hr : Phat f + ε / (-a) ∈ lowerPrevisionSet K P f := by
        refine ⟨J.card, c₀, fun i => -(c (e i).1 / a), fun i => g (e i).1,
          fun i => hJmem (e i).1 (e i).2, fun ω => ?_, ?_⟩
        · have hω := hdom ω
          beta_reduce at hω
          rw [hsplit ω, hJsum (fun j => c j * (g j ω - P (g j)))] at hω
          simp only [constGamble] at hω
          have hna : 0 < -a := neg_pos.mpr ha_neg
          have hdiv : (a * (f ω - Phat f) +
              ∑ i : Fin J.card, c (e i).1 * (g (e i).1 ω - P (g (e i).1)) + ε) / (-a) < 0 :=
            div_neg_of_neg_of_pos hω hna
          have hrew : (a * (f ω - Phat f) +
              ∑ i : Fin J.card, c (e i).1 * (g (e i).1 ω - P (g (e i).1)) + ε) / (-a) =
              (Phat f - f ω) + ε / (-a) -
                ∑ i : Fin J.card, (c (e i).1 / a) * (g (e i).1 ω - P (g (e i).1)) := by
            have ha0 : a ≠ 0 := ne_of_lt ha_neg
            rw [add_div, add_div, Finset.sum_div]
            have h1 : a * (f ω - Phat f) / (-a) = Phat f - f ω := by field_simp; ring
            have h2 : ∑ i : Fin J.card, c (e i).1 * (g (e i).1 ω - P (g (e i).1)) / (-a) =
                - ∑ i : Fin J.card, (c (e i).1 / a) * (g (e i).1 ω - P (g (e i).1)) := by
              rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
              refine Finset.sum_eq_zero fun i _ => ?_
              field_simp; ring
            rw [h1, h2]; ring
          rw [hrew] at hdiv
          have hsub : ∑ i : Fin J.card, (c (e i).1 / a) * (g (e i).1 ω - P (g (e i).1)) =
              (∑ i : Fin J.card, (c (e i).1 / a) * g (e i).1 ω) -
              ∑ i : Fin J.card, (c (e i).1 / a) * P (g (e i).1) := by
            simp [mul_sub, Finset.sum_sub_distrib]
          rw [hsub] at hdiv
          beta_reduce
          simp only [neg_mul, Finset.sum_neg_distrib]
          dsimp only [c₀]
          linarith
        · dsimp only [c₀]; simp only [neg_mul, Finset.sum_neg_distrib]; ring
      have hle := le_csSup (lowerPrevisionSet_bddAbove hcoh hf) hr
      have hpos : 0 < ε / (-a) := div_pos hε (neg_pos.mpr ha_neg)
      linarith
    · -- a = 0: derive contradiction with coherence of P on K
      by_cases hJne : J.Nonempty
      · have hJpos : 0 < J.card := Finset.card_pos.mpr hJne
        apply hcoh
        refine ⟨J.card, hJpos, fun i => g (e i).1, fun i => hJmem (e i).1 (e i).2,
          fun i => c (e i).1, ε, hε, fun ω => ?_⟩
        have hω := hdom ω
        beta_reduce at hω ⊢
        rw [hsplit ω, ha_zero, zero_mul, zero_add,
          hJsum (fun j => c j * (g j ω - P (g j)))] at hω
        exact hω
      · rw [Finset.not_nonempty_iff_eq_empty] at hJne
        obtain ⟨ω₀⟩ := ‹Nonempty Ω›
        have hω := hdom ω₀
        beta_reduce at hω
        rw [hsplit ω₀, ha_zero, zero_mul, zero_add, hJne, Finset.sum_empty] at hω
        simp only [constGamble] at hω
        linarith
    · -- a > 0: derive contradiction with Phat f ≤ sInf 𝒰(P, f)
      set d₀ : ℝ := Phat f - ε / a + ∑ i : Fin J.card, (c (e i).1 / a) * P (g (e i).1)
      have hs : Phat f - ε / a ∈ upperPrevisionSet K P f := by
        refine ⟨J.card, d₀, fun i => -(c (e i).1 / a), fun i => g (e i).1,
          fun i => hJmem (e i).1 (e i).2, fun ω => ?_, ?_⟩
        · have hω := hdom ω
          beta_reduce at hω
          rw [hsplit ω, hJsum (fun j => c j * (g j ω - P (g j)))] at hω
          simp only [constGamble] at hω
          have hdiv : (a * (f ω - Phat f) +
              ∑ i : Fin J.card, c (e i).1 * (g (e i).1 ω - P (g (e i).1)) + ε) / a < 0 :=
            div_neg_of_neg_of_pos hω ha_pos
          have hrew : (a * (f ω - Phat f) +
              ∑ i : Fin J.card, c (e i).1 * (g (e i).1 ω - P (g (e i).1)) + ε) / a =
              (f ω - Phat f) + ε / a +
                ∑ i : Fin J.card, (c (e i).1 / a) * (g (e i).1 ω - P (g (e i).1)) := by
            have ha0 : a ≠ 0 := ne_of_gt ha_pos
            rw [add_div, add_div, Finset.sum_div]
            have h1 : a * (f ω - Phat f) / a = f ω - Phat f := by field_simp
            have h2 : ∑ i : Fin J.card, c (e i).1 * (g (e i).1 ω - P (g (e i).1)) / a =
                ∑ i : Fin J.card, (c (e i).1 / a) * (g (e i).1 ω - P (g (e i).1)) := by
              refine Finset.sum_congr rfl fun i _ => ?_; ring
            rw [h1, h2]; ring
          rw [hrew] at hdiv
          have hsub : ∑ i : Fin J.card, (c (e i).1 / a) * (g (e i).1 ω - P (g (e i).1)) =
              (∑ i : Fin J.card, (c (e i).1 / a) * g (e i).1 ω) -
              ∑ i : Fin J.card, (c (e i).1 / a) * P (g (e i).1) := by
            simp [mul_sub, Finset.sum_sub_distrib]
          have hneg : ∑ i : Fin J.card, -(c (e i).1 / a) * g (e i).1 ω =
              - ∑ i : Fin J.card, (c (e i).1 / a) * g (e i).1 ω := by
            simp [Finset.sum_neg_distrib]
          rw [hsub] at hdiv
          beta_reduce
          rw [hneg]
          dsimp only [d₀]
          linarith
        · dsimp only [d₀]
          have hneg : ∑ i : Fin J.card, -(c (e i).1 / a) * P (g (e i).1) =
              - ∑ i : Fin J.card, (c (e i).1 / a) * P (g (e i).1) := by
            simp [Finset.sum_neg_distrib]
          rw [hneg]; ring
      have hge := csInf_le (upperPrevisionSet_bddBelow hcoh hf) hs
      have hpos : 0 < ε / a := div_pos hε ha_pos
      linarith

/-- **Fact 2.3 (i)(a)** (Fundamental Theorem of Prevision, de Finetti [14, 16, 17], p. 824):
Any coherent price function `P` on `K` can be extended to a coherent price function on `K ∪ {f}`
for any bounded gamble `f`. -/
theorem fact_2_3_i_a [Nonempty Ω] {K : Set (Ω → ℝ)} {P : (Ω → ℝ) → ℝ}
    (hcoh : IsDeFinettiCoherent K P) {f : Ω → ℝ} (hf : IsBoundedGamble f) :
    ∃ Phat : (Ω → ℝ) → ℝ, (∀ g ∈ K, Phat g = P g) ∧ IsDeFinettiCoherent (K ∪ {f}) Phat := by
  by_cases hfK : f ∈ K
  · refine ⟨P, fun _ _ => rfl, ?_⟩
    rwa [Set.union_singleton, Set.insert_eq_of_mem hfK]
  · set p := sSup (lowerPrevisionSet K P f)
    let Phat : (Ω → ℝ) → ℝ := fun g => if g = f then p else P g
    have hext : ∀ g ∈ K, Phat g = P g := fun g hg => by
      simp only [Phat]; exact ite_eq_right (by rintro rfl; exact hfK hg)
    refine ⟨Phat, hext, (fact_2_3_i_b hcoh hf hext).mpr ?_⟩
    refine ⟨?_, ?_⟩
    · simp only [Phat, ite_eq_left rfl]; exact le_rfl
    · simp only [Phat, ite_eq_left rfl]; exact sSup_lower_le_sInf_upper hcoh hf

/-- **Fact 2.3 (ii)** (Corollary of Fundamental Theorem of Prevision, de Finetti [14, 16, 17], p. 825):
Any coherent price function `P` on `K` can be extended to a coherent price function on any
collection `Y ⊇ K` of bounded gambles. -/
theorem fact_2_3_ii [Nonempty Ω] {K Y : Set (Ω → ℝ)} {P : (Ω → ℝ) → ℝ}
    (hKY : K ⊆ Y) (hY : IsBoundedCollection Y) (hcoh : IsDeFinettiCoherent K P) :
    ∃ Phat : (Ω → ℝ) → ℝ, (∀ g ∈ K, Phat g = P g) ∧ IsDeFinettiCoherent Y Phat := by
  let ExtType := { p : Set (Ω → ℝ) × ((Ω → ℝ) → ℝ) //
    K ⊆ p.1 ∧ p.1 ⊆ Y ∧ (∀ g ∈ K, p.2 g = P g) ∧ IsDeFinettiCoherent p.1 p.2 }
  let r : ExtType → ExtType → Prop := fun p q =>
    p.1.1 ⊆ q.1.1 ∧ ∀ g ∈ p.1.1, q.1.2 g = p.1.2 g
  have hr_refl : ∀ p : ExtType, r p p := fun _ => ⟨subset_rfl, fun _ _ => rfl⟩
  have hr_trans : ∀ p q s : ExtType, r p q → r q s → r p s :=
    fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, fun g hg => (h2.2 g (h1.1 hg)).trans (h1.2 g hg)⟩
  obtain ⟨m, hm_max⟩ := exists_maximal_of_chains_bounded (r := r) (by
    intro c hc
    by_cases hce : c = ∅
    · subst hce
      exact ⟨⟨(K, P), subset_rfl, hKY, fun _ _ => rfl, hcoh⟩, fun _ hx => hx.elim⟩
    · have hcne : c.Nonempty := Set.nonempty_iff_ne_empty.mpr hce
      obtain ⟨p₀, hp₀⟩ := hcne
      let S_U : Set (Ω → ℝ) := ⋃ p ∈ c, p.1.1
      let Q_U : (Ω → ℝ) → ℝ := fun g =>
        if h : ∃ p ∈ c, g ∈ p.1.1 then h.choose.1.2 g else 0
      have hQ_agree : ∀ p ∈ c, ∀ g ∈ p.1.1, Q_U g = p.1.2 g := by
        intro p hp g hg
        have hex : ∃ q ∈ c, g ∈ q.1.1 := ⟨p, hp, hg⟩
        simp only [Q_U, dite_eq_left hex]
        set q := hex.choose
        have hq : q ∈ c := hex.choose_spec.1
        have hqg : g ∈ q.1.1 := hex.choose_spec.2
        by_cases hpq : q = p
        · rw [hpq]
        · rcases hc hq hp hpq with hqp | hpq'
          · exact (hqp.2 g hqg).symm
          · exact hpq'.2 g hg
      have hKSU : K ⊆ S_U := fun g hg => Set.mem_biUnion hp₀ (p₀.2.1 hg)
      have hSUY : S_U ⊆ Y := Set.iUnion₂_subset fun p _ => p.2.2.1
      have hQ_K : ∀ g ∈ K, Q_U g = P g := fun g hg =>
        (hQ_agree p₀ hp₀ g (p₀.2.1 hg)).trans (p₀.2.2.2.1 g hg)
      have hSU_coh : IsDeFinettiCoherent S_U Q_U := by
        rintro ⟨n, hn, f, hfSU, coeff, ε, hε, hdom⟩
        have hpick : ∀ i : Fin n, ∃ p ∈ c, f i ∈ p.1.1 := fun i => by
          obtain ⟨p, hp, hfp⟩ := Set.mem_iUnion₂.mp (hfSU i); exact ⟨p, hp, hfp⟩
        let ps : Fin n → ExtType := fun i => (hpick i).choose
        have hps_c : ∀ i, ps i ∈ c := fun i => (hpick i).choose_spec.1
        have hps_f : ∀ i, f i ∈ (ps i).1.1 := fun i => (hpick i).choose_spec.2
        obtain ⟨k, hk⟩ := exists_max_in_chain hc (fun x _ => hr_refl x) hr_trans hn ps hps_c
        apply (ps k).2.2.2.2
        refine ⟨n, hn, f, fun i => (hk i).1 (hps_f i), coeff, ε, hε, fun ω => ?_⟩
        have hω := hdom ω
        have heq : ∑ i : Fin n, coeff i * (f i ω - (ps k).1.2 (f i)) =
            ∑ i : Fin n, coeff i * (f i ω - Q_U (f i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hQ_agree (ps k) (hps_c k) (f i) ((hk i).1 (hps_f i))]
        beta_reduce
        rw [heq]; exact hω
      refine ⟨⟨(S_U, Q_U), hKSU, hSUY, hQ_K, hSU_coh⟩, fun p hp => ?_⟩
      exact ⟨fun g hg => Set.mem_biUnion hp hg, fun g hg => hQ_agree p hp g hg⟩)
      (fun h1 h2 => hr_trans _ _ _ h1 h2)
  have hm_eq : m.1.1 = Y := by
    apply Set.Subset.antisymm m.2.2.1
    intro f hfY
    obtain ⟨P', hP'ext, hP'coh⟩ := fact_2_3_i_a m.2.2.2.2 (hY f hfY)
    let a : ExtType := ⟨(m.1.1 ∪ {f}, P'),
      m.2.1.trans Set.subset_union_left,
      Set.union_subset m.2.2.1 (Set.singleton_subset_iff.mpr hfY),
      fun g hg => (hP'ext g (m.2.1 hg)).trans (m.2.2.2.1 g hg),
      hP'coh⟩
    have hma : r m a := ⟨Set.subset_union_left, hP'ext⟩
    have ham : r a m := hm_max a hma
    exact ham.1 (Or.inr rfl)
  refine ⟨m.1.2, m.2.2.2.1, ?_⟩
  have hmc := m.2.2.2.2
  rw [hm_eq] at hmc
  exact hmc

/-- Numerical principle of weak dominance (P4, p. 825). -/
def SatisfiesWeakDominance (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) : Prop :=
  ∀ f ∈ K, ∀ g ∈ K, WeaklyDominates f g → P g < P f

/-- **Definition 2.4** (Shimony [41], p. 826): Strict coherence of a price function `P` on `K`. -/
def IsStrictlyCoherent (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) : Prop :=
  ¬ ∃ (n : ℕ) (_ : 0 < n) (f : Fin n → Ω → ℝ) (_ : ∀ i, f i ∈ K) (c : Fin n → ℝ),
    WeaklyDominates (constGamble 0) (fun ω => ∑ i : Fin n, c i * (f i ω - P (f i)))

/-- **Definition 2.4** (p. 826): Strictly incoherent price function. -/
def IsStrictlyIncoherent (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) : Prop :=
  ¬ IsStrictlyCoherent K P

/-- Regularity: every possible (nonempty) event in `K` receives positive price (p. 826). -/
def IsRegular (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) : Prop :=
  ∀ E : Set Ω, E.Nonempty → indicatorGamble E ∈ K → 0 < P (indicatorGamble E)

/-- Strict coherence entails weak dominance (P4) (pp. 825–826). -/
lemma strictlyCoherent_implies_weakDominance {K : Set (Ω → ℝ)} {P : (Ω → ℝ) → ℝ}
    (h : IsStrictlyCoherent K P) : SatisfiesWeakDominance K P := by
  intro f hf g hg hfg
  by_contra hle
  push Not at hle
  apply h
  refine ⟨2, by decide, ![f, g], fun i => by fin_cases i <;> assumption, ![-1, 1], ?_, ?_⟩
  · intro ω
    have hω := hfg.1 ω
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, constGamble]
    linarith
  · obtain ⟨ω₀, hω₀⟩ := hfg.2
    refine ⟨ω₀, ?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, constGamble]
    linarith

/-- Strict coherence entails regularity (p. 826). -/
lemma strictlyCoherent_implies_regular {K : Set (Ω → ℝ)} {P : (Ω → ℝ) → ℝ}
    (h : IsStrictlyCoherent K P) : IsRegular K P := by
  intro E hE hEK
  by_contra hle
  push Not at hle
  apply h
  refine ⟨1, Nat.zero_lt_one, ![indicatorGamble E], fun i => by fin_cases i; exact hEK, ![-1],
    ?_, ?_⟩
  · intro ω
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, constGamble, indicatorGamble]
    split_ifs <;> linarith
  · obtain ⟨ω₀, hω₀⟩ := hE
    refine ⟨ω₀, ?_⟩
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, constGamble, indicatorGamble, ite_eq_left hω₀]
    linarith

/-- Numerical principle of simple dominance (P5, p. 827). -/
def SatisfiesSimpleDominance (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) : Prop :=
  ∀ f ∈ K, ∀ g ∈ K, SimplyDominates f g → P g < P f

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
  intro B f
  let K₀ : Set (ℕ → ℝ) := { g | ∃ n : ℕ, g = indicatorGamble {n} }
  have hK₀B : K₀ ⊆ B := by
    rintro g ⟨n, rfl⟩
    exact isBoundedGamble_indicator {n}
  have hcoh₀ : IsDeFinettiCoherent K₀ (fun _ => 0) := by
    rintro ⟨k, hk, g, hgK₀, c, ε, hε, hdom⟩
    have hidx : ∀ i : Fin k, ∃ n : ℕ, g i = indicatorGamble {n} := fun i => hgK₀ i
    let ns : Fin k → ℕ := fun i => (hidx i).choose
    let N : ℕ := 1 + ∑ i : Fin k, ns i
    have hω := hdom N
    have hzero : ∀ i : Fin k, g i N = 0 := by
      intro i
      rw [(hidx i).choose_spec]
      simp only [indicatorGamble, Set.mem_singleton_iff]
      have hle : ns i ≤ ∑ j : Fin k, ns j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (ns j)) (Finset.mem_univ i)
      have hne : N ≠ ns i := by omega
      exact ite_eq_right hne
    simp only [hzero, sub_zero, mul_zero, Finset.sum_const_zero, zero_add, constGamble] at hω
    linarith
  obtain ⟨P, hPK₀, hcoh⟩ := fact_2_3_ii hK₀B (fun _ hg => hg) hcoh₀
  have hP_sing : ∀ n : ℕ, P (indicatorGamble {n}) = 0 :=
    fun n => hPK₀ _ ⟨n, rfl⟩
  have hf_bdd : IsBoundedGamble f := by
    refine ⟨1, fun n => ?_⟩
    simp only [f, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
    try simp only [Nat.cast_one]
    rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    linarith
  have hf_dom : SimplyDominates (constGamble 0) f := by
    intro n
    simp only [f, constGamble]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hfae := fact_2_2 B P hcoh
  -- Helper: coherence implies monotonicity for pointwise dominance
  have hmono : ∀ g₁ ∈ B, ∀ g₂ ∈ B, Dominates g₁ g₂ → P g₂ ≤ P g₁ := by
    intro g₁ hg₁ g₂ hg₂ hdom
    by_contra hlt
    push Not at hlt
    apply hcoh
    refine ⟨2, by decide, ![g₁, g₂], fun i => by fin_cases i <;> assumption, ![-1, 1],
      (P g₂ - P g₁) / 2, by linarith, fun n => ?_⟩
    have hn := hdom n
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, constGamble]
    linarith
  -- P(0) = 0
  have h0B : constGamble (Ω := ℕ) 0 ∈ B := isBoundedGamble_const 0
  have hP0 : P (constGamble 0) = 0 := by
    have := hfae.p2 (constGamble 0) h0B (constGamble 0) h0B 0 0
      (by show IsBoundedGamble _; exact ⟨0, fun _ => by simp [constGamble]⟩)
    simp only [zero_mul, add_zero] at this
    exact this
  -- P(f) ≤ 0
  have hPf_le : P f ≤ 0 := by
    rw [← hP0]
    exact hmono (constGamble 0) h0B f hf_bdd (fun n => (hf_dom n).le)
  -- For every m : ℕ, -1 / (m + 1) ≤ P(f) (footnote 7)
  have hPf_ge : ∀ m : ℕ, -(1 / ((m : ℝ) + 1)) ≤ P f := by
    intro m
    let tail : ℕ → ℝ := fun n => if m ≤ n then f n else 0
    let head : ℕ → ℝ := fun n => if n < m then f n else 0
    have htail_bdd : tail ∈ B := by
      refine ⟨1, fun n => ?_⟩
      show |(if m ≤ n then f n else 0)| ≤ ((1 : ℕ) : ℝ)
      split_ifs
      · exact hf_bdd.choose_spec n |> fun _ => by
          simp only [f, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
          try simp only [Nat.cast_one]
          rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
      · norm_num
    have hhead_bdd : head ∈ B := by
      refine ⟨1, fun n => ?_⟩
      show |(if n < m then f n else 0)| ≤ ((1 : ℕ) : ℝ)
      split_ifs
      · simp only [f, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
        try simp only [Nat.cast_one]
        rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
      · norm_num
    -- Prove P(head) = 0 by induction on m
    have hP_head : ∀ k : ℕ, P (fun n => if n < k then f n else 0) = 0 := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.not_lt_zero, ite_false]; exact hP0
      | succ k ih =>
        have hk_bdd : (fun n => if n < k then f n else 0) ∈ B := by
          refine ⟨1, fun n => ?_⟩
          beta_reduce
          split_ifs
          · simp only [f, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
            try simp only [Nat.cast_one]
            rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
          · norm_num
        have hstep : (fun n => if n < k + 1 then f n else 0) =
            (fun n => 1 * (if n < k then f n else 0) + f k * indicatorGamble {k} n) := by
          funext n
          simp only [indicatorGamble, Set.mem_singleton_iff]
          by_cases h1 : n < k
          · have h2 : n < k + 1 := Nat.lt_succ_of_lt h1
            have h3 : n ≠ k := ne_of_lt h1
            simp [h1, h2, h3]
          · by_cases h2 : n = k
            · subst h2; simp
            · have h3 : ¬ n < k + 1 := by omega
              simp [h1, h2, h3]
        have hsucc_bdd : (fun n => if n < k + 1 then f n else 0) ∈ B := by
          refine ⟨1, fun n => ?_⟩
          beta_reduce
          split_ifs
          · simp only [f, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
            try simp only [Nat.cast_one]
            rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
          · norm_num
        rw [hstep, hfae.p2 _ hk_bdd _ (isBoundedGamble_indicator {k}) 1 (f k) (hstep ▸ hsucc_bdd),
          ih, hP_sing k]
        ring
    have hdecomp : f = fun n => 1 * head n + 1 * tail n := by
      funext n
      simp only [head, tail]
      by_cases hnm : n < m
      · have : ¬ m ≤ n := not_le.mpr hnm
        simp [hnm, this]
      · have : m ≤ n := not_lt.mp hnm
        simp [hnm, this]
    have hPf_eq : P f = P tail := by
      rw [hdecomp, hfae.p2 head hhead_bdd tail htail_bdd 1 1 (hdecomp ▸ hf_bdd), hP_head m]
      ring
    have hc_bdd : constGamble (Ω := ℕ) (-(1 / ((m : ℝ) + 1))) ∈ B := isBoundedGamble_const _
    have hPc : P (constGamble (-(1 / ((m : ℝ) + 1)))) = -(1 / ((m : ℝ) + 1)) := by
      have h1B : constGamble (Ω := ℕ) 1 ∈ B := isBoundedGamble_const 1
      have hrew : constGamble (Ω := ℕ) (-(1 / ((m : ℝ) + 1))) =
          fun n => (-(1 / ((m : ℝ) + 1))) * constGamble 1 n + 0 * constGamble 1 n := by
        funext _; simp [constGamble]
      rw [hrew, hfae.p2 _ h1B _ h1B _ 0 (hrew ▸ hc_bdd), hfae.p1 h1B]
      ring
    rw [hPf_eq, ← hPc]
    apply hmono tail htail_bdd _ hc_bdd
    intro n
    simp only [tail, constGamble, f]
    split_ifs with hmn
    · apply neg_le_neg
      apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    · have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  have hPf_zero : P f = 0 := by
    apply le_antisymm hPf_le
    by_contra hlt
    push Not at hlt
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (-P f))
    have h1 := hPf_ge m
    have hpos : 0 < -P f := neg_pos.mpr hlt
    have hm1 : 1 / (-P f) < (m : ℝ) + 1 := by linarith
    have h2 : 1 / ((m : ℝ) + 1) < -P f := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      have := (div_lt_iff₀ hpos).mp hm1
      linarith
    linarith
  refine ⟨P, hcoh, hP_sing, hf_bdd, hf_dom, hPf_zero, ?_, ?_⟩
  · intro hsimp
    have := hsimp (constGamble 0) h0B f hf_bdd hf_dom
    linarith
  · intro hsc
    have hwd := strictlyCoherent_implies_weakDominance hsc
    have := hwd (constGamble 0) h0B f hf_bdd ⟨fun n => (hf_dom n).le, ⟨0, hf_dom 0⟩⟩
    linarith

end DeFinetti

end ComparativeExpectations
