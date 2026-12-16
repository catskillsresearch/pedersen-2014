module

public import ComparativeExpectations.DeFinetti

@[expose] public section

open scoped BigOperators Classical

universe u

namespace ComparativeExpectations

/-! ## Section 3: Coherent Comparative Previsions -/

section ComparativePrevisions

variable {Ω : Type u}

/-- Condition (DFZ) (Proposition 3.1, p. 830). -/
def SatisfiesDFZ (K : Set (Ω → ℝ)) (P : (Ω → ℝ) → ℝ) : Prop :=
  ¬ ∃ (m n : ℕ) (_ : 0 < m) (_ : 0 < n)
    (f : Fin m → Ω → ℝ) (_ : ∀ i, f i ∈ K)
    (g : Fin n → Ω → ℝ) (_ : ∀ j, g j ∈ K),
    UniformlySimplyDominates
      (fun ω => (∑ i : Fin m, P (f i)) + ∑ j : Fin n, g j ω)
      (fun ω => (∑ i : Fin m, f i ω) + ∑ j : Fin n, P (g j))

/-- **Proposition 3.1** (p. 830): For a collection `K` of bounded gambles, a price function `P`
on `K` is coherent iff it satisfies `(DFZ)`. -/
theorem proposition_3_1 (K : Set (Ω → ℝ)) (hK : IsBoundedCollection K) (P : (Ω → ℝ) → ℝ) :
    IsDeFinettiCoherent K P ↔ SatisfiesDFZ K P := by
  constructor
  · intro hcoh
    rintro ⟨m, n, hm, hn, f, hfK, g, hgK, ε, hε, hdom⟩
    apply hcoh
    refine ⟨m + n, by omega, Fin.addCases f g, fun i => Fin.addCases (fun a => by simpa using hfK a)
      (fun b => by simpa using hgK b) i,
      Fin.addCases (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ)), ε, hε, fun ω => ?_⟩
    beta_reduce
    rw [Fin.sum_univ_add]
    have hL : (∑ i : Fin m, Fin.addCases (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ)) (Fin.castAdd n i) *
        (Fin.addCases f g (Fin.castAdd n i) ω - P (Fin.addCases f g (Fin.castAdd n i)))) =
        (∑ i : Fin m, f i ω) - ∑ i : Fin m, P (f i) := by
      simp [Finset.sum_sub_distrib]
    have hR : (∑ j : Fin n, Fin.addCases (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ)) (Fin.natAdd m j) *
        (Fin.addCases f g (Fin.natAdd m j) ω - P (Fin.addCases f g (Fin.natAdd m j)))) =
        (∑ j : Fin n, P (g j)) - ∑ j : Fin n, g j ω := by
      have : ∀ j : Fin n, (-1 : ℝ) * (g j ω - P (g j)) = P (g j) - g j ω := fun _ => by ring
      simp [this, Finset.sum_sub_distrib]
    rw [hL, hR]
    have hω := hdom ω
    simp only [constGamble]
    linarith
  · intro hdfz
    rintro ⟨k, hk, h, hhK, c, ε, hε, hdom⟩
    -- Bound each |h_i(ω) - P(h_i)| uniformly by M > 0
    have hM_i : ∀ i : Fin k, ∃ N : ℕ, ∀ ω, |h i ω| ≤ (N : ℝ) := fun i => hK (h i) (hhK i)
    let M : ℝ := 1 + ∑ i : Fin k, (((hM_i i).choose : ℝ) + |P (h i)|)
    have hM_pos : 0 < M := by
      have hnn : 0 ≤ ∑ i : Fin k, (((hM_i i).choose : ℝ) + |P (h i)|) :=
        Finset.sum_nonneg fun i _ => by positivity
      linarith
    have hbound : ∀ i : Fin k, ∀ ω, |h i ω - P (h i)| ≤ M := by
      intro i ω
      have h1 : |h i ω - P (h i)| ≤ |h i ω| + |P (h i)| := abs_sub _ _
      have h2 : |h i ω| ≤ ((hM_i i).choose : ℝ) := (hM_i i).choose_spec ω
      have h3 : ((hM_i i).choose : ℝ) + |P (h i)| ≤
          ∑ j : Fin k, (((hM_i j).choose : ℝ) + |P (h j)|) :=
        Finset.single_le_sum (f := fun j => (((hM_i j).choose : ℝ) + |P (h j)|))
          (fun j _ => by positivity) (Finset.mem_univ i)
      linarith
    -- Approximate each real coefficient c_i by a rational q_i
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    let δ : ℝ := ε / (2 * (k : ℝ) * M)
    have hδ_pos : 0 < δ := by positivity
    have hq_ex : ∀ i : Fin k, ∃ q : ℚ, c i - δ < (q : ℝ) ∧ (q : ℝ) < c i + δ :=
      fun i => exists_rat_btwn (by linarith : c i - δ < c i + δ)
    let q : Fin k → ℚ := fun i => (hq_ex i).choose
    have hq_close : ∀ i : Fin k, |(q i : ℝ) - c i| < δ := by
      intro i
      rw [abs_lt]
      have ⟨h1, h2⟩ := (hq_ex i).choose_spec
      constructor <;> linarith
    have hrat_dom : ∀ ω, ∑ i : Fin k, (q i : ℝ) * (h i ω - P (h i)) + ε / 2 < 0 := by
      intro ω
      have hdiff : ∑ i : Fin k, (q i : ℝ) * (h i ω - P (h i)) -
          ∑ i : Fin k, c i * (h i ω - P (h i)) ≤ ε / 2 := by
        calc ∑ i : Fin k, (q i : ℝ) * (h i ω - P (h i)) - ∑ i : Fin k, c i * (h i ω - P (h i))
            = ∑ i : Fin k, ((q i : ℝ) - c i) * (h i ω - P (h i)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ∑ i : Fin k, |((q i : ℝ) - c i) * (h i ω - P (h i))| :=
              Finset.sum_le_sum fun i _ => le_abs_self _
          _ = ∑ i : Fin k, |(q i : ℝ) - c i| * |h i ω - P (h i)| := by
              refine Finset.sum_congr rfl fun i _ => abs_mul _ _
          _ ≤ ∑ i : Fin k, δ * M :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul (hq_close i).le (hbound i ω) (abs_nonneg _) hδ_pos.le
          _ = (k : ℝ) * (δ * M) := by simp
          _ = ε / 2 := by
              dsimp only [δ]
              field_simp
      have hω := hdom ω
      simp only [constGamble] at hω
      linarith
    -- Clear denominators to integer coefficients z_i
    let D : ℕ := ∏ i : Fin k, (q i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => (q i).pos
    have hD_rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    let z : Fin k → ℤ := fun i =>
      (q i).num * ((∏ j ∈ Finset.univ.erase i, (q j).den : ℕ) : ℤ)
    have hz_eq : ∀ i : Fin k, (z i : ℝ) = (D : ℝ) * (q i : ℝ) := by
      intro i
      have hD_split : D = (q i).den * ∏ j ∈ Finset.univ.erase i, (q j).den :=
        (Finset.mul_prod_erase Finset.univ (fun j => (q j).den) (Finset.mem_univ i)).symm
      have hq_cast : (q i : ℝ) = ((q i).num : ℝ) / ((q i).den : ℝ) := Rat.cast_def (q i)
      have hden_ne : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
      dsimp only [z]
      push_cast
      rw [hD_split, hq_cast]
      push_cast
      field_simp
    have hint_dom : ∀ ω, ∑ i : Fin k, (z i : ℝ) * (h i ω - P (h i)) + (D : ℝ) * (ε / 2) < 0 := by
      intro ω
      have hmul : (D : ℝ) * (∑ i : Fin k, (q i : ℝ) * (h i ω - P (h i)) + ε / 2) < 0 :=
        mul_neg_of_pos_of_neg hD_rpos (hrat_dom ω)
      rw [mul_add, Finset.mul_sum] at hmul
      have heq : ∑ i : Fin k, (D : ℝ) * ((q i : ℝ) * (h i ω - P (h i))) =
          ∑ i : Fin k, (z i : ℝ) * (h i ω - P (h i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← hz_eq i]
      rwa [heq] at hmul
    -- Split into positive and negative copies of gambles in K
    let i₀ : Fin k := ⟨0, hk⟩
    let Lpos : List (Ω → ℝ) :=
      h i₀ :: (List.finRange k).flatMap fun i =>
        if 0 < z i then List.replicate (z i).toNat (h i) else []
    let Lneg : List (Ω → ℝ) :=
      h i₀ :: (List.finRange k).flatMap fun i =>
        if z i < 0 then List.replicate (-z i).toNat (h i) else []
    have hLpos_mem : ∀ x ∈ Lpos, x ∈ K := by
      intro x hx
      simp only [Lpos, List.mem_cons, List.mem_flatMap] at hx
      rcases hx with rfl | ⟨i, _, hi⟩
      · exact hhK i₀
      · split_ifs at hi with hz
        · rw [List.mem_replicate.mp hi |>.2]; exact hhK i
        · cases hi
    have hLneg_mem : ∀ x ∈ Lneg, x ∈ K := by
      intro x hx
      simp only [Lneg, List.mem_cons, List.mem_flatMap] at hx
      rcases hx with rfl | ⟨i, _, hi⟩
      · exact hhK i₀
      · split_ifs at hi with hz
        · rw [List.mem_replicate.mp hi |>.2]; exact hhK i
        · cases hi
    have hlist_diff : ∀ ω,
        (Lpos.map fun x => x ω - P x).sum - (Lneg.map fun x => x ω - P x).sum =
        ∑ i : Fin k, (z i : ℝ) * (h i ω - P (h i)) := by
      intro ω
      let F : (Ω → ℝ) → ℝ := fun x => x ω - P x
      have hpos_sum : (Lpos.map F).sum =
          F (h i₀) + ∑ i : Fin k, if 0 < z i then (z i : ℝ) * F (h i) else 0 := by
        simp only [Lpos, List.map_cons, List.sum_cons, List.map_flatMap, list_sum_flatMap]
        congr 1
        beta_reduce
        rw [← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hz
        · rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
          congr 1
          have : ((z i).toNat : ℤ) = z i := Int.toNat_of_nonneg (le_of_lt hz)
          exact_mod_cast this
        · simp
      have hneg_sum : (Lneg.map F).sum =
          F (h i₀) + ∑ i : Fin k, if z i < 0 then -(z i : ℝ) * F (h i) else 0 := by
        simp only [Lneg, List.map_cons, List.sum_cons, List.map_flatMap, list_sum_flatMap]
        congr 1
        have hcomp : ∀ l : List (Fin k),
            (l.map fun i => ((if z i < 0 then List.replicate (-z i).toNat (h i) else []).map F).sum).sum =
            (l.map fun i => if z i < 0 then -(z i : ℝ) * F (h i) else 0).sum := by
          intro l
          congr 1
          refine List.map_congr_left fun i _ => ?_
          split_ifs with hz
          · rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
            have : ((-z i).toNat : ℤ) = -z i := Int.toNat_of_nonneg (by omega)
            have hcast : ((-z i).toNat : ℝ) = -(z i : ℝ) := by exact_mod_cast this
            rw [hcast]
          · simp
        beta_reduce
        rw [hcomp]
        simp [Finset.sum_eq_multiset_sum, Fin.univ_def]
      rw [hpos_sum, hneg_sum]
      have : (F (h i₀) + ∑ i : Fin k, if 0 < z i then (z i : ℝ) * F (h i) else 0) -
          (F (h i₀) + ∑ i : Fin k, if z i < 0 then -(z i : ℝ) * F (h i) else 0) =
          ∑ i : Fin k, ((if 0 < z i then (z i : ℝ) * F (h i) else 0) -
            (if z i < 0 then -(z i : ℝ) * F (h i) else 0)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases lt_trichotomy (z i) 0 with hlt | heq | hgt
      · have hnot : ¬ (0 < z i) := not_lt.mpr (le_of_lt hlt)
        simp [hlt, hnot, F]
      · simp [heq]
      · have hnot : ¬ (z i < 0) := not_lt.mpr (le_of_lt hgt)
        simp [hgt, hnot, F]
    apply hdfz
    refine ⟨Lpos.length, Lneg.length, by simp [Lpos], by simp [Lneg],
      fun i => Lpos.get i, fun i => hLpos_mem _ (List.get_mem _ _),
      fun j => Lneg.get j, fun j => hLneg_mem _ (List.get_mem _ _),
      (D : ℝ) * (ε / 2), by positivity, fun ω => ?_⟩
    have h1 : (∑ i : Fin Lpos.length, (Lpos.get i ω - P (Lpos.get i))) =
        (Lpos.map fun x => x ω - P x).sum := by
      exact Fin.sum_univ_fun_getElem Lpos (fun x => x ω - P x)
    have h2 : (∑ j : Fin Lneg.length, (Lneg.get j ω - P (Lneg.get j))) =
        (Lneg.map fun x => x ω - P x).sum := by
      exact Fin.sum_univ_fun_getElem Lneg (fun x => x ω - P x)
    have hdom_ω := hint_dom ω
    rw [← hlist_diff ω, ← h1, ← h2] at hdom_ω
    simp only [Finset.sum_sub_distrib] at hdom_ω
    linarith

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

lemma df_isWeakOrder {K C : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (h : IsCoherentComparativePrevisionStructure K C R) :
    IsWeakOrderOn (K ∪ C) R := by
  refine ⟨h.df1, fun f hf g hg k hk hfg hgk => ?_⟩
  by_contra hnot
  have hkf : R k f := (h.df1 f hf k hk).resolve_left hnot
  apply h.df3
  refine ⟨3, by decide, ![f, g, k], ![g, k, f],
    fun i => by fin_cases i <;> assumption,
    fun i => by fin_cases i <;> assumption,
    fun i => by fin_cases i <;> assumption,
    fun ω => ?_, Or.inl ⟨2, hkf, hnot⟩⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  linarith

lemma df_exists_unique_fair_price {K C : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (h : IsCoherentComparativePrevisionStructure K C R) :
    ∀ f ∈ K ∪ C, ∃! c : ℝ, constGamble c ∈ C ∧ indiffRel R f (constGamble c) := by
  intro f hf
  have hwo := df_isWeakOrder h
  have hrefl : ∀ x ∈ K ∪ C, R x x := fun x hx => (h.df1 x hx x hx).elim id id
  have hex : ∃ c : ℝ, constGamble c ∈ C ∧ indiffRel R f (constGamble c) := by
    rcases hf with hfK | hfC
    · exact h.df2 f hfK
    · obtain ⟨c, rfl⟩ := h.C_const f hfC
      exact ⟨c, hfC, hrefl _ (Or.inr hfC), hrefl _ (Or.inr hfC)⟩
  obtain ⟨c, hcC, hfc⟩ := hex
  refine ⟨c, ⟨hcC, hfc⟩, ?_⟩
  rintro c' ⟨hc'C, hfc'⟩
  have hc_indiff : indiffRel R (constGamble c) (constGamble c') :=
    ⟨hwo.2 _ (Or.inr hcC) _ hf _ (Or.inr hc'C) hfc.2 hfc'.1,
     hwo.2 _ (Or.inr hc'C) _ hf _ (Or.inr hcC) hfc'.2 hfc.1⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply h.df3
    refine ⟨1, Nat.zero_lt_one, ![constGamble c'], ![constGamble c],
      fun i => by fin_cases i; exact Or.inr hc'C,
      fun i => by fin_cases i; exact Or.inr hcC,
      fun i => by fin_cases i; exact hc_indiff.2,
      fun ω => ?_, Or.inr ⟨(c - c') / 2, by linarith, fun ω => ?_⟩⟩
    · simp only [Fin.sum_univ_one, Matrix.cons_val_zero, constGamble]; linarith
    · simp only [Fin.sum_univ_one, Matrix.cons_val_zero, constGamble]; linarith
  · apply h.df3
    refine ⟨1, Nat.zero_lt_one, ![constGamble c], ![constGamble c'],
      fun i => by fin_cases i; exact Or.inr hcC,
      fun i => by fin_cases i; exact Or.inr hc'C,
      fun i => by fin_cases i; exact hc_indiff.1,
      fun ω => ?_, Or.inr ⟨(c' - c) / 2, by linarith, fun ω => ?_⟩⟩
    · simp only [Fin.sum_univ_one, Matrix.cons_val_zero, constGamble]; linarith
    · simp only [Fin.sum_univ_one, Matrix.cons_val_zero, constGamble]; linarith

/-- Condition (DF3ℝ) (Proposition 3.4, p. 834). -/
def SatisfiesDF3R (G : Set (Ω → ℝ)) (R : (Ω → ℝ) → (Ω → ℝ) → Prop) : Prop :=
  ¬ ∃ (n : ℕ) (_ : 0 < n) (f g : Fin n → Ω → ℝ)
    (_ : ∀ i, f i ∈ G) (_ : ∀ i, g i ∈ G) (c : Fin n → ℝ) (_ : ∀ i, 0 < c i),
    (∀ i, R (f i) (g i)) ∧
    Dominates (fun ω => ∑ i : Fin n, c i * g i ω) (fun ω => ∑ i : Fin n, c i * f i ω) ∧
    ((∃ i, strictRel R (f i) (g i)) ∨
     UniformlySimplyDominates (fun ω => ∑ i : Fin n, c i * g i ω)
       (fun ω => ∑ i : Fin n, c i * f i ω))

lemma deFinettiCoherent_eval_const [Nonempty Ω] {S : Set (Ω → ℝ)} {P : (Ω → ℝ) → ℝ}
    (hcoh : IsDeFinettiCoherent S P) (c : ℝ) (hc : constGamble c ∈ S) :
    P (constGamble c) = c := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply hcoh
    refine ⟨1, Nat.zero_lt_one, ![constGamble c], fun i => by fin_cases i; exact hc, ![-1],
      (c - P (constGamble c)) / 2, by linarith, fun ω => ?_⟩
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, constGamble]; linarith
  · apply hcoh
    refine ⟨1, Nat.zero_lt_one, ![constGamble c], fun i => by fin_cases i; exact hc, ![1],
      (P (constGamble c) - c) / 2, by linarith, fun ω => ?_⟩
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, constGamble]; linarith

lemma deFinettiCoherent_implies_df3R {G : Set (Ω → ℝ)} {P : (Ω → ℝ) → ℝ}
    {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hcoh : IsDeFinettiCoherent G P)
    (hrep : ∀ f ∈ G, ∀ g ∈ G, R f g ↔ P g ≤ P f) :
    SatisfiesDF3R G R := by
  rintro ⟨n, hn, f, g, hfG, hgG, c, hcpos, hR, hdom, hstrict | ⟨ε, hε, husd⟩⟩
  · obtain ⟨i₀, hi₀⟩ := hstrict
    have hle : ∀ i : Fin n, P (g i) ≤ P (f i) :=
      fun i => (hrep (f i) (hfG i) (g i) (hgG i)).mp (hR i)
    have hlt : P (g i₀) < P (f i₀) := by
      have hnot : ¬ P (f i₀) ≤ P (g i₀) := fun hle' =>
        hi₀.2 ((hrep (g i₀) (hgG i₀) (f i₀) (hfG i₀)).mpr hle')
      exact lt_of_not_ge hnot
    let Δ : ℝ := ∑ i : Fin n, c i * (P (f i) - P (g i))
    have hΔ_pos : 0 < Δ := by
      have hnonneg : ∀ i : Fin n, 0 ≤ c i * (P (f i) - P (g i)) :=
        fun i => mul_nonneg (hcpos i).le (sub_nonneg.mpr (hle i))
      have hterm : 0 < c i₀ * (P (f i₀) - P (g i₀)) :=
        mul_pos (hcpos i₀) (sub_pos.mpr hlt)
      calc (0 : ℝ) < c i₀ * (P (f i₀) - P (g i₀)) := hterm
        _ ≤ ∑ i : Fin n, c i * (P (f i) - P (g i)) :=
          Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ i₀)
    apply hcoh
    refine ⟨n + n, by omega, Fin.addCases f g,
      fun i => Fin.addCases (fun a => by simpa using hfG a) (fun b => by simpa using hgG b) i,
      Fin.addCases c (fun i => -c i),
      Δ / 2, by linarith, fun ω => ?_⟩
    beta_reduce
    rw [Fin.sum_univ_add]
    have hL : (∑ i : Fin n, Fin.addCases c (fun j => -c j) (Fin.castAdd n i) *
        (Fin.addCases f g (Fin.castAdd n i) ω - P (Fin.addCases f g (Fin.castAdd n i)))) =
        (∑ i : Fin n, c i * f i ω) - ∑ i : Fin n, c i * P (f i) := by
      simp [mul_sub, Finset.sum_sub_distrib]
    have hR' : (∑ i : Fin n, Fin.addCases c (fun j => -c j) (Fin.natAdd n i) *
        (Fin.addCases f g (Fin.natAdd n i) ω - P (Fin.addCases f g (Fin.natAdd n i)))) =
        (∑ i : Fin n, c i * P (g i)) - ∑ i : Fin n, c i * g i ω := by
      have : ∀ i : Fin n, (-c i) * (g i ω - P (g i)) = c i * P (g i) - c i * g i ω :=
        fun _ => by ring
      simp [this, Finset.sum_sub_distrib]
    rw [hL, hR']
    have hΔ_eq : Δ = (∑ i : Fin n, c i * P (f i)) - ∑ i : Fin n, c i * P (g i) := by
      simp only [Δ, mul_sub, Finset.sum_sub_distrib]
    have hω := hdom ω
    simp only [constGamble]
    linarith
  · have hle : ∀ i : Fin n, P (g i) ≤ P (f i) :=
      fun i => (hrep (f i) (hfG i) (g i) (hgG i)).mp (hR i)
    have hΔ_nonneg : 0 ≤ ∑ i : Fin n, c i * (P (f i) - P (g i)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hcpos i).le (sub_nonneg.mpr (hle i))
    apply hcoh
    refine ⟨n + n, by omega, Fin.addCases f g,
      fun i => Fin.addCases (fun a => by simpa using hfG a) (fun b => by simpa using hgG b) i,
      Fin.addCases c (fun i => -c i),
      ε / 2, by linarith, fun ω => ?_⟩
    beta_reduce
    rw [Fin.sum_univ_add]
    have hL : (∑ i : Fin n, Fin.addCases c (fun j => -c j) (Fin.castAdd n i) *
        (Fin.addCases f g (Fin.castAdd n i) ω - P (Fin.addCases f g (Fin.castAdd n i)))) =
        (∑ i : Fin n, c i * f i ω) - ∑ i : Fin n, c i * P (f i) := by
      simp [mul_sub, Finset.sum_sub_distrib]
    have hR' : (∑ i : Fin n, Fin.addCases c (fun j => -c j) (Fin.natAdd n i) *
        (Fin.addCases f g (Fin.natAdd n i) ω - P (Fin.addCases f g (Fin.natAdd n i)))) =
        (∑ i : Fin n, c i * P (g i)) - ∑ i : Fin n, c i * g i ω := by
      have : ∀ i : Fin n, (-c i) * (g i ω - P (g i)) = c i * P (g i) - c i * g i ω :=
        fun _ => by ring
      simp [this, Finset.sum_sub_distrib]
    rw [hL, hR']
    have hΔ_eq : (∑ i : Fin n, c i * (P (f i) - P (g i))) =
        (∑ i : Fin n, c i * P (f i)) - ∑ i : Fin n, c i * P (g i) := by
      simp [mul_sub, Finset.sum_sub_distrib]
    have hω := husd ω
    simp only [constGamble]
    linarith

lemma df3R_implies_df3 {G : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (h : SatisfiesDF3R G R) : SatisfiesDF3 G R := by
  rintro ⟨n, hn, f, g, hfG, hgG, hR, hdom, hor⟩
  apply h
  refine ⟨n, hn, f, g, hfG, hgG, fun _ => 1, fun _ => zero_lt_one, hR, ?_, ?_⟩
  · simpa using hdom
  · rcases hor with hst | husd
    · exact Or.inl hst
    · exact Or.inr (by simpa using husd)

/-- Representation helper for Theorem 3.3 and Proposition 3.4:
Every coherent comparative prevision structure `(𝒢[K, C], ≿)` is represented by a
de Finetti coherent price function `P` on `K ∪ C`. -/
lemma coherentComparativePrevision_exists_deFinettiCoherent
    {K C : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (h : IsCoherentComparativePrevisionStructure K C R) :
    ∃ P : (Ω → ℝ) → ℝ,
      IsDeFinettiCoherent (K ∪ C) P ∧
      (∀ f ∈ K ∪ C, constGamble (P f) ∈ C ∧ indiffRel R f (constGamble (P f))) ∧
      (∀ f ∈ K ∪ C, ∀ g ∈ K ∪ C, R f g ↔ P g ≤ P f) := by
  have hwo := df_isWeakOrder h
  let P : (Ω → ℝ) → ℝ := fun f =>
    if hf : f ∈ K ∪ C then (df_exists_unique_fair_price h f hf).choose else 0
  have hFP : ∀ f ∈ K ∪ C, constGamble (P f) ∈ C ∧ indiffRel R f (constGamble (P f)) := by
    intro f hf
    simp only [P, dite_eq_left hf]
    exact (df_exists_unique_fair_price h f hf).choose_spec.1
  have hREP : ∀ f ∈ K ∪ C, ∀ g ∈ K ∪ C, R f g ↔ P g ≤ P f := by
    intro f hf g hg
    have hfP := hFP f hf
    have hgP := hFP g hg
    constructor
    · intro hfg
      by_contra hlt
      push Not at hlt
      have hconst : R (constGamble (P f)) (constGamble (P g)) :=
        hwo.2 _ (Or.inr hfP.1) _ hf _ (Or.inr hgP.1) hfP.2.2
          (hwo.2 _ hf _ hg _ (Or.inr hgP.1) hfg hgP.2.1)
      apply h.df3
      refine ⟨1, Nat.zero_lt_one, ![constGamble (P f)], ![constGamble (P g)],
        fun i => by fin_cases i; exact Or.inr hfP.1,
        fun i => by fin_cases i; exact Or.inr hgP.1,
        fun i => by fin_cases i; exact hconst,
        fun ω => ?_, Or.inr ⟨(P g - P f) / 2, by linarith, fun ω => ?_⟩⟩
      · simp only [Fin.sum_univ_one, Matrix.cons_val_zero, constGamble]; linarith
      · simp only [Fin.sum_univ_one, Matrix.cons_val_zero, constGamble]; linarith
    · intro hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have h1 : R f (constGamble (P g)) := heq ▸ hfP.2.1
        exact hwo.2 _ hf _ (Or.inr hgP.1) _ hg h1 hgP.2.2
      · by_contra hnot
        have hgf : R g f := (h.df1 f hf g hg).resolve_left hnot
        have hconst : R (constGamble (P g)) (constGamble (P f)) :=
          hwo.2 _ (Or.inr hgP.1) _ hg _ (Or.inr hfP.1) hgP.2.2
            (hwo.2 _ hg _ hf _ (Or.inr hfP.1) hgf hfP.2.1)
        apply h.df3
        refine ⟨1, Nat.zero_lt_one, ![constGamble (P g)], ![constGamble (P f)],
          fun i => by fin_cases i; exact Or.inr hgP.1,
          fun i => by fin_cases i; exact Or.inr hfP.1,
          fun i => by fin_cases i; exact hconst,
          fun ω => ?_, Or.inr ⟨(P f - P g) / 2, by linarith, fun ω => ?_⟩⟩
        · simp only [Fin.sum_univ_one, Matrix.cons_val_zero, constGamble]; linarith
        · simp only [Fin.sum_univ_one, Matrix.cons_val_zero, constGamble]; linarith
  have hGbdd : IsBoundedCollection (K ∪ C) := by
    rintro f (hfK | hfC)
    · exact h.K_bounded f hfK
    · obtain ⟨c, rfl⟩ := h.C_const f hfC
      exact isBoundedGamble_const c
  have hDFZ : SatisfiesDFZ (K ∪ C) P := by
    rintro ⟨m, n, hm, hn, f, hfG, g, hgG, ε, hε, hdom⟩
    apply h.df3
    refine ⟨m + n, by omega,
      Fin.addCases f (fun j => constGamble (P (g j))),
      Fin.addCases (fun i => constGamble (P (f i))) g,
      fun idx => Fin.addCases (fun i => by simpa using hfG i)
        (fun j => by simpa using Or.inr (hFP (g j) (hgG j)).1) idx,
      fun idx => Fin.addCases (fun i => by simpa using Or.inr (hFP (f i) (hfG i)).1)
        (fun j => by simpa using hgG j) idx,
      fun idx => Fin.addCases (fun i => by simpa using (hFP (f i) (hfG i)).2.1)
        (fun j => by simpa using (hFP (g j) (hgG j)).2.2) idx,
      fun ω => ?_, Or.inr ⟨ε, hε, fun ω => ?_⟩⟩
    · beta_reduce; rw [Fin.sum_univ_add, Fin.sum_univ_add]
      have hω := hdom ω
      simp only [Fin.addCases_left, Fin.addCases_right, constGamble]
      linarith
    · beta_reduce; rw [Fin.sum_univ_add, Fin.sum_univ_add]
      have hω := hdom ω
      simp only [Fin.addCases_left, Fin.addCases_right, constGamble]
      linarith
  exact ⟨P, (proposition_3_1 (K ∪ C) hGbdd P).mpr hDFZ, hFP, hREP⟩

/-- **Theorem 3.3 (1)** (p. 832): Qualitative reformulation of Fact 2.2. -/
theorem theorem_3_3_1 {K C : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (h : IsCoherentComparativePrevisionStructure K C R) :
    ∃ P : (Ω → ℝ) → ℝ,
      IsFinitelyAdditiveExpectation (K ∪ C) P ∧
      (∀ f ∈ K ∪ C, constGamble (P f) ∈ C ∧ indiffRel R f (constGamble (P f))) ∧
      (∀ f ∈ K ∪ C, ∀ g ∈ K ∪ C, R f g ↔ P g ≤ P f) := by
  obtain ⟨P, hcoh, hFP, hREP⟩ := coherentComparativePrevision_exists_deFinettiCoherent h
  exact ⟨P, fact_2_2 (K ∪ C) P hcoh, hFP, hREP⟩

/-- **Theorem 3.3 (2)** (p. 832): Qualitative reformulation of de Finetti's Fundamental
Theorem of Prevision (Fact 2.3(i)(a)). -/
theorem theorem_3_3_2 [Nonempty Ω] {K C : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (h : IsCoherentComparativePrevisionStructure K C R)
    {f : Ω → ℝ} (hf : IsBoundedGamble f) :
    ∃ (Phat : (Ω → ℝ) → ℝ) (R' : (Ω → ℝ) → (Ω → ℝ) → Prop),
      IsCoherentComparativePrevisionStructure (K ∪ {f}) (C ∪ {constGamble (Phat f)}) R' ∧
      ExtendsOn (K ∪ C) R ((K ∪ {f}) ∪ (C ∪ {constGamble (Phat f)})) R' := by
  obtain ⟨P, hcoh, _, hREP⟩ := coherentComparativePrevision_exists_deFinettiCoherent h
  obtain ⟨P₀, hP₀_ext, hP₀_coh⟩ := fact_2_3_i_a hcoh hf
  obtain ⟨Phat, hPhat_ext, hPhat_coh⟩ := fact_2_3_i_a hP₀_coh (isBoundedGamble_const (P₀ f))
  have hPhat_f : Phat f = P₀ f := hPhat_ext f (Or.inr rfl)
  have hPhat_const : Phat (constGamble (Phat f)) = Phat f := by
    rw [hPhat_f]
    exact deFinettiCoherent_eval_const hPhat_coh (P₀ f) (Or.inr rfl)
  let R' : (Ω → ℝ) → (Ω → ℝ) → Prop := fun g l => Phat l ≤ Phat g
  have hset_eq : (K ∪ {f}) ∪ (C ∪ {constGamble (Phat f)}) =
      ((K ∪ C) ∪ {f}) ∪ {constGamble (P₀ f)} := by
    rw [hPhat_f]
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff]
    tauto
  have hPhat_coh' : IsDeFinettiCoherent ((K ∪ {f}) ∪ (C ∪ {constGamble (Phat f)})) Phat :=
    hset_eq.symm ▸ hPhat_coh
  refine ⟨Phat, R', ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro g (hgK | rfl)
      · exact h.K_bounded g hgK
      · exact hf
    · rintro g (hgC | rfl)
      · exact h.C_const g hgC
      · exact ⟨Phat f, rfl⟩
    · intro g _ l _
      exact le_total (Phat l) (Phat g)
    · rintro g (hgK | rfl)
      · obtain ⟨c, hcC, hgc⟩ := h.df2 g hgK
        refine ⟨c, Or.inl hcC, ?_, ?_⟩
        · have hPg : Phat g = P g := (hPhat_ext g (Or.inl (Or.inl hgK))).trans (hP₀_ext g (Or.inl hgK))
          have hPc : Phat (constGamble c) = P (constGamble c) :=
            (hPhat_ext _ (Or.inl (Or.inr hcC))).trans (hP₀_ext _ (Or.inr hcC))
          dsimp only [R']
          rw [hPg, hPc]
          exact (hREP g (Or.inl hgK) (constGamble c) (Or.inr hcC)).mp hgc.1
        · have hPg : Phat g = P g := (hPhat_ext g (Or.inl (Or.inl hgK))).trans (hP₀_ext g (Or.inl hgK))
          have hPc : Phat (constGamble c) = P (constGamble c) :=
            (hPhat_ext _ (Or.inl (Or.inr hcC))).trans (hP₀_ext _ (Or.inr hcC))
          dsimp only [R']
          rw [hPg, hPc]
          exact (hREP (constGamble c) (Or.inr hcC) g (Or.inl hgK)).mp hgc.2
      · refine ⟨Phat g, Or.inr rfl, ?_, ?_⟩ <;> simp [R', hPhat_const]
    · exact df3R_implies_df3 (deFinettiCoherent_implies_df3R hPhat_coh' fun _ _ _ _ => Iff.rfl)
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases hx with hxK | hxC
      · exact Or.inl (Or.inl hxK)
      · exact Or.inr (Or.inl hxC)
    · intro x hx y hy hxy
      have hPx : Phat x = P x := (hPhat_ext x (Or.inl hx)).trans (hP₀_ext x hx)
      have hPy : Phat y = P y := (hPhat_ext y (Or.inl hy)).trans (hP₀_ext y hy)
      dsimp only [R']
      rw [hPx, hPy]
      exact (hREP x hx y hy).mp hxy
    · intro x hx y hy hxy
      have hPx : Phat x = P x := (hPhat_ext x (Or.inl hx)).trans (hP₀_ext x hx)
      have hPy : Phat y = P y := (hPhat_ext y (Or.inl hy)).trans (hP₀_ext y hy)
      refine ⟨?_, ?_⟩
      · dsimp only [R']
        rw [hPx, hPy]
        exact (hREP x hx y hy).mp hxy.1
      · dsimp only [R']
        rw [hPx, hPy]
        intro hle
        exact hxy.2 ((hREP y hy x hx).mpr hle)

/-- **Theorem 3.3 (3)** (p. 832): Qualitative reformulation of Fact 2.3(ii). -/
theorem theorem_3_3_3 [Nonempty Ω] {K C Y : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (h : IsCoherentComparativePrevisionStructure K C R)
    (hKY : K ⊆ Y) (hY : IsBoundedCollection Y) :
    ∃ (Phat : (Ω → ℝ) → ℝ) (R' : (Ω → ℝ) → (Ω → ℝ) → Prop),
      let C' : Set (Ω → ℝ) := C ∪ { g | ∃ f ∈ Y, g = constGamble (Phat f) }
      IsCoherentComparativePrevisionStructure Y C' R' ∧
      ExtendsOn (K ∪ C) R (Y ∪ C') R' := by
  obtain ⟨P, hcoh, _, hREP⟩ := coherentComparativePrevision_exists_deFinettiCoherent h
  have hG_sub : K ∪ C ⊆ Y ∪ C := Set.union_subset_union_left C hKY
  have hYC_bdd : IsBoundedCollection (Y ∪ C) := by
    rintro g (hgY | hgC)
    · exact hY g hgY
    · obtain ⟨c, rfl⟩ := h.C_const g hgC
      exact isBoundedGamble_const c
  obtain ⟨P₀, hP₀_ext, hP₀_coh⟩ := fact_2_3_ii hG_sub hYC_bdd hcoh
  let C₀ : Set (Ω → ℝ) := { g | ∃ f ∈ Y, g = constGamble (P₀ f) }
  have hYCC₀_bdd : IsBoundedCollection ((Y ∪ C) ∪ C₀) := by
    rintro g (hg | ⟨f, _, rfl⟩)
    · exact hYC_bdd g hg
    · exact isBoundedGamble_const _
  obtain ⟨Phat, hPhat_ext, hPhat_coh⟩ := fact_2_3_ii Set.subset_union_left hYCC₀_bdd hP₀_coh
  have hC₀_eq : C₀ = { g | ∃ f ∈ Y, g = constGamble (Phat f) } := by
    ext g
    simp only [C₀, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, hfY, rfl⟩
      exact ⟨f, hfY, by rw [hPhat_ext f (Or.inl hfY)]⟩
    · rintro ⟨f, hfY, rfl⟩
      exact ⟨f, hfY, by rw [hPhat_ext f (Or.inl hfY)]⟩
  let C' : Set (Ω → ℝ) := C ∪ { g | ∃ f ∈ Y, g = constGamble (Phat f) }
  have hset_eq : Y ∪ C' = (Y ∪ C) ∪ C₀ := by
    dsimp only [C']
    rw [hC₀_eq, Set.union_assoc]
  have hPhat_coh' : IsDeFinettiCoherent (Y ∪ C') Phat := hset_eq.symm ▸ hPhat_coh
  let R' : (Ω → ℝ) → (Ω → ℝ) → Prop := fun g l => Phat l ≤ Phat g
  refine ⟨Phat, R', ?_, ?_⟩
  · refine ⟨hY, ?_, ?_, ?_, ?_⟩
    · rintro g (hgC | ⟨f, _, rfl⟩)
      · exact h.C_const g hgC
      · exact ⟨Phat f, rfl⟩
    · intro g _ l _
      exact le_total (Phat l) (Phat g)
    · intro f hfY
      have hmem : constGamble (Phat f) ∈ C' := Or.inr ⟨f, hfY, rfl⟩
      have hval : Phat (constGamble (Phat f)) = Phat f :=
        deFinettiCoherent_eval_const hPhat_coh' (Phat f) (Or.inr hmem)
      exact ⟨Phat f, hmem, by simp [R', hval], by simp [R', hval]⟩
    · exact df3R_implies_df3 (deFinettiCoherent_implies_df3R hPhat_coh' fun _ _ _ _ => Iff.rfl)
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases hx with hxK | hxC
      · exact Or.inl (hKY hxK)
      · exact Or.inr (Or.inl hxC)
    · intro x hx y hy hxy
      have hPx : Phat x = P x := (hPhat_ext x (hG_sub hx)).trans (hP₀_ext x hx)
      have hPy : Phat y = P y := (hPhat_ext y (hG_sub hy)).trans (hP₀_ext y hy)
      dsimp only [R']
      rw [hPx, hPy]
      exact (hREP x hx y hy).mp hxy
    · intro x hx y hy hxy
      have hPx : Phat x = P x := (hPhat_ext x (hG_sub hx)).trans (hP₀_ext x hx)
      have hPy : Phat y = P y := (hPhat_ext y (hG_sub hy)).trans (hP₀_ext y hy)
      refine ⟨?_, ?_⟩
      · dsimp only [R']
        rw [hPx, hPy]
        exact (hREP x hx y hy).mp hxy.1
      · dsimp only [R']
        rw [hPx, hPy]
        intro hle
        exact hxy.2 ((hREP y hy x hx).mpr hle)

/-- **Proposition 3.4** (p. 834): Under `(DF1)` and `(DF2)` (for bounded `K` and constant `C`),
`(𝒢, ≿)` satisfies `(DF3)` iff it satisfies `(DF3ℝ)`. -/
theorem proposition_3_4 {K C : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hKbdd : IsBoundedCollection K) (hCconst : IsConstantCollection C)
    (hdf1 : IsCompleteOn (K ∪ C) R)
    (hdf2 : ∀ f ∈ K, ∃ c : ℝ, constGamble c ∈ C ∧ indiffRel R f (constGamble c)) :
    SatisfiesDF3 (K ∪ C) R ↔ SatisfiesDF3R (K ∪ C) R := by
  constructor
  · intro hdf3
    have hstruct : IsCoherentComparativePrevisionStructure K C R :=
      ⟨hKbdd, hCconst, hdf1, hdf2, hdf3⟩
    obtain ⟨P, hcoh, _, hREP⟩ := coherentComparativePrevision_exists_deFinettiCoherent hstruct
    exact deFinettiCoherent_implies_df3R hcoh hREP
  · exact df3R_implies_df3

end ComparativePrevisions

end ComparativeExpectations
