module

public import ComparativeExpectations.Previsions

@[expose] public section

open scoped BigOperators Classical

universe u

namespace ComparativeExpectations

/-! ## Section 4: Coherent Comparative Expectations -/

section ComparativeExpectationsSection

variable {Ω : Type u}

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

lemma isKLinearSpace_add {K : Subfield ℝ} {L : Set (Ω → ℝ)} (hL : IsKLinearSpace K L)
    {f g : Ω → ℝ} (hf : f ∈ L) (hg : g ∈ L) : (fun ω => f ω + g ω) ∈ L := by
  simpa using hL f hf g hg 1 K.one_mem 1 K.one_mem

lemma isKLinearSpace_neg {K : Subfield ℝ} {L : Set (Ω → ℝ)} (hL : IsKLinearSpace K L)
    {f : Ω → ℝ} (hf : f ∈ L) : (fun ω => -f ω) ∈ L := by
  have := hL f hf f hf (-1) (K.neg_mem K.one_mem) 0 K.zero_mem
  simpa using this

lemma isKLinearSpace_smul {K : Subfield ℝ} {L : Set (Ω → ℝ)} (hL : IsKLinearSpace K L)
    {f : Ω → ℝ} (hf : f ∈ L) {r : ℝ} (hr : r ∈ K) : (fun ω => r * f ω) ∈ L := by
  have := hL f hf f hf r hr 0 K.zero_mem
  simpa using this

lemma isKLinearSpace_zero {K : Subfield ℝ} {L : Set (Ω → ℝ)} (hL : IsKLinearSpace K L)
    {f : Ω → ℝ} (hf : f ∈ L) : constGamble (Ω := Ω) 0 ∈ L := by
  have := hL f hf f hf 0 K.zero_mem 0 K.zero_mem
  simpa [constGamble_eq] using this

lemma isKLinearSpace_finset_sum {K : Subfield ℝ} {L : Set (Ω → ℝ)} (hL : IsKLinearSpace K L)
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, f i ∈ L)
    (h0 : constGamble (Ω := Ω) 0 ∈ L) :
    (fun ω => ∑ i ∈ s, f i ω) ∈ L := by
  induction s using Finset.cons_induction with
  | empty => simpa [constGamble_eq] using h0
  | cons a s ha ih =>
    have hfa : f a ∈ L := hf a (Finset.mem_cons_self a s)
    have hfs : (fun ω => ∑ i ∈ s, f i ω) ∈ L :=
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have := isKLinearSpace_add hL hfa hfs
    simp only [Finset.sum_cons]; exact this

lemma q1_finset_sum {K : Subfield ℝ} {L : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (h : IsKLinearComparativeExpectationStructure K L R)
    (hrefl : IsReflexiveOn L R)
    {ι : Type*} (s : Finset ι) (f g : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, f i ∈ L) (hg : ∀ i ∈ s, g i ∈ L)
    (hR : ∀ i ∈ s, R (f i) (g i))
    (h0 : constGamble (Ω := Ω) 0 ∈ L) :
    R (fun ω => ∑ i ∈ s, f i ω) (fun ω => ∑ i ∈ s, g i ω) := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa [constGamble_eq] using hrefl (constGamble 0) h0
  | cons a s ha ih =>
    have hfa : f a ∈ L := hf a (Finset.mem_cons_self a s)
    have hga : g a ∈ L := hg a (Finset.mem_cons_self a s)
    have hfs : (fun ω => ∑ i ∈ s, f i ω) ∈ L :=
      isKLinearSpace_finset_sum h.isLin s f (fun i hi => hf i (Finset.mem_cons_of_mem hi)) h0
    have hgs : (fun ω => ∑ i ∈ s, g i ω) ∈ L :=
      isKLinearSpace_finset_sum h.isLin s g (fun i hi => hg i (Finset.mem_cons_of_mem hi)) h0
    have hRa : R (f a) (g a) := hR a (Finset.mem_cons_self a s)
    have hRs := ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
      (fun i hi => hg i (Finset.mem_cons_of_mem hi))
      (fun i hi => hR i (Finset.mem_cons_of_mem hi))
    have := h.q1 (f a) hfa _ hfs (g a) hga _ hgs hRa hRs
    simp only [Finset.sum_cons]; exact this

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
  have h12 : (IsReflexiveOn L R ∧ IsKLinearComparativeExpectationStructure K L R) →
      (IsPreorderOn L R ∧ IsKLinearComparativeExpectationStructure K L R) := by
    rintro ⟨hrefl, hstruct⟩
    refine ⟨⟨hrefl, fun f hf g hg k hk hfg hgk => ?_⟩, hstruct⟩
    have hsum := hstruct.q1 f hf g hg g hg k hk hfg hgk
    have hng : (fun ω => -g ω) ∈ L := isKLinearSpace_neg hL hg
    have hng_refl : R (fun ω => -g ω) (fun ω => -g ω) := hrefl _ hng
    have hadd := hstruct.q1 _ (isKLinearSpace_add hL hf hg) _ hng
      _ (isKLinearSpace_add hL hg hk) _ hng hsum hng_refl
    have hL1 : (fun ω => (f ω + g ω) + -g ω) = f := by funext ω; ring
    have hR1 : (fun ω => (g ω + k ω) + -g ω) = k := by funext ω; ring
    rwa [hL1, hR1] at hadd
  have h23 : (IsPreorderOn L R ∧ IsKLinearComparativeExpectationStructure K L R) →
      (IsPreorderOn L R ∧ IsKLinearCoherentSystem K L R) := by
    rintro ⟨hpre, hstruct⟩
    refine ⟨hpre, ?_⟩
    rintro ⟨n, hn, f, g, hfL, hgL, c, hc, hR, hdom, hor⟩
    have h0L : constGamble (Ω := Ω) 0 ∈ L := isKLinearSpace_zero hL (hfL ⟨0, hn⟩)
    have hcfL : ∀ i : Fin n, (fun ω => c i * f i ω) ∈ L :=
      fun i => isKLinearSpace_smul hL (hfL i) (hc i).1
    have hcgL : ∀ i : Fin n, (fun ω => c i * g i ω) ∈ L :=
      fun i => isKLinearSpace_smul hL (hgL i) (hc i).1
    have hcR : ∀ i : Fin n, R (fun ω => c i * f i ω) (fun ω => c i * g i ω) :=
      fun i => hstruct.q2 (f i) (hfL i) (g i) (hgL i) (c i) (hc i).1 (hc i).2 (hR i)
    have hsumR : R (fun ω => ∑ i : Fin n, c i * f i ω) (fun ω => ∑ i : Fin n, c i * g i ω) :=
      q1_finset_sum hstruct hpre.1 Finset.univ _ _ (fun i _ => hcfL i) (fun i _ => hcgL i)
        (fun i _ => hcR i) h0L
    have hsum_fL : (fun ω => ∑ i : Fin n, c i * f i ω) ∈ L :=
      isKLinearSpace_finset_sum hL Finset.univ _ (fun i _ => hcfL i) h0L
    have hsum_gL : (fun ω => ∑ i : Fin n, c i * g i ω) ∈ L :=
      isKLinearSpace_finset_sum hL Finset.univ _ (fun i _ => hcgL i) h0L
    have hnot_wd : ¬ WeaklyDominates (fun ω => ∑ i : Fin n, c i * g i ω)
        (fun ω => ∑ i : Fin n, c i * f i ω) :=
      fun hwd => hstruct.q3 _ hsum_gL _ hsum_fL hwd hsumR
    have hsum_eq : (fun ω => ∑ i : Fin n, c i * g i ω) = (fun ω => ∑ i : Fin n, c i * f i ω) :=
      (dominates_iff_weaklyDominates_or_eq.mp hdom).resolve_left hnot_wd
    rcases hor with ⟨i₀, hi₀⟩ | hwd
    · -- Show g i₀ ≿ f i₀, contradicting strictRel R (f i₀) (g i₀)
      let s : Finset (Fin n) := Finset.univ.erase i₀
      have hs_fL : (fun ω => ∑ m ∈ s, c m * f m ω) ∈ L :=
        isKLinearSpace_finset_sum hL s _ (fun m _ => hcfL m) h0L
      have hs_gL : (fun ω => ∑ m ∈ s, c m * g m ω) ∈ L :=
        isKLinearSpace_finset_sum hL s _ (fun m _ => hcgL m) h0L
      have hsR : R (fun ω => ∑ m ∈ s, c m * f m ω) (fun ω => ∑ m ∈ s, c m * g m ω) :=
        q1_finset_sum hstruct hpre.1 s _ _ (fun m _ => hcfL m) (fun m _ => hcgL m)
          (fun m _ => hcR m) h0L
      let shift : Ω → ℝ := fun ω => c i₀ * f i₀ ω + -(∑ m ∈ s, c m * g m ω)
      have hshiftL : shift ∈ L := isKLinearSpace_add hL (hcfL i₀) (isKLinearSpace_neg hL hs_gL)
      have hadd := hstruct.q1 _ hs_fL _ hshiftL _ hs_gL _ hshiftL hsR (hpre.1 shift hshiftL)
      have hL_eq : (fun ω => (∑ m ∈ s, c m * f m ω) + shift ω) = (fun ω => c i₀ * g i₀ ω) := by
        funext ω
        have hsum_ω : (∑ i : Fin n, c i * g i ω) = (∑ i : Fin n, c i * f i ω) :=
          congrFun hsum_eq ω
        have h1 : (∑ i : Fin n, c i * g i ω) = c i₀ * g i₀ ω + ∑ m ∈ s, c m * g m ω :=
          (Finset.add_sum_erase Finset.univ (fun i => c i * g i ω) (Finset.mem_univ i₀)).symm
        have h2 : (∑ i : Fin n, c i * f i ω) = c i₀ * f i₀ ω + ∑ m ∈ s, c m * f m ω :=
          (Finset.add_sum_erase Finset.univ (fun i => c i * f i ω) (Finset.mem_univ i₀)).symm
        dsimp only [shift]
        linarith
      have hR_eq : (fun ω => (∑ m ∈ s, c m * g m ω) + shift ω) = (fun ω => c i₀ * f i₀ ω) := by
        funext ω; dsimp only [shift]; ring
      rw [hL_eq, hR_eq] at hadd
      have hinvK : (c i₀)⁻¹ ∈ K := K.inv_mem (hc i₀).1
      have hinv_pos : 0 < (c i₀)⁻¹ := inv_pos.mpr (hc i₀).2
      have hscaled := hstruct.q2 _ (hcgL i₀) _ (hcfL i₀) (c i₀)⁻¹ hinvK hinv_pos hadd
      have hne : c i₀ ≠ 0 := ne_of_gt (hc i₀).2
      have hg_eq : (fun ω => (c i₀)⁻¹ * (c i₀ * g i₀ ω)) = g i₀ := by
        funext ω; field_simp
      have hf_eq : (fun ω => (c i₀)⁻¹ * (c i₀ * f i₀ ω)) = f i₀ := by
        funext ω; field_simp
      rw [hg_eq, hf_eq] at hscaled
      exact hi₀.2 hscaled
    · exact hnot_wd hwd
  have h31 : IsCompleteOn L R →
      (IsPreorderOn L R ∧ IsKLinearCoherentSystem K L R) →
      (IsReflexiveOn L R ∧ IsKLinearComparativeExpectationStructure K L R) := by
    intro hcomp ⟨hpre, hcoh⟩
    refine ⟨hpre.1, hL, ?_, ?_, ?_⟩
    · -- (Q1)
      intro f hf f' hf' g hg g' hg' hfg hfg'
      by_contra hnot
      have hadd_f : (fun ω => f ω + f' ω) ∈ L := isKLinearSpace_add hL hf hf'
      have hadd_g : (fun ω => g ω + g' ω) ∈ L := isKLinearSpace_add hL hg hg'
      have hrev : R (fun ω => g ω + g' ω) (fun ω => f ω + f' ω) :=
        (hcomp _ hadd_f _ hadd_g).resolve_left hnot
      apply hcoh
      refine ⟨3, by decide,
        ![f, f', fun ω => g ω + g' ω],
        ![g, g', fun ω => f ω + f' ω],
        fun i => by fin_cases i <;> assumption,
        fun i => by fin_cases i <;> assumption,
        fun _ => 1, fun _ => ⟨K.one_mem, zero_lt_one⟩,
        fun i => by fin_cases i <;> assumption,
        fun ω => ?_, Or.inl ⟨2, hrev, hnot⟩⟩
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, one_mul]
      linarith
    · -- (Q2)
      intro f hf g hg r hrK hrpos hfg
      by_contra hnot
      have hrf : (fun ω => r * f ω) ∈ L := isKLinearSpace_smul hL hf hrK
      have hrg : (fun ω => r * g ω) ∈ L := isKLinearSpace_smul hL hg hrK
      have hrev : R (fun ω => r * g ω) (fun ω => r * f ω) :=
        (hcomp _ hrf _ hrg).resolve_left hnot
      apply hcoh
      refine ⟨2, by decide,
        ![f, fun ω => r * g ω],
        ![g, fun ω => r * f ω],
        fun i => by fin_cases i <;> assumption,
        fun i => by fin_cases i <;> assumption,
        ![r, 1], fun i => by fin_cases i; exact ⟨hrK, hrpos⟩; exact ⟨K.one_mem, zero_lt_one⟩,
        fun i => by fin_cases i <;> assumption,
        fun ω => ?_, Or.inl ⟨1, hrev, hnot⟩⟩
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, one_mul]
      linarith
    · -- (Q3)
      intro f hf g hg hwd hgf
      apply hcoh
      refine ⟨1, Nat.zero_lt_one, ![g], ![f],
        fun i => by fin_cases i; exact hg,
        fun i => by fin_cases i; exact hf,
        fun _ => 1, fun _ => ⟨K.one_mem, zero_lt_one⟩,
        fun i => by fin_cases i; exact hgf,
        fun ω => ?_, Or.inr ⟨fun ω => ?_, ?_⟩⟩
      · simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]; exact hwd.1 ω
      · simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]; exact hwd.1 ω
      · obtain ⟨ω₀, hω₀⟩ := hwd.2
        exact ⟨ω₀, by simpa only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul] using hω₀⟩
  exact ⟨h12, h23, fun hcomp => ⟨⟨h12, fun h2 => h31 hcomp (h23 h2)⟩, ⟨h23, fun h3 => h12 (h31 hcomp h3)⟩⟩⟩

end ComparativeExpectationsSection

end ComparativeExpectations
