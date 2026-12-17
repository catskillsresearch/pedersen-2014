module

public import ComparativeExpectations.Expectations

@[expose] public section

open scoped BigOperators Classical

universe u

namespace ComparativeExpectations

/-! ## Section 5: Fundamental Theorem of Comparative Expectations -/

section FundamentalTheorem

variable {Ω : Type u}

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
  intro i₀
  refine ⟨hchain i₀, ?_⟩
  by_contra hnot
  apply hcoh
  refine ⟨n, hn,
    fun i => g i.castSucc, fun i => g i.succ,
    fun i => hgX i.castSucc, fun i => hgX i.succ,
    fun _ => 1, fun _ => ⟨K.one_mem, zero_lt_one⟩,
    hchain, fun ω => ?_, Or.inl ⟨i₀, hchain i₀, hnot⟩⟩
  -- Telescoping sum: ∑_{i < n} g(i+1)(ω) = ∑_{i < n} g(i)(ω) since g(n) = g(0)
  have htele : ∀ (m : ℕ) (a : Fin (m + 1) → ℝ),
      (∑ i : Fin m, a i.succ) + a 0 = (∑ i : Fin m, a i.castSucc) + a (Fin.last m) := by
    intro m a
    rw [add_comm, ← Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hω := htele n (fun j => g j ω)
  have hcyc_ω : g (Fin.last n) ω = g 0 ω := congrFun hcyc ω
  simp only [one_mul]
  linarith

/-- Helper: Coherence is unaffected by restricting `R` to `X × X`. -/
def restrictRel (X : Set (Ω → ℝ)) (R : (Ω → ℝ) → (Ω → ℝ) → Prop) :
    (Ω → ℝ) → (Ω → ℝ) → Prop :=
  fun x y => x ∈ X ∧ y ∈ X ∧ R x y

lemma isKLinearCoherentSystem_restrictRel {K : Subfield ℝ} {X : Set (Ω → ℝ)}
    {R : (Ω → ℝ) → (Ω → ℝ) → Prop} :
    IsKLinearCoherentSystem K X (restrictRel X R) ↔ IsKLinearCoherentSystem K X R := by
  constructor <;> intro h <;> rintro ⟨n, hn, f, g, hfX, hgX, c, hc, hR, hdom, hor⟩ <;> apply h
  · refine ⟨n, hn, f, g, hfX, hgX, c, hc, fun i => ⟨hfX i, hgX i, hR i⟩, hdom, ?_⟩
    rcases hor with ⟨i, hi1, hi2⟩ | hwd
    · exact Or.inl ⟨i, ⟨hfX i, hgX i, hi1⟩, fun h => hi2 h.2.2⟩
    · exact Or.inr hwd
  · refine ⟨n, hn, f, g, hfX, hgX, c, hc, fun i => (hR i).2.2, hdom, ?_⟩
    rcases hor with ⟨i, hi1, hi2⟩ | hwd
    · exact Or.inl ⟨i, hi1.2.2, fun h => hi2 ⟨hgX i, hfX i, h⟩⟩
    · exact Or.inr hwd

/-- Condition (T1) in the proof of Theorem 5.2 (p. 840). -/
private def CondT1 (K : Subfield ℝ) (X : Set (Ω → ℝ))
    (R : (Ω → ℝ) → (Ω → ℝ) → Prop) (f g : Ω → ℝ) : Prop :=
  ∃ (m : ℕ) (fi gi : Fin m → Ω → ℝ) (_ : ∀ i, fi i ∈ X) (_ : ∀ i, gi i ∈ X)
    (ci : Fin m → ℝ) (_ : ∀ i, ci i ∈ K ∧ 0 < ci i) (c : ℝ) (_ : c ∈ K ∧ 0 < c),
    (∀ i, R (fi i) (gi i)) ∧
    Dominates (fun ω => c * g ω + ∑ i : Fin m, ci i * gi i ω)
              (fun ω => c * f ω + ∑ i : Fin m, ci i * fi i ω) ∧
    ((∀ i, indiffRel R (fi i) (gi i)) →
      WeaklyDominates (fun ω => c * g ω + ∑ i : Fin m, ci i * gi i ω)
                      (fun ω => c * f ω + ∑ i : Fin m, ci i * fi i ω))

/-- Condition (T2) in the proof of Theorem 5.2 (p. 840): symmetric to (T1) with `f` and `g` swapped. -/
private def CondT2 (K : Subfield ℝ) (X : Set (Ω → ℝ))
    (R : (Ω → ℝ) → (Ω → ℝ) → Prop) (f g : Ω → ℝ) : Prop :=
  CondT1 K X R g f

/-- Combining a weak (T1)-style domination with `(T2)` yields a contradiction with coherence. -/
private lemma not_condT1_weak_and_condT2 {K : Subfield ℝ} {X : Set (Ω → ℝ)}
    {R : (Ω → ℝ) → (Ω → ℝ) → Prop} (hcoh : IsKLinearCoherentSystem K X R)
    {f g : Ω → ℝ}
    {m : ℕ} {fi gi : Fin m → Ω → ℝ} (hfiX : ∀ i, fi i ∈ X) (hgiX : ∀ i, gi i ∈ X)
    {ci : Fin m → ℝ} (hci : ∀ i, ci i ∈ K ∧ 0 < ci i)
    {c : ℝ} (hc : c ∈ K ∧ 0 < c)
    (hR1 : ∀ i, R (fi i) (gi i))
    (hdom1 : Dominates (fun ω => c * g ω + ∑ i : Fin m, ci i * gi i ω)
                       (fun ω => c * f ω + ∑ i : Fin m, ci i * fi i ω))
    (hT2 : CondT2 K X R f g) : False := by
  obtain ⟨n, f'j, g'j, hf'X, hg'X, c'j, hc'j, c', hc', hR2, hdom2, hstrict2⟩ := hT2
  -- Note: in CondT2 = CondT1 K X R g f, f'j ≿ g'j and c' * f + ∑ c'j * g'j ≥ c' * g + ∑ c'j * f'j
  have hcomb_dom : Dominates
      (fun ω => (∑ i : Fin m, (c' * ci i) * gi i ω) + ∑ j : Fin n, (c * c'j j) * g'j j ω)
      (fun ω => (∑ i : Fin m, (c' * ci i) * fi i ω) + ∑ j : Fin n, (c * c'j j) * f'j j ω) := by
    intro ω
    have h1 := mul_le_mul_of_nonneg_left (hdom1 ω) hc'.2.le
    have h2 := mul_le_mul_of_nonneg_left (hdom2 ω) hc.2.le
    simp only [mul_add, Finset.mul_sum] at h1 h2
    have h1' : (∑ i : Fin m, c' * (ci i * fi i ω)) = ∑ i : Fin m, (c' * ci i) * fi i ω :=
      Finset.sum_congr rfl fun i _ => by ring
    have h2' : (∑ i : Fin m, c' * (ci i * gi i ω)) = ∑ i : Fin m, (c' * ci i) * gi i ω :=
      Finset.sum_congr rfl fun i _ => by ring
    have h3' : (∑ j : Fin n, c * (c'j j * f'j j ω)) = ∑ j : Fin n, (c * c'j j) * f'j j ω :=
      Finset.sum_congr rfl fun j _ => by ring
    have h4' : (∑ j : Fin n, c * (c'j j * g'j j ω)) = ∑ j : Fin n, (c * c'j j) * g'j j ω :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h1', h2'] at h1
    rw [h3', h4'] at h2
    linarith
  by_cases hmn : m + n = 0
  · have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm; subst hn
    have hwd2 := hstrict2 fun j => j.elim0
    obtain ⟨ω₀, hω₀⟩ := hwd2.2
    have h1 := hdom1 ω₀
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1 hω₀
    have hlt : g ω₀ < f ω₀ := lt_of_mul_lt_mul_left hω₀ hc'.2.le
    have hle : f ω₀ ≤ g ω₀ := le_of_mul_le_mul_left h1 hc.2
    linarith
  · have hpos : 0 < m + n := Nat.pos_of_ne_zero hmn
    apply hcoh
    refine ⟨m + n, hpos, Fin.addCases fi f'j, Fin.addCases gi g'j,
      fun idx => Fin.addCases (fun i => by simpa using hfiX i) (fun j => by simpa using hf'X j) idx,
      fun idx => Fin.addCases (fun i => by simpa using hgiX i) (fun j => by simpa using hg'X j) idx,
      Fin.addCases (fun i => c' * ci i) (fun j => c * c'j j),
      fun idx => Fin.addCases
        (fun i => by simpa using And.intro (K.mul_mem hc'.1 (hci i).1) (mul_pos hc'.2 (hci i).2))
        (fun j => by simpa using And.intro (K.mul_mem hc.1 (hc'j j).1) (mul_pos hc.2 (hc'j j).2)) idx,
      fun idx => Fin.addCases (fun i => by simpa using hR1 i) (fun j => by simpa using hR2 j) idx,
      fun ω => ?_, ?_⟩
    · beta_reduce; rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simpa only [Fin.addCases_left, Fin.addCases_right] using hcomb_dom ω
    · by_cases hall : ∀ j : Fin n, indiffRel R (f'j j) (g'j j)
      · right
        have hwd2 := hstrict2 hall
        obtain ⟨ω₀, hω₀⟩ := hwd2.2
        refine ⟨fun ω => ?_, ⟨ω₀, ?_⟩⟩
        · beta_reduce; rw [Fin.sum_univ_add, Fin.sum_univ_add]
          simpa only [Fin.addCases_left, Fin.addCases_right] using hcomb_dom ω
        · beta_reduce; rw [Fin.sum_univ_add, Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right]
          have h1 := mul_le_mul_of_nonneg_left (hdom1 ω₀) hc'.2.le
          have h2 := mul_lt_mul_of_pos_left hω₀ hc.2
          simp only [mul_add, Finset.mul_sum] at h1 h2
          have h1' : (∑ i : Fin m, c' * (ci i * fi i ω₀)) = ∑ i : Fin m, (c' * ci i) * fi i ω₀ :=
            Finset.sum_congr rfl fun i _ => by ring
          have h2' : (∑ i : Fin m, c' * (ci i * gi i ω₀)) = ∑ i : Fin m, (c' * ci i) * gi i ω₀ :=
            Finset.sum_congr rfl fun i _ => by ring
          have h3' : (∑ j : Fin n, c * (c'j j * f'j j ω₀)) = ∑ j : Fin n, (c * c'j j) * f'j j ω₀ :=
            Finset.sum_congr rfl fun j _ => by ring
          have h4' : (∑ j : Fin n, c * (c'j j * g'j j ω₀)) = ∑ j : Fin n, (c * c'j j) * g'j j ω₀ :=
            Finset.sum_congr rfl fun j _ => by ring
          rw [h1', h2'] at h1
          rw [h3', h4'] at h2
          linarith
      · left
        push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        have hnot : ¬ R (g'j j₀) (f'j j₀) := fun h => hj₀ ⟨hR2 j₀, h⟩
        exact ⟨Fin.natAdd m j₀, by simpa using hR2 j₀, by simpa using hnot⟩

/-- Core of Theorem 5.2, stated for an arbitrary relation R. -/
private theorem theorem_5_2_core {K : Subfield ℝ} {X : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hcoh : IsKLinearCoherentSystem K X R)
    {f g : Ω → ℝ} (hfg : ¬ R f g) (hgf : ¬ R g f) :
    ∃ R' : (Ω → ℝ) → (Ω → ℝ) → Prop,
      IsKLinearCoherentSystem K (X ∪ {f, g}) R' ∧
      ExtendsOn X R (X ∪ {f, g}) R' ∧
      (R' f g ∨ R' g f) := by
  let Rb : (Ω → ℝ) → (Ω → ℝ) → Prop := restrictRel X R
  have hcoh_b : IsKLinearCoherentSystem K X Rb := isKLinearCoherentSystem_restrictRel.mpr hcoh
  have hnot_both : ¬ (CondT1 K X Rb f g ∧ CondT2 K X Rb f g) := by
    rintro ⟨⟨m, fi, gi, hfiX, hgiX, ci, hci, c, hc, hR1, hdom1, _⟩, hT2⟩
    exact not_condT1_weak_and_condT2 hcoh_b hfiX hgiX hci hc hR1 hdom1 hT2
  -- Helper: adding `(u, v)` when `¬ CondT1 K X Rb u v ∧ CondT2 K X Rb u v`
  have hcase_single : ∀ {u v : Ω → ℝ}, ¬ R u v → ¬ R v u →
      ¬ CondT1 K X Rb u v → CondT2 K X Rb u v →
      let R' : (Ω → ℝ) → (Ω → ℝ) → Prop := fun x y => Rb x y ∨ (x = u ∧ y = v)
      IsKLinearCoherentSystem K (X ∪ {u, v}) R' ∧
      ExtendsOn X R (X ∪ {u, v}) R' ∧ R' u v := by
    intro u v huv hvu hnT1 hT2 R'
    refine ⟨?_, ?_, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨k, hk, h, l, _, _, d, hd, hR', hdom, hor⟩
      let A : Finset (Fin k) := Finset.univ.filter (fun i => h i = u ∧ l i = v)
      let B : Finset (Fin k) := Finset.univ.filter (fun i => ¬ (h i = u ∧ l i = v))
      have hB_Rb : ∀ i ∈ B, Rb (h i) (l i) := fun i hi =>
        (hR' i).resolve_right (Finset.mem_filter.mp hi).2
      let eB : Fin B.card ≃ { i : Fin k // i ∈ B } := B.equivFin.symm
      have hsum_split : ∀ (F : Fin k → ℝ),
          ∑ i : Fin k, F i = (∑ i ∈ A, F i) + ∑ j : Fin B.card, F (eB j).1 := by
        intro F
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => h i = u ∧ l i = v) F]
        congr 1
        rw [← Finset.sum_coe_sort B F]
        exact (Equiv.sum_comp eB (fun x : { i : Fin k // i ∈ B } => F x.1)).symm
      by_cases hAne : A.Nonempty
      · set c : ℝ := ∑ i ∈ A, d i
        have hcK : c ∈ K := K.toSubring.toAddSubgroup.sum_mem fun i _ => (hd i).1
        have hcpos : 0 < c := Finset.sum_pos (fun i _ => (hd i).2) hAne
        have hsum_h : ∀ ω, ∑ i : Fin k, d i * h i ω =
            c * u ω + ∑ j : Fin B.card, d (eB j).1 * h (eB j).1 ω := by
          intro ω
          rw [hsum_split (fun i => d i * h i ω)]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2.1]
        have hsum_l : ∀ ω, ∑ i : Fin k, d i * l i ω =
            c * v ω + ∑ j : Fin B.card, d (eB j).1 * l (eB j).1 ω := by
          intro ω
          rw [hsum_split (fun i => d i * l i ω)]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2.2]
        have hdom_split : Dominates
            (fun ω => c * v ω + ∑ j : Fin B.card, d (eB j).1 * l (eB j).1 ω)
            (fun ω => c * u ω + ∑ j : Fin B.card, d (eB j).1 * h (eB j).1 ω) := by
          intro ω
          have := hdom ω
          beta_reduce at this
          rwa [hsum_h ω, hsum_l ω] at this
        exact not_condT1_weak_and_condT2 hcoh_b
          (fun j => (hB_Rb (eB j).1 (eB j).2).1)
          (fun j => (hB_Rb (eB j).1 (eB j).2).2.1)
          (fun j => hd (eB j).1) ⟨hcK, hcpos⟩
          (fun j => hB_Rb (eB j).1 (eB j).2) hdom_split hT2
      · -- A = ∅: all pairs are in B, contradicting coherence of (X, Rb)
        rw [Finset.not_nonempty_iff_eq_empty] at hAne
        have hallB : ∀ i : Fin k, Rb (h i) (l i) := fun i => by
          have hi : i ∉ A := by simp [hAne]
          have hne : ¬ (h i = u ∧ l i = v) := fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
          exact (hR' i).resolve_right hne
        apply hcoh_b
        refine ⟨k, hk, h, l, fun i => (hallB i).1, fun i => (hallB i).2.1, d, hd, hallB, hdom, ?_⟩
        rcases hor with ⟨i₀, hi₀⟩ | hwd
        · exact Or.inl ⟨i₀, hallB i₀, fun hrev => hi₀.2 (Or.inl hrev)⟩
        · exact Or.inr hwd
    · refine ⟨Set.subset_union_left, fun x hx y hy hxy => Or.inl ⟨hx, hy, hxy⟩,
        fun x hx y hy hxy => ⟨Or.inl ⟨hx, hy, hxy.1⟩, ?_⟩⟩
      rintro (hRb | ⟨rfl, rfl⟩)
      · exact hxy.2 hRb.2.2
      · exact hvu hxy.1
  by_cases hT1 : CondT1 K X Rb f g
  · have hnT2 : ¬ CondT2 K X Rb f g := fun hT2 => hnot_both ⟨hT1, hT2⟩
    have hres := hcase_single hgf hfg hnT2 hT1
    let R' : (Ω → ℝ) → (Ω → ℝ) → Prop := fun x y => Rb x y ∨ (x = g ∧ y = f)
    have hset : X ∪ {f, g} = X ∪ {g, f} := by ext x; simp [Set.mem_union, Set.mem_insert_iff]; tauto
    refine ⟨R', hset.symm ▸ hres.1, hset.symm ▸ hres.2.1, Or.inr hres.2.2⟩
  · by_cases hT2 : CondT2 K X Rb f g
    · have hres := hcase_single hfg hgf hT1 hT2
      let R' : (Ω → ℝ) → (Ω → ℝ) → Prop := fun x y => Rb x y ∨ (x = f ∧ y = g)
      exact ⟨R', hres.1, hres.2.1, Or.inl hres.2.2⟩
    · -- Both (T1) and (T2) are false: add both (f, g) and (g, f)
      let R' : (Ω → ℝ) → (Ω → ℝ) → Prop := fun x y => Rb x y ∨ (x = f ∧ y = g) ∨ (x = g ∧ y = f)
      refine ⟨R', ?_, ?_, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · rintro ⟨k, hk, h, l, _, _, d, hd, hR', hdom, hor⟩
        let A₁ : Finset (Fin k) := Finset.univ.filter (fun i => h i = f ∧ l i = g)
        let A₂ : Finset (Fin k) := Finset.univ.filter (fun i => ¬ (h i = f ∧ l i = g) ∧ (h i = g ∧ l i = f))
        let B : Finset (Fin k) := Finset.univ.filter (fun i => ¬ (h i = f ∧ l i = g) ∧ ¬ (h i = g ∧ l i = f))
        have hB_Rb : ∀ i ∈ B, Rb (h i) (l i) := by
          intro i hi
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
          rcases hR' i with hRb | hfg' | hgf'
          · exact hRb
          · exact absurd hfg' h1
          · exact absurd hgf' h2
        let eB : Fin B.card ≃ { i : Fin k // i ∈ B } := B.equivFin.symm
        have hsum_split : ∀ (F : Fin k → ℝ),
            ∑ i : Fin k, F i = (∑ i ∈ A₁, F i) + (∑ i ∈ A₂, F i) + ∑ j : Fin B.card, F (eB j).1 := by
          intro F
          have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin k => h i = f ∧ l i = g) F).symm
          have h2 := (Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun i : Fin k => ¬ (h i = f ∧ l i = g)))
            (fun i : Fin k => h i = g ∧ l i = f) F).symm
          have hA₂ : (Finset.univ.filter (fun i : Fin k => ¬ (h i = f ∧ l i = g))).filter
              (fun i : Fin k => h i = g ∧ l i = f) = A₂ := by
            ext i; simp [A₂]
          have hB_eq : (Finset.univ.filter (fun i : Fin k => ¬ (h i = f ∧ l i = g))).filter
              (fun i : Fin k => ¬ (h i = g ∧ l i = f)) = B := by
            ext i; simp [B]
          rw [h1, h2, hA₂, hB_eq, add_assoc]
          congr 2
          rw [← Finset.sum_coe_sort B F]
          exact (Equiv.sum_comp eB (fun x : { i : Fin k // i ∈ B } => F x.1)).symm
        set a₁ : ℝ := ∑ i ∈ A₁, d i
        set a₂ : ℝ := ∑ i ∈ A₂, d i
        have ha₁K : a₁ ∈ K := K.toSubring.toAddSubgroup.sum_mem fun i _ => (hd i).1
        have ha₂K : a₂ ∈ K := K.toSubring.toAddSubgroup.sum_mem fun i _ => (hd i).1
        have hsum_h : ∀ ω, ∑ i : Fin k, d i * h i ω =
            a₁ * f ω + a₂ * g ω + ∑ j : Fin B.card, d (eB j).1 * h (eB j).1 ω := by
          intro ω
          rw [hsum_split (fun i => d i * h i ω)]
          congr 1
          congr 1
          · rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2.1]
          · rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2.2.1]
        have hsum_l : ∀ ω, ∑ i : Fin k, d i * l i ω =
            a₁ * g ω + a₂ * f ω + ∑ j : Fin B.card, d (eB j).1 * l (eB j).1 ω := by
          intro ω
          rw [hsum_split (fun i => d i * l i ω)]
          congr 1
          congr 1
          · rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2.2]
          · rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2.2.2]
        -- Any strict pair in R' must lie in B and be strict in Rb
        have hstrict_B : (∃ i : Fin k, strictRel R' (h i) (l i)) →
            ∃ j : Fin B.card, strictRel Rb (h (eB j).1) (l (eB j).1) := by
          rintro ⟨i₀, hi₀1, hi₀2⟩
          have hnot_fg : ¬ (h i₀ = f ∧ l i₀ = g) := by
            rintro ⟨rfl, rfl⟩; exact hi₀2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
          have hnot_gf : ¬ (h i₀ = g ∧ l i₀ = f) := by
            rintro ⟨rfl, rfl⟩; exact hi₀2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
          have hi₀B : i₀ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hnot_fg, hnot_gf⟩
          refine ⟨eB.symm ⟨i₀, hi₀B⟩, ?_, ?_⟩
          · simp only [Equiv.apply_symm_apply]; exact hB_Rb i₀ hi₀B
          · simp only [Equiv.apply_symm_apply]; exact fun hrev => hi₀2 (Or.inl hrev)
        rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
        · -- a₁ < a₂: establish (T2)
          apply hT2
          refine ⟨B.card, fun j => h (eB j).1, fun j => l (eB j).1,
            fun j => (hB_Rb (eB j).1 (eB j).2).1,
            fun j => (hB_Rb (eB j).1 (eB j).2).2.1,
            fun j => d (eB j).1, fun j => hd (eB j).1,
            a₂ - a₁, ⟨K.sub_mem ha₂K ha₁K, sub_pos.mpr hlt⟩,
            fun j => hB_Rb (eB j).1 (eB j).2,
            fun ω => ?_, fun hall => ?_⟩
          · have hω := hdom ω; beta_reduce at hω; rw [hsum_h ω, hsum_l ω] at hω; linarith
          · rcases hor with hst | hwd
            · obtain ⟨j₀, hj₀⟩ := hstrict_B hst
              exact absurd (hall j₀).2 hj₀.2
            · refine ⟨fun ω => ?_, ?_⟩
              · have hω := hdom ω; beta_reduce at hω; rw [hsum_h ω, hsum_l ω] at hω; linarith
              · obtain ⟨ω₀, hω₀⟩ := hwd.2
                beta_reduce at hω₀
                rw [hsum_h ω₀, hsum_l ω₀] at hω₀
                exact ⟨ω₀, by linarith⟩
        · -- a₁ = a₂: cancel f and g, contradict coherence of (X, Rb)
          have hB_dom : Dominates
              (fun ω => ∑ j : Fin B.card, d (eB j).1 * l (eB j).1 ω)
              (fun ω => ∑ j : Fin B.card, d (eB j).1 * h (eB j).1 ω) := by
            intro ω
            have hω := hdom ω; beta_reduce at hω; rw [hsum_h ω, hsum_l ω, heq] at hω; linarith
          by_cases hBne : B.Nonempty
          · apply hcoh_b
            refine ⟨B.card, Finset.card_pos.mpr hBne,
              fun j => h (eB j).1, fun j => l (eB j).1,
              fun j => (hB_Rb (eB j).1 (eB j).2).1,
              fun j => (hB_Rb (eB j).1 (eB j).2).2.1,
              fun j => d (eB j).1, fun j => hd (eB j).1,
              fun j => hB_Rb (eB j).1 (eB j).2, hB_dom, ?_⟩
            rcases hor with hst | hwd
            · exact Or.inl (hstrict_B hst)
            · right
              obtain ⟨ω₀, hω₀⟩ := hwd.2
              beta_reduce at hω₀
              rw [hsum_h ω₀, hsum_l ω₀, heq] at hω₀
              exact ⟨hB_dom, ⟨ω₀, by linarith⟩⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hBne
            rcases hor with hst | hwd
            · obtain ⟨j₀, _⟩ := hstrict_B hst
              have hmem := (eB j₀).2
              simp [hBne] at hmem
            · obtain ⟨ω₀, hω₀⟩ := hwd.2
              beta_reduce at hω₀
              rw [hsum_h ω₀, hsum_l ω₀, heq] at hω₀
              haveI : IsEmpty (Fin B.card) := by rw [hBne, Finset.card_empty]; infer_instance
              simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hω₀
              linarith
        · -- a₂ < a₁: establish (T1)
          apply hT1
          refine ⟨B.card, fun j => h (eB j).1, fun j => l (eB j).1,
            fun j => (hB_Rb (eB j).1 (eB j).2).1,
            fun j => (hB_Rb (eB j).1 (eB j).2).2.1,
            fun j => d (eB j).1, fun j => hd (eB j).1,
            a₁ - a₂, ⟨K.sub_mem ha₁K ha₂K, sub_pos.mpr hgt⟩,
            fun j => hB_Rb (eB j).1 (eB j).2,
            fun ω => ?_, fun hall => ?_⟩
          · have hω := hdom ω; beta_reduce at hω; rw [hsum_h ω, hsum_l ω] at hω; linarith
          · rcases hor with hst | hwd
            · obtain ⟨j₀, hj₀⟩ := hstrict_B hst
              exact absurd (hall j₀).2 hj₀.2
            · refine ⟨fun ω => ?_, ?_⟩
              · have hω := hdom ω; beta_reduce at hω; rw [hsum_h ω, hsum_l ω] at hω; linarith
              · obtain ⟨ω₀, hω₀⟩ := hwd.2
                beta_reduce at hω₀
                rw [hsum_h ω₀, hsum_l ω₀] at hω₀
                exact ⟨ω₀, by linarith⟩
      · refine ⟨Set.subset_union_left, fun x hx y hy hxy => Or.inl ⟨hx, hy, hxy⟩,
          fun x hx y hy hxy => ⟨Or.inl ⟨hx, hy, hxy.1⟩, ?_⟩⟩
        rintro (hRb | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hxy.2 hRb.2.2
        · exact hgf hxy.1
        · exact hfg hxy.1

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
  obtain ⟨R', hcoh', ⟨hsub, hle, hlt⟩, hfg'⟩ :=
    theorem_5_2_core (isKLinearCoherentSystem_restrictRel.mpr hcoh) hfg hgf
  refine ⟨R', hcoh', ⟨hsub, fun x hx y hy h => hle x hx y hy ⟨hx, hy, h⟩,
    fun x hx y hy h => hlt x hx y hy ⟨⟨hx, hy, h.1⟩, fun h' => h.2 h'.2.2⟩⟩, hfg'⟩

/-- **Theorem 5.3** (p. 841): Every `K`-linear coherent system `(X, ≿)` can be extended
to a weakly ordered `K`-linear coherent system `(X, ≿')`. -/
theorem theorem_5_3 {K : Subfield ℝ} {X : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hcoh : IsKLinearCoherentSystem K X R) :
    ∃ R' : (Ω → ℝ) → (Ω → ℝ) → Prop,
      IsWeakOrderOn X R' ∧
      IsKLinearCoherentSystem K X R' ∧
      ExtendsOn X R X R' := by
  let Ext := { S : (Ω → ℝ) → (Ω → ℝ) → Prop //
    IsKLinearCoherentSystem K X S ∧ ExtendsOn X R X S }
  let ord : Ext → Ext → Prop := fun S₁ S₂ => ExtendsOn X S₁.1 X S₂.1
  have hord_refl : ∀ S : Ext, ord S S := fun S => extendsOn_refl X S.1
  have hord_trans : ∀ S₁ S₂ S₃ : Ext, ord S₁ S₂ → ord S₂ S₃ → ord S₁ S₃ :=
    fun _ _ _ => extendsOn_trans
  obtain ⟨M, hM_max⟩ := exists_maximal_of_chains_bounded (r := ord) (by
    intro c hc
    by_cases hce : c = ∅
    · subst hce
      exact ⟨⟨R, hcoh, extendsOn_refl X R⟩, fun _ hx => hx.elim⟩
    · have hcne : c.Nonempty := Set.nonempty_iff_ne_empty.mpr hce
      obtain ⟨S₀, hS₀⟩ := hcne
      let U : (Ω → ℝ) → (Ω → ℝ) → Prop := fun x y => ∃ S ∈ c, S.1 x y
      have hU_ext_S : ∀ S ∈ c, ExtendsOn X S.1 X U := by
        intro S hS
        refine ⟨subset_rfl, fun x _ y _ hxy => ⟨S, hS, hxy⟩,
          fun x hx y hy hxy => ⟨⟨S, hS, hxy.1⟩, ?_⟩⟩
        rintro ⟨S', hS', hS'yx⟩
        by_cases heq : S = S'
        · subst heq; exact hxy.2 hS'yx
        · rcases hc hS hS' heq with hSS' | hS'S
          · exact (hSS'.2.2 x hx y hy hxy).2 hS'yx
          · exact hxy.2 (hS'S.2.1 y hy x hx hS'yx)
      have hU_ext_R : ExtendsOn X R X U := extendsOn_trans S₀.2.2 (hU_ext_S S₀ hS₀)
      have hU_coh : IsKLinearCoherentSystem K X U := by
        rintro ⟨n, hn, f, g, hfX, hgX, coeff, hcoeff, hU, hdom, hor⟩
        let Ss : Fin n → Ext := fun i => (hU i).choose
        have hSs_c : ∀ i, Ss i ∈ c := fun i => (hU i).choose_spec.1
        have hSs_R : ∀ i, (Ss i).1 (f i) (g i) := fun i => (hU i).choose_spec.2
        obtain ⟨k, hk⟩ := exists_max_in_chain hc (fun x _ => hord_refl x) hord_trans hn Ss hSs_c
        apply (Ss k).2.1
        refine ⟨n, hn, f, g, hfX, hgX, coeff, hcoeff,
          fun i => (hk i).2.1 (f i) (hfX i) (g i) (hgX i) (hSs_R i), hdom, ?_⟩
        rcases hor with ⟨i₀, hi₀1, hi₀2⟩ | hwd
        · exact Or.inl ⟨i₀, (hk i₀).2.1 (f i₀) (hfX i₀) (g i₀) (hgX i₀) (hSs_R i₀),
            fun hrev => hi₀2 ⟨Ss k, hSs_c k, hrev⟩⟩
        · exact Or.inr hwd
      exact ⟨⟨U, hU_coh, hU_ext_R⟩, fun S hS => hU_ext_S S hS⟩)
      (fun h1 h2 => hord_trans _ _ _ h1 h2)
  have hM_comp : IsCompleteOn X M.1 := by
    intro f hf g hg
    by_contra hnot
    push Not at hnot
    obtain ⟨M', hM'_coh, hM'_ext, hM'_fg⟩ := theorem_5_2_core M.2.1 hnot.1 hnot.2
    have hset : X ∪ {f, g} = X := by
      ext x
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun hx => hx.elim id (fun h => h.elim (fun he => he ▸ hf) (fun he => he ▸ hg)), Or.inl⟩
    have hM'_coh' : IsKLinearCoherentSystem K X M' := hset ▸ hM'_coh
    have hM'_ext' : ExtendsOn X M.1 X M' := by
      have h := hM'_ext; rw [hset] at h; exact h
    let a : Ext := ⟨M', hM'_coh', extendsOn_trans M.2.2 hM'_ext'⟩
    have haM : ord a M := hM_max a hM'_ext'
    rcases hM'_fg with h1 | h2
    · exact hnot.1 (haM.2.1 f hf g hg h1)
    · exact hnot.2 (haM.2.1 g hg f hf h2)
  have hM_trans : IsTransitiveOn X M.1 := by
    intro f hf g hg k hk hfg hgk
    by_contra hnot
    have hkf : M.1 k f := (hM_comp f hf k hk).resolve_left hnot
    have hind := lemma_5_1 M.2.1 (n := 3) (by decide)
      ![f, g, k, f]
      (fun i => by fin_cases i <;> assumption)
      rfl
      (fun i => by fin_cases i <;> assumption)
    exact hnot (hind 2).2
  exact ⟨M.1, ⟨hM_comp, hM_trans⟩, M.2.1, M.2.2⟩

/-- **Corollary 5.4** (p. 841): Any `K`-linear coherent system `(X, ≿)` can be extended to a
weakly ordered `K`-linear coherent system `(Y, ≿')` for any `Y ⊇ X`. -/
theorem corollary_5_4 {K : Subfield ℝ} {X Y : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hcoh : IsKLinearCoherentSystem K X R) (hXY : X ⊆ Y) :
    ∃ R' : (Ω → ℝ) → (Ω → ℝ) → Prop,
      IsWeakOrderOn Y R' ∧
      IsKLinearCoherentSystem K Y R' ∧
      ExtendsOn X R Y R' := by
  let Rb : (Ω → ℝ) → (Ω → ℝ) → Prop := restrictRel X R
  have hRb_coh : IsKLinearCoherentSystem K Y Rb := by
    rintro ⟨n, hn, f, g, _, _, c, hc, hR, hdom, hor⟩
    apply isKLinearCoherentSystem_restrictRel.mpr hcoh
    exact ⟨n, hn, f, g, fun i => (hR i).1, fun i => (hR i).2.1, c, hc, hR, hdom, hor⟩
  obtain ⟨R', hwo, hcoh', hext'⟩ := theorem_5_3 hRb_coh
  refine ⟨R', hwo, hcoh', ?_⟩
  refine ⟨hXY, fun x hx y hy hxy => hext'.2.1 x (hXY hx) y (hXY hy) ⟨hx, hy, hxy⟩,
    fun x hx y hy hxy => hext'.2.2 x (hXY hx) y (hXY hy) ⟨⟨hx, hy, hxy.1⟩, fun h => hxy.2 h.2.2⟩⟩

/-- **Proposition 5.5** (p. 841): Constructive extension (without Zorn's Lemma) of a
`K`-linear coherent system `(X, ≿)` to a preordered `K`-linear coherent system `(X, ≿')`
via reflexive-transitive closure. -/
theorem proposition_5_5 {K : Subfield ℝ} {X : Set (Ω → ℝ)} {R : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hcoh : IsKLinearCoherentSystem K X R) :
    ∃ R' : (Ω → ℝ) → (Ω → ℝ) → Prop,
      IsPreorderOn X R' ∧
      IsKLinearCoherentSystem K X R' ∧
      ExtendsOn X R X R' := by
  let Rb : (Ω → ℝ) → (Ω → ℝ) → Prop := restrictRel X R
  let R' : (Ω → ℝ) → (Ω → ℝ) → Prop := Relation.ReflTransGen Rb
  have hcoh_b : IsKLinearCoherentSystem K X Rb := isKLinearCoherentSystem_restrictRel.mpr hcoh
  -- Extract a finite path of Rb-steps from R' x y
  have hpath : ∀ {x y : Ω → ℝ}, R' x y →
      ∃ (k : ℕ) (p : Fin (k + 1) → Ω → ℝ),
        p 0 = x ∧ p (Fin.last k) = y ∧ ∀ j : Fin k, Rb (p j.castSucc) (p j.succ) := by
    intro x y hxy
    induction hxy with
    | refl =>
      exact ⟨0, ![x], rfl, rfl, fun j => j.elim0⟩
    | @tail b c' _ hstep ih =>
      obtain ⟨k, p, hp0, hplast, hpsteps⟩ := ih
      refine ⟨k + 1, Fin.snoc p c', ?_, ?_, ?_⟩
      · simpa using hp0
      · simp
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
          rwa [hplast]
        · simp only [Fin.snoc_castSucc, Fin.succ_castSucc]
          exact hpsteps i
  -- Telescoping helper: ∑_{j < k} (p(j+1) - p(j)) = p(k) - p(0)
  have htele : ∀ (k : ℕ) (p : Fin (k + 1) → ℝ),
      (∑ j : Fin k, p j.succ) - (∑ j : Fin k, p j.castSucc) = p (Fin.last k) - p 0 := by
    intro k p
    have h1 := Fin.sum_univ_succ p
    have h2 := Fin.sum_univ_castSucc p
    linarith
  refine ⟨R', ⟨fun _ _ => Relation.ReflTransGen.refl,
    fun _ _ _ _ _ _ h1 h2 => Relation.ReflTransGen.trans h1 h2⟩, ?_, ?_⟩
  · -- Coherence of (X, R')
    rintro ⟨n, hn, f, g, hfX, hgX, c, hc, hR', hdom, hor⟩
    -- Build a list of weighted Rb-steps: (coeff, lhs, rhs)
    have hsteps_i : ∀ i : Fin n,
        ∃ (k : ℕ) (p : Fin (k + 1) → Ω → ℝ),
          p 0 = f i ∧ p (Fin.last k) = g i ∧ ∀ j : Fin k, Rb (p j.castSucc) (p j.succ) :=
      fun i => hpath (hR' i)
    let ks : Fin n → ℕ := fun i => (hsteps_i i).choose
    let ps : ∀ i : Fin n, Fin (ks i + 1) → Ω → ℝ := fun i => (hsteps_i i).choose_spec.choose
    have hps0 : ∀ i, ps i 0 = f i := fun i => (hsteps_i i).choose_spec.choose_spec.1
    have hpsL : ∀ i, ps i (Fin.last (ks i)) = g i := fun i => (hsteps_i i).choose_spec.choose_spec.2.1
    have hpsRb : ∀ i (j : Fin (ks i)), Rb (ps i j.castSucc) (ps i j.succ) :=
      fun i => (hsteps_i i).choose_spec.choose_spec.2.2
    let stepList : List (ℝ × (Ω → ℝ) × (Ω → ℝ)) :=
      (List.finRange n).flatMap fun i =>
        (List.finRange (ks i)).map fun j => (c i, ps i j.castSucc, ps i j.succ)
    have hstep_mem : ∀ t ∈ stepList,
        (t.1 ∈ K ∧ 0 < t.1) ∧ Rb t.2.1 t.2.2 := by
      intro t ht
      simp only [stepList, List.mem_flatMap, List.mem_map] at ht
      obtain ⟨i, _, j, _, rfl⟩ := ht
      exact ⟨hc i, hpsRb i j⟩
    have hstep_diff : ∀ ω,
        (stepList.map fun t => t.1 * t.2.2 ω).sum - (stepList.map fun t => t.1 * t.2.1 ω).sum =
        (∑ i : Fin n, c i * g i ω) - (∑ i : Fin n, c i * f i ω) := by
      intro ω
      have hL : (stepList.map fun t => t.1 * t.2.2 ω).sum =
          ∑ i : Fin n, c i * ∑ j : Fin (ks i), ps i j.succ ω := by
        simp only [stepList, List.map_flatMap, list_sum_flatMap]
        have hcongr : ∀ l : List (Fin n),
            (l.map fun i => (((List.finRange (ks i)).map fun j => (c i, ps i j.castSucc, ps i j.succ)).map
              fun t => t.1 * t.2.2 ω).sum).sum =
            (l.map fun i => c i * ∑ j : Fin (ks i), ps i j.succ ω).sum := by
          intro l; congr 1; refine List.map_congr_left fun i _ => ?_
          rw [List.map_map, Finset.mul_sum]
          simp [Finset.sum_eq_multiset_sum, Fin.univ_def]
          rfl
        rw [hcongr]
        simp [Finset.sum_eq_multiset_sum, Fin.univ_def]
      have hR_sum : (stepList.map fun t => t.1 * t.2.1 ω).sum =
          ∑ i : Fin n, c i * ∑ j : Fin (ks i), ps i j.castSucc ω := by
        simp only [stepList, List.map_flatMap, list_sum_flatMap]
        have hcongr : ∀ l : List (Fin n),
            (l.map fun i => (((List.finRange (ks i)).map fun j => (c i, ps i j.castSucc, ps i j.succ)).map
              fun t => t.1 * t.2.1 ω).sum).sum =
            (l.map fun i => c i * ∑ j : Fin (ks i), ps i j.castSucc ω).sum := by
          intro l; congr 1; refine List.map_congr_left fun i _ => ?_
          rw [List.map_map, Finset.mul_sum]
          simp [Finset.sum_eq_multiset_sum, Fin.univ_def]
          rfl
        rw [hcongr]
        simp [Finset.sum_eq_multiset_sum, Fin.univ_def]
      rw [hL, hR_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, htele (ks i) (fun j => ps i j ω), hps0 i, hpsL i, mul_sub]
    by_cases hlen : stepList.length = 0
    · -- No steps at all: ks i = 0 for all i, so f i = g i for all i
      have hfeq : ∀ i : Fin n, f i = g i := by
        intro i
        have hki : ks i = 0 := by
          by_contra hne
          have hpos : 0 < ks i := Nat.pos_of_ne_zero hne
          have hmem : (c i, ps i (⟨0, hpos⟩ : Fin (ks i)).castSucc, ps i (⟨0, hpos⟩ : Fin (ks i)).succ) ∈ stepList := by
            simp only [stepList, List.mem_flatMap, List.mem_map]
            exact ⟨i, List.mem_finRange i, ⟨0, hpos⟩, List.mem_finRange _, rfl⟩
          have : stepList ≠ [] := List.ne_nil_of_mem hmem
          exact this (List.eq_nil_of_length_eq_zero hlen)
        rw [← hps0 i, ← hpsL i]
        congr 1
        ext; simp [hki]
      rcases hor with ⟨i₀, hi₀⟩ | hwd
      · rw [hfeq i₀] at hi₀
        exact hi₀.2 Relation.ReflTransGen.refl
      · obtain ⟨ω₀, hω₀⟩ := hwd.2
        have heq : (∑ i : Fin n, c i * g i ω₀) = ∑ i : Fin n, c i * f i ω₀ :=
          Finset.sum_congr rfl fun i _ => by rw [hfeq i]
        linarith
    · have hlen_pos : 0 < stepList.length := Nat.pos_of_ne_zero hlen
      have hlist_dom : Dominates
          (fun ω => ∑ idx : Fin stepList.length, (stepList.get idx).1 * (stepList.get idx).2.2 ω)
          (fun ω => ∑ idx : Fin stepList.length, (stepList.get idx).1 * (stepList.get idx).2.1 ω) := by
        intro ω
        have h1 : (∑ idx : Fin stepList.length, (stepList.get idx).1 * (stepList.get idx).2.2 ω) =
            (stepList.map fun t => t.1 * t.2.2 ω).sum :=
          Fin.sum_univ_fun_getElem stepList (fun t => t.1 * t.2.2 ω)
        have h2 : (∑ idx : Fin stepList.length, (stepList.get idx).1 * (stepList.get idx).2.1 ω) =
            (stepList.map fun t => t.1 * t.2.1 ω).sum :=
          Fin.sum_univ_fun_getElem stepList (fun t => t.1 * t.2.1 ω)
        beta_reduce
        rw [h1, h2]
        have hdiff := hstep_diff ω
        have hω := hdom ω
        linarith
      apply hcoh_b
      refine ⟨stepList.length, hlen_pos,
        fun idx => (stepList.get idx).2.1,
        fun idx => (stepList.get idx).2.2,
        fun idx => (hstep_mem _ (List.get_mem _ _)).2.1,
        fun idx => (hstep_mem _ (List.get_mem _ _)).2.2.1,
        fun idx => (stepList.get idx).1,
        fun idx => (hstep_mem _ (List.get_mem _ _)).1,
        fun idx => (hstep_mem _ (List.get_mem _ _)).2,
        hlist_dom, ?_⟩
      rcases hor with ⟨i₀, hi₀⟩ | hwd
      · left
        -- Some step along ps i₀ must fail to be reversible in Rb, else R' (g i₀) (f i₀)
        have hex_irrev : ∃ j : Fin (ks i₀), ¬ Rb (ps i₀ j.succ) (ps i₀ j.castSucc) := by
          by_contra hall
          push Not at hall
          have hrev : ∀ m : ℕ, (hm : m ≤ ks i₀) → R' (ps i₀ ⟨m, Nat.lt_succ_of_le hm⟩) (ps i₀ 0) := by
            intro m
            induction m with
            | zero => intro _; exact Relation.ReflTransGen.refl
            | succ m ih =>
              intro hm
              have hlt : m < ks i₀ := Nat.lt_of_succ_le hm
              have hstep := hall ⟨m, hlt⟩
              exact Relation.ReflTransGen.head hstep (ih (Nat.le_of_lt hlt))
          have hgf' : R' (g i₀) (f i₀) := by
            rw [← hpsL i₀, ← hps0 i₀]
            exact hrev (ks i₀) le_rfl
          exact hi₀.2 hgf'
        obtain ⟨j₀, hj₀⟩ := hex_irrev
        have hmem : (c i₀, ps i₀ j₀.castSucc, ps i₀ j₀.succ) ∈ stepList := by
          simp only [stepList, List.mem_flatMap, List.mem_map]
          exact ⟨i₀, List.mem_finRange i₀, j₀, List.mem_finRange j₀, rfl⟩
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
        refine ⟨idx, ?_, ?_⟩
        · beta_reduce; rw [hidx]; exact hpsRb i₀ j₀
        · beta_reduce; rw [hidx]; exact hj₀
      · right
        obtain ⟨ω₀, hω₀⟩ := hwd.2
        refine ⟨hlist_dom, ⟨ω₀, ?_⟩⟩
        have h1 : (∑ idx : Fin stepList.length, (stepList.get idx).1 * (stepList.get idx).2.2 ω₀) =
            (stepList.map fun t => t.1 * t.2.2 ω₀).sum :=
          Fin.sum_univ_fun_getElem stepList (fun t => t.1 * t.2.2 ω₀)
        have h2 : (∑ idx : Fin stepList.length, (stepList.get idx).1 * (stepList.get idx).2.1 ω₀) =
            (stepList.map fun t => t.1 * t.2.1 ω₀).sum :=
          Fin.sum_univ_fun_getElem stepList (fun t => t.1 * t.2.1 ω₀)
        beta_reduce
        rw [h1, h2]
        have hdiff := hstep_diff ω₀
        linarith
  · -- ExtendsOn X R X R'
    refine ⟨subset_rfl, fun x hx y hy hxy => Relation.ReflTransGen.single ⟨hx, hy, hxy⟩,
      fun x hx y hy hxy => ⟨Relation.ReflTransGen.single ⟨hx, hy, hxy.1⟩, ?_⟩⟩
    intro hyx
    obtain ⟨k, p, hp0, hpk, hpsteps⟩ := hpath hyx
    by_cases hk0 : k = 0
    · subst hk0
      have heq : x = y := hpk.symm.trans hp0
      subst heq
      exact hxy.2 hxy.1
    · -- Form cycle x ≿ y = p 0 ≿ p 1 ≿ ... ≿ p k = x of length k + 1
      let cyc : Fin ((k + 1) + 1) → Ω → ℝ := Fin.cons x p
      have hcycX : ∀ i : Fin ((k + 1) + 1), cyc i ∈ X := fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [cyc] using hx
        · refine Fin.lastCases ?_ (fun m => ?_) j
          · simpa [cyc, hpk] using hx
          · simpa [cyc] using (hpsteps m).1
      have hcyc_eq : cyc (Fin.last (k + 1)) = cyc 0 := by
        simp [cyc, hpk]
      have hcyc_R : ∀ i : Fin (k + 1), Rb (cyc i.castSucc) (cyc i.succ) := fun i =>
        Fin.cases (by simpa [cyc, hp0] using ⟨hx, hy, hxy.1⟩) (fun j => by simpa [cyc] using hpsteps j) i
      have hind := lemma_5_1 hcoh_b (Nat.succ_pos k) cyc hcycX hcyc_eq hcyc_R 0
      have hyx_Rb : Rb y x := by simpa [cyc, hp0] using hind.2
      exact hxy.2 hyx_Rb.2.2

end FundamentalTheorem

end ComparativeExpectations
