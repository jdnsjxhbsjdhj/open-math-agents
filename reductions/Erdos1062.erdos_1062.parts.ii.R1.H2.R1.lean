import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1

/-!
For a fixed cutoff d, every divisibility edge left in (n/d,n] has
multiplier less than d. Thus the truncated problem only couples numbers
with the same prime factors (with multiplicities) above d. Its limiting
density gives a closed interval of width 1/d for the full density.
-/

namespace OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1

open Filter Erdos1062
open scoped Topology Classical

/-- Existence of densities for the bounded-multiplier problems. -/
def H1 : Prop :=
  let topCount (d n : ℕ) : ℕ :=
    Nat.findGreatest (fun k => ∃ A ⊆ Set.Ioc (n / d) n, ForkFree A ∧ A.ncard = k) n
  let density (d k : ℕ) : ℝ :=
    (topCount d (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)
  ∀ d : ℕ, 0 < d → ∃ c : ℝ, Tendsto (density d) atTop (𝓝 c)

/-- Each rational can be excluded by a single cutoff. -/
def H2 : Prop :=
  let topCount (d n : ℕ) : ℕ :=
    Nat.findGreatest (fun k => ∃ A ⊆ Set.Ioc (n / d) n, ForkFree A ∧ A.ncard = k) n
  let density (d k : ℕ) : ℝ :=
    (topCount d (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)
  ∀ q : ℚ, ∃ d : ℕ, 0 < d ∧ ∀ c : ℝ, Tendsto (density d) atTop (𝓝 c) →
    (q : ℝ) < c ∨ c + 1 / (d : ℝ) < q

lemma bounds (d n : ℕ) :
  let topCount (d n : ℕ) : ℕ :=
    Nat.findGreatest (fun k => ∃ A ⊆ Set.Ioc (n / d) n, ForkFree A ∧ A.ncard = k) n
  topCount d n ≤ f n ∧ f n ≤ topCount d n + n / d := by
  intro topCount
  constructor
  · unfold topCount
    obtain ⟨A, hA, hf, he⟩ := Nat.findGreatest_spec (P := fun k =>
      ∃ A ⊆ Set.Ioc (n / d) n, ForkFree A ∧ A.ncard = k) (Nat.zero_le n)
      ⟨∅, Set.empty_subset _, by simp [ForkFree], by simp⟩
    refine Nat.le_findGreatest (Nat.findGreatest_le _) ⟨A, ?_, hf, he⟩
    intro a ha
    obtain ⟨hl, hu⟩ := hA ha
    exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hl), hu⟩
  · obtain ⟨A, hA, hf, he⟩ := Nat.findGreatest_spec (P := fun k =>
      ∃ A ⊆ Set.Icc 1 n, ForkFree A ∧ A.ncard = k) (Nat.zero_le n)
      ⟨∅, Set.empty_subset _, by simp [ForkFree], by simp⟩
    let B := A ∩ Set.Ioc (n / d) n
    have hb : B.ncard ≤ n := by
      simpa using Set.ncard_le_ncard (show B ⊆ Set.Icc 1 n from
        fun _ hx => hA hx.1) (Set.finite_Icc _ _)
    have ht : B.ncard ≤ topCount d n := by
      refine Nat.le_findGreatest hb ⟨B, Set.inter_subset_right, ?_, rfl⟩
      intro a ha
      intro b h c g
      exact hf a ha.1 (x := b) ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩ (y := c) ⟨⟨g.1.1.1, g.1.2⟩, g.2⟩
    have hs : A ⊆ B ∪ Set.Icc 1 (n / d) := by
      intro a ha
      rcases le_or_gt a (n / d) with h | h
      · exact Or.inr ⟨(hA ha).1, h⟩
      · exact Or.inl ⟨ha, h, (hA ha).2⟩
    change A.ncard = f n at he
    rw [← he]
    exact (Set.ncard_le_ncard hs (((Set.finite_Ioc _ _).subset
      (show B ⊆ Set.Ioc (n / d) n from Set.inter_subset_right)).union
        (Set.finite_Icc _ _))).trans ((Set.ncard_union_le _ _).trans
          (Nat.add_le_add ht (by simp)))

lemma sandwich (d k : ℕ) (_hd : 0 < d) (hk : 0 < k) :
  let topCount (d n : ℕ) : ℕ :=
    Nat.findGreatest (fun k => ∃ A ⊆ Set.Ioc (n / d) n, ForkFree A ∧ A.ncard = k) n
  let density (d k : ℕ) : ℝ :=
    (topCount d (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)
  let full (k : ℕ) : ℝ := (f (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)
  density d k ≤ full k ∧ full k ≤ density d k + 1 / (d : ℝ) := by
  intro topCount density full
  unfold density full
  generalize hn : k ^ 2 = n
  have hp : 0 < (n : ℝ) := by rw [← hn]; positivity
  obtain ⟨hl, hu⟩ := bounds d n
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hl) hp.le
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', one_div_mul_eq_div]
  exact le_trans (show (f n : ℝ) ≤ topCount d n + (↑(n / d : ℕ) : ℝ) by
    exact_mod_cast hu) (add_le_add le_rfl Nat.cast_div_le)

theorem main : H1 → H2 → OMA.R_Erdos1062_erdos_1062_parts_ii_R1.H2 := by
  intro h1 h2
  let topCount (d n : ℕ) : ℕ :=
    Nat.findGreatest (fun k => ∃ A ⊆ Set.Ioc (n / d) n, ForkFree A ∧ A.ncard = k) n
  let density (d k : ℕ) : ℝ :=
    (topCount d (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)
  let full (k : ℕ) : ℝ := (f (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)
  change ∀ d : ℕ, 0 < d → ∃ c : ℝ, Tendsto (density d) atTop (𝓝 c) at h1
  have hc : CauchySeq full := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    let d := m + 1
    have hd : 0 < d := Nat.succ_pos _
    have he : 1 / (d : ℝ) < ε / 2 := by simpa [d] using hm
    obtain ⟨c, ht⟩ := h1 d hd
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N + 1, ?_⟩
    intro i hi j hj
    obtain ⟨ai, bi⟩ := sandwich d i hd (by omega)
    obtain ⟨aj, bj⟩ := sandwich d j hd (by omega)
    have h := hN i (by omega) j (by omega)
    rw [Real.dist_eq, abs_lt] at h ⊢
    constructor <;> linarith
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨l, hl, ?_⟩
  rintro ⟨q, rfl⟩
  obtain ⟨d, hd, hq⟩ := h2 q
  obtain ⟨c, ht⟩ := h1 d hd
  rcases hq c ht with h | h
  · apply h.not_ge
    exact le_of_tendsto_of_tendsto ht hl (by
      filter_upwards [eventually_gt_atTop 0] with k hk using (sandwich d k hd hk).1)
  · apply h.not_ge
    exact le_of_tendsto_of_tendsto hl (ht.add tendsto_const_nhds) (by
      filter_upwards [eventually_gt_atTop 0] with k hk using (sandwich d k hd hk).2)

end OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1
