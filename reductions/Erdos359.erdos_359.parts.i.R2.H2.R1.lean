import OMAReductions.R_Erdos359_erdos_359_parts_i_R2

/-!
For each prefix use one scale, log k / log log k, for all k successive gaps.
This lets the sum telescope exactly. At a fixed positive cutoff M the empirical
mean loses at most the empirical second moment divided by M, since
`x - min x M ≤ x^2 / M`. Thus we may choose M before taking k large.
-/

namespace OMA.R_Erdos359_erdos_359_parts_i_R2_H2_R1

open Filter Asymptotics
open scoped Topology

/-- The initial term is negligible on the conjectured scale. -/
def H1 : Prop :=
  Tendsto (fun k : ℕ ↦ 1 / (k * Real.log k / Real.log (Real.log k))) atTop (𝓝 0)

/-- Bounded observations of gaps, normalized by the common scale at k.
Only fixed cutoffs are tested, with no prescribed limiting gap law. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop, ∀ᶠ k : ℕ in atTop,
      let g := fun j : ℕ ↦ ((A (j+1) : ℝ) - A j) / (Real.log k / Real.log (Real.log k))
      |(∑ j ∈ Finset.range k, min (g j) M) / k - 1| < ε

/-- A uniform bound on the empirical second moment controls rare long gaps. -/
def H3 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      let g := fun j : ℕ ↦ ((A (j+1) : ℝ) - A j) / (Real.log k / Real.log (Real.log k))
      (∑ j ∈ Finset.range k, (g j)^2) / k ≤ C

lemma initial : H1 := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_const_nhds.div_atTop
  simp_rw [mul_div_assoc]
  apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_gt_atTop 1)] with k hk
  change 1 < Real.log k at hk
  exact le_mul_of_one_le_right (by positivity)
    ((le_div_iff₀ (Real.log_pos hk)).2 (by linarith [Real.log_le_sub_one_of_pos (show 0 < Real.log k by linarith)]))

theorem main : H1 → H2 → H3 → OMA.R_Erdos359_erdos_359_parts_i_R2.H2 := by
  intro hi hb hs A ha
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp : ∀ᶠ k : ℕ in atTop, 0 < k * Real.log k / Real.log (Real.log k) := by
    filter_upwards [hl.eventually (eventually_gt_atTop 1), eventually_gt_atTop 0] with k hk hk'
    change 1 < Real.log k at hk
    exact div_pos (mul_pos (by positivity) (by linarith)) (Real.log_pos hk)
  apply (isEquivalent_iff_tendsto_one (hp.mono fun k hk ↦ hk.ne')).2
  obtain ⟨C,hC⟩ := hs A ha
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨M, hM, hm, hbig⟩ := ((hb A ha (ε/3) (by positivity)).and
    ((eventually_gt_atTop 0).and (eventually_gt_atTop (C / (ε/3))))).exists
  filter_upwards [hM, hC, Metric.tendsto_nhds.mp hi (ε/3) (by positivity)] with k hb' hs' hi'
  let g := fun j : ℕ ↦ ((A (j+1) : ℝ) - A j) / (Real.log k / Real.log (Real.log k))
  change |(∑ j ∈ Finset.range k, min (g j) M) / k - 1| < ε/3 at hb'
  change (∑ j ∈ Finset.range k, (g j)^2) / k ≤ C at hs'
  have lo : (∑ j ∈ Finset.range k, min (g j) M) / k ≤ (∑ j ∈ Finset.range k, g j) / k :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ min_le_left _ _) (by positivity)
  have up : (∑ j ∈ Finset.range k, (g j - min (g j) M)) / k ≤ C / M := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hs' hm.le)
    rw [div_right_comm _ (k : ℝ) M]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    rw [le_div_iff₀ hm]
    rcases le_total (g j) M with h | h
    · rw [min_eq_left h, sub_self, zero_mul]
      exact sq_nonneg _
    · rw [min_eq_right h]
      nlinarith only [sq_nonneg (g j - M), mul_nonneg hm.le (hm.le.trans h)]
  rw [Finset.sum_sub_distrib, sub_div] at up
  have eq : (∑ j ∈ Finset.range k, g j) / k =
      (A k : ℝ) / (k * Real.log k / Real.log (Real.log k)) -
      1 / (k * Real.log k / Real.log (Real.log k)) := by
    unfold g
    rw [← Finset.sum_div, Finset.sum_range_sub (fun j ↦ (A j : ℝ)), ha.1,
      Nat.cast_one, div_right_comm _ _ (k : ℝ), div_div, ← mul_div_assoc, sub_div]
  rw [Real.dist_eq, sub_zero] at hi'
  rw [Real.dist_eq, Pi.div_apply]
  have small := (div_lt_iff₀ hm).2 (show C < ε/3*M by
    linarith [(div_lt_iff₀ (show 0 < ε/3 by positivity)).1 hbig])
  rw [abs_lt] at hb' hi' ⊢
  constructor <;> linarith

end OMA.R_Erdos359_erdos_359_parts_i_R2_H2_R1
