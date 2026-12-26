import OMAReductions.R_oeis_a011754_R1

-- Reduction oeis-a011754.R1.H2.R2 of step oeis-a011754.R1.H2
-- Credit: @erubboli

namespace OMA.R_oeis_a011754_R1_H2_R2

open Filter Topology Finset

/-- Cesàro convergence of the densities, giving every exponent equal weight. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ ↦ (∑ n ∈ range N,
    (OMA.S_oeis_a011754.a n : ℝ) / (Nat.digits 2 (3 ^ n)).length) / N) atTop (𝓝 (1 / 2))

/-- Small mean oscillation relative to the left endpoint on some forward window.
The length may depend on n but must be at least a fixed fraction of n for each ε.
There is no prescribed limiting density in this condition. -/
def H2 : Prop :=
  let d (n : ℕ) := (OMA.S_oeis_a011754.a n : ℝ) / (Nat.digits 2 (3 ^ n)).length
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
    0 < m ∧ (n : ℝ) ≤ K * m ∧ (∑ j ∈ range m, |d (n + j) - d n|) ≤ ε * m

/-- Subtract the two prefix estimates. The lower bound on window length keeps
both errors small after division by the length of the window. -/
lemma of_mean_oscillation (f : ℕ → ℝ) (a : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦ (∑ i ∈ range N, f i) / (N : ℝ)) atTop (𝓝 a))
    (hosc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
      0 < m ∧ (n : ℝ) ≤ K * m ∧ (∑ j ∈ range m, |f (n + j) - f n|) ≤ ε * m) :
    Tendsto f atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨K, hK, hwin⟩ := hosc (ε / 2) (half_pos he)
  obtain ⟨δ, hd, hsmall⟩ := exists_pos_mul_lt (half_pos he) (2 * K + 1)
  let S (N : ℕ) := ∑ i ∈ range N, f i
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hmean δ hd)
  have pref (r : ℕ) (hr : N ≤ r) (hp : 0 < r) : |S r - a * r| < δ * r := by
    have h : dist (S r / (r : ℝ)) a < δ := hN r hr
    have hpos : (0 : ℝ) < r := by exact_mod_cast hp
    rw [Real.dist_eq, div_sub' hpos.ne', abs_div, abs_of_pos hpos,
      div_lt_iff₀ hpos] at h
    simpa [mul_comm] using h
  filter_upwards [hwin, eventually_ge_atTop N, eventually_gt_atTop 0] with n hw hn hn0
  obtain ⟨m, hm, hsize, hosc'⟩ := hw
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hleft := pref n hn hn0
  have hright := pref (n + m) (by omega) (by omega)
  rw [Nat.cast_add] at hright
  have hdiff : |S (n + m) - S n - m * f n| ≤ ε / 2 * m := by
    have hs := (Finset.abs_sum_le_sum_abs (fun j ↦ f (n + j) - f n) (range m)).trans hosc'
    simpa only [S, sum_range_add, add_sub_cancel_left, sum_sub_distrib, sum_const,
      card_range, nsmul_eq_mul] using hs
  have hbudget : δ * ((n : ℝ) + m) + δ * n + ε / 2 * m < ε * m := by
    linarith [mul_le_mul_of_nonneg_left hsize hd.le, mul_lt_mul_of_pos_right hsmall hp]
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at hleft hright
  rw [abs_le] at hdiff
  constructor
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith

theorem main : H1 → H2 → OMA.R_oeis_a011754_R1.H2 := by
  exact of_mean_oscillation (fun n ↦
    (OMA.S_oeis_a011754.a n : ℝ) / (Nat.digits 2 (3 ^ n)).length) (1 / 2)

end OMA.R_oeis_a011754_R1_H2_R2
