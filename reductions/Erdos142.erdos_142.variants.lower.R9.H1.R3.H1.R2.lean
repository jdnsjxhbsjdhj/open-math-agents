import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R2

open Erdos142 Filter

/-- Splitting an extremal set into two intervals of equal length. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ M : ℕ, r k (2 * M) ≤ 2 * r k M

/-- At consecutive squaring scales, either the new density is already
small or it drops by a factor strictly greater than two. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    let density := fun j : ℕ => (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j
    ∃ q : ℝ, 0 < q ∧ q < 1 / 2 ∧
    ∀ᶠ n : ℕ in atTop, density (2 ^ (n + 1)) ≤ q ^ (n + 1) ∨
      density (2 ^ (n + 1)) ≤ q * density (2 ^ n)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3.H1 := by
  intro split drop k hk
  let density := fun j : ℕ => (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j
  have pos (j : ℕ) : 0 ≤ density j := by dsimp [density]; positivity
  have anti : Antitone (density) := by
    apply antitone_nat_of_succ_le
    intro j
    have hr : (r k (2 ^ (j + 1)) : ℝ) ≤ 2 * (r k (2 ^ j) : ℝ) := by
      rw [pow_succ, mul_comm]
      exact_mod_cast split k hk (2 ^ j)
    dsimp [density]
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ (2 : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (2 : ℝ) ^ j by positivity)]
  change Summable density
  apply (summable_condensed_iff_of_nonneg pos (fun _ _ _ h => anti h)).mp
  obtain ⟨q, hq, hhalf, hd⟩ := drop k hk
  -- The maximum continues to contract even when the smallness alternative holds.
  let b := fun n : ℕ => max (q ^ n) (density (2 ^ n))
  have bp (n : ℕ) : 0 ≤ b n := le_trans (pos _) (le_max_right _ _)
  have hs : Summable (fun n : ℕ => (2 : ℝ) ^ n * b n) := by
    apply summable_of_ratio_norm_eventually_le (r := 2 * q) (by linarith)
    filter_upwards [hd] with n hn
    have hpow : q ^ (n + 1) ≤ q * b n := by
      rw [pow_succ', mul_le_mul_iff_right₀ hq]
      exact le_max_left _ _
    have hb : b (n + 1) ≤ q * b n := by
      refine max_le hpow ?_
      rcases hn with h | h
      · exact h.trans hpow
      · exact h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hq.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by positivity) (bp _)),
      abs_of_nonneg (mul_nonneg (by positivity) (bp _))]
    calc
      _ ≤ (2 : ℝ) ^ (n + 1) * (q * b n) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by rw [pow_succ]; ring
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (pos _))
    (fun n => mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hs

end OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R2
