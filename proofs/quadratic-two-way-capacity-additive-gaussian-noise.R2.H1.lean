import OMAReductions.R_quadratic_two_way_capacity_additive_gaussian_noise_R2
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Credit: @manolosake
A uniform binomial tail bound with explicit constants. The tilt 9/7 is
the likelihood tilt taking error probability 1/10 to 1/8. The upper bound
also covers lower input error probabilities and zero repetitions.
-/

theorem OMA.solution : OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R2.H1 := by
  intro q p hp hp'
  let a : ℝ := 9/7
  have a1 : 1 ≤ a := by norm_num [a]
  have apos : 0 < a := by norm_num [a]
  have hgood : 0 ≤ 1-p := by linarith
  have hbase : (a*p + (1-p))^8 ≤ (49/50) * a := by
    calc
      _ ≤ (36/35 : ℝ)^8 := by
        apply pow_le_pow_left₀ (by positivity)
        unfold a
        linarith
      _ ≤ _ := by norm_num [a]
  apply le_of_mul_le_mul_left _ (pow_pos apos q)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (8*q+1),
        (a*p)^i * (1-p)^(8*q-i) * ((8*q).choose i : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro i _
      by_cases hi : q < i
      · rw [if_pos hi, mul_pow]
        calc
          _ ≤ a^i * (p^i * (1-p)^(8*q-i) * ((8*q).choose i : ℝ)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a1 hi.le) (by positivity)
          _ = _ := by ring
      · rw [if_neg hi, mul_zero]
        positivity
    _ = ((a*p+(1-p))^8)^q := by rw [← add_pow, pow_mul]
    _ ≤ ((49/50)*a)^q := pow_le_pow_left₀ (by positivity) hbase q
    _ = _ := by rw [mul_pow, mul_comm]
