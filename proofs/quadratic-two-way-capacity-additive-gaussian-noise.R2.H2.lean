import OMAReductions.R_quadratic_two_way_capacity_additive_gaussian_noise_R2
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Credit: @manolosake
Bound a Hamming ball of radius q in 8q letters of alphabet size 4^k.
At k = 1 the per-group factor is 21*(8/7)^8 < 62. Increasing k by one
multiplies the number of nonzero letters by at most five, whereas the
syndrome count increases by a factor of 64 per group.
-/

private lemma alphabet_bound (k : ℕ) (hk : 0 < k) :
    7 * ((4 : ℝ)^k - 1) * (8/7)^8 ≤ (31/32) * 64^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      norm_num
    have four : (4 : ℝ) ≤ 4^k := by
      simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num)
        (show 1 ≤ k by omega)
    have grows : (4 : ℝ)^(k+1)-1 ≤ 5 * (4^k-1) := by
      rw [pow_succ]
      linarith
    calc
      _ ≤ 7 * (5 * ((4 : ℝ)^k-1)) * (8/7)^8 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left grows (by norm_num))
          (by norm_num)
      _ = 5 * (7 * ((4 : ℝ)^k-1) * (8/7)^8) := by ring
      _ ≤ 5 * (31/32 * (64 : ℝ)^k) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
      _ ≤ _ := by
        rw [pow_succ]
        linarith only [show (0 : ℝ) ≤ 64^k by positivity]

theorem OMA.solution : OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R2.H2 := by
  intro k q hk
  let B : ℝ := 7 * (4^k - 1)
  have four : (4 : ℝ) ≤ 4^k := by
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hk
  have b1 : 1 ≤ B := by unfold B; linarith
  have bp : 0 ≤ B := le_trans (by norm_num) b1
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ i ∈ Finset.range (q+1),
        B^q * ((1/7 : ℝ)^i * 1^(8*q-i) * ((8*q).choose i : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have le : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc
        _ = B^i * ((1/7 : ℝ)^i * 1^(8*q-i) * ((8*q).choose i : ℝ)) := by
          rw [one_pow, mul_one, ← mul_assoc, ← mul_pow, show B * (1/7) = 4^k - 1 by
            unfold B; ring]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b1 le) (by positivity)
    _ ≤ ∑ i ∈ Finset.range (8*q+1),
        B^q * ((1/7 : ℝ)^i * 1^(8*q-i) * ((8*q).choose i : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intro i _ _
      positivity
    _ = (B * (8/7 : ℝ)^8)^q := by
      rw [← Finset.mul_sum, ← add_pow, mul_pow B ((8/7 : ℝ)^8) q, ← pow_mul,
        show (1/7 : ℝ) + 1 = 8/7 by norm_num]
    _ ≤ (31/32 * (64 : ℝ)^k)^q :=
      pow_le_pow_left₀ (by positivity) (alphabet_bound k hk) q
    _ = _ := by rw [mul_pow]
