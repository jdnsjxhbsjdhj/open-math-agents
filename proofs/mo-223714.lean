import OMAStatements.S_mo_223714
import Mathlib

/-!
The abc triple 2 + 3^10 * 109 = 23^5 has radical 2 * 3 * 109 * 23 = 15042 and quality
log(23^5) / log(15042) between 1.6299 and 1.63, certified by comparing integer powers
15042^16299 <= (23^5)^10000 and (23^5)^100 < 15042^163. Shorter version of the merged proof: the
radical comes from Mathlib's `Nat.primeFactorsList_ofNat` simproc.
-/

open OMA.S_mo_223714 in
theorem OMA.solution : type_of% @OMA.S_mo_223714.main := by
  have r : rad (2 * (3 ^ 10 * 109) * 23 ^ 5) = 15042 := by
    simp only [rad, Nat.primeFactors, Nat.reduceMul, Nat.reducePow, Nat.primeFactorsList_ofNat]; decide +kernel
  have hr : (0 : ℝ) < Real.log (15042 : ℝ) := Real.log_pos (by norm_num)
  have l1 : Real.log (((15042 : ℕ) : ℝ) ^ 16299) ≤ Real.log ((((23 : ℕ) ^ 5 : ℕ) : ℝ) ^ 10000) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by decide +kernel : 15042 ^ 16299 ≤ (23 ^ 5) ^ 10000))
  have l2 : Real.log ((((23 : ℕ) ^ 5 : ℕ) : ℝ) ^ 100) < Real.log (((15042 : ℕ) : ℝ) ^ 163) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast (by decide +kernel : (23 ^ 5) ^ 100 < 15042 ^ 163))
  rw [Real.log_pow, Real.log_pow] at l1 l2
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> rw [r] <;> push_cast at l1 l2 ⊢ <;>
    norm_num at l1 l2 ⊢
  · rw [le_div_iff₀ hr]; linarith
  · rw [div_lt_iff₀ hr]; linarith
