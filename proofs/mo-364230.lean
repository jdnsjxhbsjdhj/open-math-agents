import OMAStatements.S_mo_364230
import Mathlib

open LaurentPolynomial OMA.S_mo_364230

namespace OMA_Helpers

lemma T_dual (b : ℤ) : (T b : KTate) * dual (T b) = 1 := by
  have : dual (T b) = T (-b) := LaurentPolynomial.invert_T b
  rw [this, ← T_add, add_neg_cancel, T_zero]

lemma count_T (q : ℚˣ) (n : ℤ) : count q (T n) = (q : ℚ) ^ n := by
  simp [count]

lemma T_inj {a b : ℤ} (h : (T a : KTate) = T b) : a = b := by
  have h1 := congrArg (count (Units.mk0 2 two_ne_zero)) h
  rw [count_T, count_T, Units.val_mk0] at h1
  exact (zpow_right_inj₀ (by norm_num) (by norm_num)).mp h1

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_364230.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    ext n : 1
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
    cases n with
    | zero => simp [Zmot]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp only [Zmot, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      rw [← T_add, if_neg (Nat.succ_ne_zero n), sub_eq_zero]
      congr 1
      push_cast
      ring
  · intro a α
    constructor
    · intro h
      have h1 : T a * α = 1 := (sub_eq_zero.mp h).symm
      calc α = T (-a) * (T a * α) := by
            rw [← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]
        _ = T (-a) := by rw [h1, mul_one]
    · rintro rfl
      rw [← T_add, add_neg_cancel, T_zero, sub_self]
  · intro b i
    rw [T_dual, ← T_zero]
    exact ⟨fun h => (T_inj h).symm, fun h => by rw [h]⟩
  · intro q b
    rw [T_dual, map_one]
  · intro q hq b i
    have h0 : (q : ℚ) ≠ 0 := q.ne_zero
    rw [count_T, count_T, ← zpow_add₀ h0, zpow_right_inj₀ (by linarith) (ne_of_gt hq)]
    omega
  · rintro ⟨⟨x, y⟩, h⟩
    have h2 := congrArg Prod.snd h
    simp at h2
    nlinarith [sq_nonneg (2 * y + 1)]
