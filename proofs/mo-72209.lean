import OMAStatements.S_mo_72209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72209.main := by
  exact ⟨fun R _ q r α β T h ↦ by linear_combination T ^ 2 * (1 - q * T) * (1 - r * T) * h,
    fun K _ q r α β T h hqr hT ↦ by field_simp [mul_ne_zero_iff.1 hqr]; rw [← h]; ring,
    fun a b c d n r m ↦ ⟨by ring, fun h ↦ by
      linear_combination (4 * n * m - r ^ 2) * sq_eq_one_iff.2 h⟩,
    fun k c n r m h ↦ by simp [h], fun n r m _ _ ↦ by nlinarith⟩
