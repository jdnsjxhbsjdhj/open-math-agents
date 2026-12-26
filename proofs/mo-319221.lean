import OMAStatements.S_mo_319221
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319221.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ F V p hFV hVF
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sq, add_mul, hVF]; abel
    · rw [sq, mul_add, hFV]; abel
    · rw [sq, add_mul, hFV]; abel
    · rw [mul_add, add_mul, hFV, hVF]
  · intro R _ F V p hFV
    rw [← hFV, map_add, map_mul]
    ring
  · intro K _ α t p hp hroot
    have hα : α ≠ 0 := by
      intro h0; rw [h0] at hroot; simp at hroot; exact hp hroot
    refine ⟨hα, ?_, fun m ↦ ?_⟩
    · field_simp [hα]; linear_combination hroot
    · have h2 : α ^ 2 = t * α - p := by linear_combination hroot
      calc α ^ (m + 2) = α ^ m * α ^ 2 := by rw [pow_add]
        _ = α ^ m * (t * α - p) := by rw [h2]
        _ = t * α ^ (m + 1) - p * α ^ m := by rw [pow_succ]; ring
