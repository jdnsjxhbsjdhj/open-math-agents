import OMAStatements.S_mo_423538
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_423538.main := by
  intro K _ i x y hi hy hy0 hx0
  have h4 : y ^ 4 = (1 - x ^ 4) ^ 2 := by rw [← hy]; ring
  have hi2 : (1 + i) ^ 2 = 2 * i := by linear_combination hi
  have hi4 : (1 + i) ^ 4 = -4 := by
    linear_combination ((1 + i) ^ 2 + 2 * i) * hi2 + 4 * hi
  have hq : ((1 + i) * x / y) ^ 4 = -4 * x ^ 4 / y ^ 4 := by
    rw [div_pow, mul_pow, hi4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hy + x ^ 4 * (i ^ 2 - 1) * hi
  · rw [hq]
    field_simp
    linear_combination -h4
  · field_simp
    linear_combination x * hi2
  · rw [hq]
    field_simp
    linear_combination h4
  · have h5 : (2 * x * y / (1 + x ^ 4)) ^ 4
        = 16 * x ^ 4 * (1 - x ^ 4) ^ 2 / (1 + x ^ 4) ^ 4 := by
      rw [div_pow, ← h4]; ring
    rw [h5]
    field_simp
    ring
