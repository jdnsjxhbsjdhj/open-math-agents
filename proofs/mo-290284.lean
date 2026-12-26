import OMAStatements.S_mo_290284

open OMA.S_mo_290284
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_290284.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    constructor <;> omega
  · intro d k hk
    have product : (1 + C d * X) * chernThreefoldPoly d =
        1 + 5 * X + 10 * X ^ 2 + 10 * X ^ 3 +
          C (d * c3Threefold d) * X ^ 4 := by
      simp only [chernThreefoldPoly, c3Threefold, map_add, map_sub, map_mul, map_pow,
        map_ofNat]
      ring
    have power : (1 + X : Polynomial ℤ) ^ 5 =
        1 + 5 * X + 10 * X ^ 2 + 10 * X ^ 3 + 5 * X ^ 4 + X ^ 5 := by
      ring
    have high : (C (d * c3Threefold d) * X ^ 4).coeff k = 0 := by
      rw [coeff_C_mul, coeff_X_pow]
      simp [show k ≠ 4 by omega, show 4 ≠ k by omega]
    rw [product, power]
    simp only [coeff_add, high, add_zero]
    interval_cases k <;>
      norm_num [coeff_add, coeff_one, coeff_X, coeff_X_pow, coeff_C_mul,
        show (5 : Polynomial ℤ) = C 5 by norm_num,
        show (10 : Polynomial ℤ) = C 10 by norm_num]
  · norm_num [chiThreefold, c3Threefold]
  · norm_num [chiThreefold, c3Threefold]
