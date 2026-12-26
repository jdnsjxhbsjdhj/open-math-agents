import OMAStatements.S_mo_449823

open OMA.S_mo_449823
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_449823.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β
    rw [← (one_add_one_eq_two : (1 : PowerSeries ℤ) + 1 = 2)]
    simp only [add_mul, sub_mul, one_mul, pow_two, mul_assoc]
    have hX (n : ℕ) : coeff (n + 1 + 1) (X : PowerSeries ℤ) = 0 := by
      rw [coeff_X, if_neg (by omega)]
    apply PowerSeries.ext
    intro n
    rcases n with _ | _ | n <;>
      simp only [map_add (coeff (R := ℤ) _), map_sub (coeff (R := ℤ) _), coeff_C_mul, coeff_zero_X_mul, coeff_succ_X_mul,
        coeff_one, coeff_mk, coeff_C, hX, powSum] <;> norm_num [pow_succ] <;> ring
  · intro q α β
    dsimp only
    constructor <;> ring
  · have h1 : ellCount 1 = 4 := by decide
    have h2 : ellCount 2 = 2 := by decide
    refine ⟨by decide, by decide, h1, h2, ?_, ?_, ?_, ?_⟩
    · rw [h1, h2]
      decide
    · rw [h1, h2]
      intro h
      have hc := congrArg (fun p : Polynomial ℤ => p.coeff 1) h
      norm_num [frobPoly, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
    · rw [h1]
      decide
    · rw [h2]
      decide
