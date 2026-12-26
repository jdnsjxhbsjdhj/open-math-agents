import OMAStatements.S_mo_351199

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_351199.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ a₁ a₂ a₃ a₄ a₆ x y
    have h₂ : (2 : R) = 0 := by
      exact_mod_cast (CharP.cast_eq_zero R 2)
    have h₃ : (3 : R) = 1 := by
      calc
        (3 : R) = 2 + 1 := by norm_num
        _ = 1 := by rw [h₂, zero_add]
    have hneg (z : R) : -z = z := by
      have hz : z + z = 0 := by rw [← two_mul, h₂, zero_mul]
      linear_combination -hz
    have h₁₁ : (1 : R) + 1 = 0 := by rw [one_add_one_eq_two, h₂]
    constructor
    · simp [derivative_mul, derivative_X_pow, h₂, h₃, h₁₁, sub_eq_add_neg, hneg, add_assoc, add_comm, add_left_comm]
    · simp [derivative_mul, derivative_X_pow, h₂, h₁₁]
  · intro K _ _ _ a₂ a₄ a₆
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-a₄) (n := 2) (by decide)
    obtain ⟨y, hy⟩ :=
      IsAlgClosed.exists_pow_nat_eq (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) (n := 2) (by decide)
    exact ⟨x, y, hy, by rw [hx, neg_add_cancel], rfl⟩
  · intro d₁ d₂ d₃ d₄ d₆ h₁ h₂ h₃ h₄ h₆
    omega
