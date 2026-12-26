import OMAStatements.S_mo_142135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_142135.main := by
  have hprim : IsPrimitiveRoot (Complex.exp (Complex.I * Real.pi / 12)) 24 := by
    have h := Complex.isPrimitiveRoot_exp 24 (by norm_num)
    have e : Complex.I * Real.pi / 12 = 2 * Real.pi * Complex.I / ((24 : ℕ) : ℂ) := by
      push_cast
      ring
    rw [e]
    exact h
  refine ⟨?_, by norm_num, ?_⟩
  · intro m
    refine ⟨?_, even_two_mul m⟩
    ring
  · refine ⟨hprim.pow_eq_one, ?_, ?_, hprim.eq_orderOf.symm⟩
    · rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
      congr 1
      push_cast
      ring
    · intro n h0 h1
      exact hprim.pow_ne_one_of_pos_of_lt (by omega) h1
