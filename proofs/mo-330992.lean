import OMAStatements.S_mo_330992
import Mathlib

namespace OMA_Helpers

theorem const_of_shift (p : Polynomial ℚ) (h : p.comp (Polynomial.X + 1) = p) :
    ∃ c : ℚ, p = Polynomial.C c := by
  have hs : ∀ x : ℚ, p.eval (x + 1) = p.eval x := by
    intro x
    have h2 := congrArg (Polynomial.eval x) h
    simpa [Polynomial.eval_comp] using h2
  have hn : ∀ n : ℕ, p.eval (n : ℚ) = p.eval 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, hs, ih]
  refine ⟨p.eval 0, Polynomial.eq_of_infinite_eval_eq _ _ ?_⟩
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
  rintro _ ⟨n, rfl⟩
  simp [hn n]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_330992.main := by
  refine ⟨OMA_Helpers.const_of_shift, ?_⟩
  intro r p hr hT hS
  obtain ⟨c, rfl⟩ := OMA_Helpers.const_of_shift p hT
  have h2 := hS 2 (by norm_num)
  simp only [Polynomial.eval_C] at h2
  have h1 : (1 : ℚ) < 2 ^ r := one_lt_pow₀ (by norm_num) hr.ne'
  have hc : ((2 : ℚ) ^ r - 1) * c = 0 := by linarith
  rcases mul_eq_zero.mp hc with h | h
  · linarith
  · rw [h, Polynomial.C_0]
