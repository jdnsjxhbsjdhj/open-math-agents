import OMAStatements.S_mo_230695
import Mathlib

namespace OMA_Helpers

theorem comm_pow {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (a b : A) (c : ℂ)
    (h : a * b - b * a = c • (1 : A)) (n : ℕ) :
    a ^ (n + 1) * b - b * a ^ (n + 1) = (((n : ℂ) + 1) * c) • a ^ n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have e : a ^ (n + 1 + 1) * b - b * a ^ (n + 1 + 1)
        = a ^ (n + 1) * (a * b - b * a) + (a ^ (n + 1) * b - b * a ^ (n + 1)) * a := by
      rw [pow_succ a (n + 1)]
      noncomm_ring
    rw [e, h, ih, mul_smul_comm, mul_one, smul_mul_assoc, ← pow_succ, ← add_smul]
    congr 1
    push_cast
    ring

theorem no_ccr {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [Nontrivial A] (a b : A) (c : ℂ)
    (hc : c ≠ 0) : a * b - b * a ≠ c • (1 : A) := by
  intro h
  have hn : ∀ n : ℕ, a ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro h0
      have h1 := comm_pow a b c h n
      rw [h0, zero_mul, mul_zero, sub_zero] at h1
      rcases smul_eq_zero.mp h1.symm with h2 | h2
      · exact mul_ne_zero (Nat.cast_add_one_ne_zero n) hc h2
      · exact ih h2
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨n, hN⟩ := exists_nat_gt (2 * ‖a‖ * ‖b‖ / ‖c‖)
  rw [div_lt_iff₀ hcpos] at hN
  have hp : 0 < ‖a ^ n‖ := norm_pos_iff.mpr (hn n)
  have h1 := congrArg norm (comm_pow a b c h n)
  have h3 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    have := Complex.norm_natCast (n + 1)
    push_cast at this
    exact this
  rw [norm_smul, norm_mul, h3] at h1
  have h4 := norm_sub_le (a ^ (n + 1) * b) (b * a ^ (n + 1))
  have h5 := norm_mul_le (a ^ (n + 1)) b
  have h6 := norm_mul_le b (a ^ (n + 1))
  have h7 : ‖a ^ (n + 1)‖ ≤ ‖a ^ n‖ * ‖a‖ := by
    rw [pow_succ]
    exact norm_mul_le _ _
  have h8 := mul_le_mul_of_nonneg_right h7 (norm_nonneg b)
  have h9 := mul_lt_mul_of_pos_right hN hp
  have h10 := mul_pos hcpos hp
  nlinarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_230695.main := by
  intro A _ _ _ a b c hc
  refine ⟨OMA_Helpers.no_ccr a b c hc, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_230695.pauliX, OMA.S_mo_230695.pauliY, OMA.S_mo_230695.pauliZ] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_230695.pauliX, OMA.S_mo_230695.pauliY, OMA.S_mo_230695.pauliZ] <;> norm_num
