import OMAStatements.S_mo_264616
import Mathlib

open Polynomial

theorem OMA_Helpers.deriv_surj : Function.Surjective (fun p : ℂ[X] => derivative p) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, ?_⟩
    simp only at ha hb ⊢
    rw [derivative_add, ha, hb]
  | monomial k a =>
    refine ⟨monomial (k + 1) (a / ((k : ℂ) + 1)), ?_⟩
    have h : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [derivative_monomial, Nat.add_sub_cancel]
    congr 1
    push_cast
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_264616.main := by
  intro n
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact OMA_Helpers.deriv_surj.iterate (n + 1)
  · intro p
    rw [Polynomial.mem_degreeLT]
    constructor
    · intro h
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      have h1 := congrArg (fun q => q.coeff (m - (n + 1))) h
      simp only [Polynomial.coeff_iterate_derivative, coeff_zero, Nat.sub_add_cancel hm] at h1
      rcases smul_eq_zero.mp h1 with h2 | h2
      · rw [Nat.descFactorial_eq_zero_iff_lt] at h2
        omega
      · exact h2
    · intro h
      by_cases hp : p = 0
      · subst hp
        exact Polynomial.iterate_derivative_zero
      · exact Polynomial.iterate_derivative_eq_zero ((Polynomial.natDegree_lt_iff_degree_lt hp).2 h)
  · rw [(Polynomial.degreeLTEquiv ℂ (n + 1)).finrank_eq]
    simp
  · rintro ⟨f, -, hf⟩
    have key : ∀ z : ℂ, z ≠ 0 → HasDerivAt (iteratedDeriv n f) z⁻¹ z := by
      intro z hz
      have h := hf z hz
      rw [iteratedDeriv_succ] at h
      rw [← h]
      apply DifferentiableAt.hasDerivAt
      apply differentiableAt_of_deriv_ne_zero
      rw [h]
      exact inv_ne_zero hz
    have h0 : (∮ z in C(0, 1), z⁻¹) = 0 := by
      apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := iteratedDeriv n f) zero_le_one
      intro z hz
      refine (key z ?_).hasDerivWithinAt
      rintro rfl
      simp at hz
    have h1 := circleIntegral.integral_sub_center_inv (0 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0)
    simp only [sub_zero] at h1
    rw [h0] at h1
    exact Complex.two_pi_I_ne_zero h1.symm
