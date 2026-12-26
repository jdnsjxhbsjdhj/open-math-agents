import OMAStatements.S_mo_259115
import Mathlib

namespace OMA_Helpers

lemma sum_aux (t : ℝ) (m : ℕ) :
    4 * Real.sin t * ∑ j ∈ Finset.range m, Real.sin (t * ((j : ℝ) + 1)) ^ 2
      = 2 * m * Real.sin t - (Real.sin ((2 * m + 1) * t) - Real.sin t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    have h1 : (2 * ((m : ℝ) + 1) + 1) * t = 2 * (t * ((m : ℝ) + 1)) + t := by ring
    have h2 : (2 * (m : ℝ) + 1) * t = 2 * (t * ((m : ℝ) + 1)) - t := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub, Real.cos_two_mul]
    have h3 := Real.sin_sq_add_cos_sq (t * ((m : ℝ) + 1))
    linear_combination 4 * Real.sin t * h3

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_259115.main := by
  intro k
  have hn : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hs : 0 < Real.sin (Real.pi / ((k : ℝ) + 2)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hn]
    nlinarith [Real.pi_pos, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h := OMA_Helpers.sum_aux (Real.pi / ((k : ℝ) + 2)) (k + 1)
  have h1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) * (Real.pi / ((k : ℝ) + 2))
      = 2 * Real.pi - Real.pi / ((k : ℝ) + 2) := by
    push_cast
    field_simp
    ring
  rw [h1, Real.sin_two_pi_sub] at h
  push_cast at h
  have hS : ∑ j ∈ Finset.range (k + 1),
      Real.sin (Real.pi / ((k : ℝ) + 2) * ((j : ℝ) + 1)) ^ 2 = ((k : ℝ) + 2) / 2 := by
    apply mul_left_cancel₀ (mul_pos four_pos hs).ne'
    rw [h]
    ring
  have hT : ∑ j ∈ Finset.range (k + 1),
          (Real.sin (Real.pi * ((j : ℝ) + 1) / ((k : ℝ) + 2))
            / Real.sin (Real.pi / ((k : ℝ) + 2))) ^ 2
      = (((k : ℝ) + 2) / 2) / Real.sin (Real.pi / ((k : ℝ) + 2)) ^ 2 := by
    rw [← hS, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow, mul_div_right_comm]
  have hp : (0 : ℝ) ≤ ((k : ℝ) + 2) / 2 := by positivity
  rw [hT, Real.sqrt_div hp, Real.sqrt_sq hs.le, one_div_div,
    ← inv_div ((k : ℝ) + 2) 2, Real.sqrt_inv, div_eq_mul_inv (Real.sin _), mul_comm]
