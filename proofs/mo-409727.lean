import OMAStatements.S_mo_409727
import Mathlib

namespace OMA_Helpers
open MeasureTheory OMA.S_mo_409727

lemma M_meas : Measurable M := by
  have h : Measurable (fun k : ℕ =>
      ((∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.moebius n : ℤ) : ℝ)) := measurable_from_nat
  exact h.comp Nat.measurable_floor

lemma M_abs {x : ℝ} (hx : 0 ≤ x) : |M x| ≤ x := by
  have h : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.moebius n| ≤ (⌊x⌋₊ : ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℤ))
      (fun n _ => ArithmeticFunction.abs_moebius_le_one)).trans ?_
    simp
  have h2 : |M x| ≤ (⌊x⌋₊ : ℝ) := by
    unfold M
    exact_mod_cast h
  exact h2.trans (Nat.floor_le hx)

lemma int_sq {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => (M x / x) ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := 1) (by simp)
    ((M_meas.div measurable_id).pow_const 2).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 < x := by linarith [hx.1]
  rw [Real.norm_eq_abs, abs_pow, abs_div, abs_of_pos hx0]
  exact pow_le_one₀ (by positivity) ((div_le_one hx0).2 (M_abs hx0.le))

end OMA_Helpers

open OMA.S_mo_409727 OMA_Helpers MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_409727.main := by
  intro A hA X hX
  have h1 := hA (2 * X) (by linarith)
  have hle : X ≤ 2 * X := by linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (int_sq le_rfl hX) (int_sq hX hle)
  have hnn : 0 ≤ ∫ x in (1 : ℝ)..X, (M x / x) ^ 2 :=
    intervalIntegral.integral_nonneg hX (fun x _ => sq_nonneg _)
  have hmono : ∫ x in X..(2 * X), (M x) ^ 2 ≤
      ∫ x in X..(2 * X), 4 * X ^ 2 * (M x / x) ^ 2 := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (((int_sq hX hle).const_mul (4 * X ^ 2)).1) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := by linarith [hx.1]
    have e : (M x) ^ 2 = x ^ 2 * (M x / x) ^ 2 := by field_simp
    have hq : x ^ 2 ≤ 4 * X ^ 2 := by nlinarith [hx.2]
    change (M x) ^ 2 ≤ 4 * X ^ 2 * (M x / x) ^ 2
    rw [e]
    exact mul_le_mul_of_nonneg_right hq (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hmono
  have h2 : ∫ x in X..(2 * X), (M x / x) ^ 2 ≤ A * Real.log (2 * X) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * X ^ 2)
  calc _ ≤ _ := hmono
    _ ≤ _ := h3
    _ = _ := by ring
