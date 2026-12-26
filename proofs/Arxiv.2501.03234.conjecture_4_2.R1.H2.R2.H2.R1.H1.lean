import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H2_R1
import Mathlib

-- Proof of Arxiv.2501.03234.conjecture_4_2.R1.H2.R2.H2.R1.H1
-- Credit: @bigdegenenergy

/-!
Logarithmic lower bound on the `K = 0` cotangent head term for `M >= 50000`.
Uses the elementary derivative bound `cot x >= 1 / x - x / 2` on `(0, pi / 2)`
and telescoping comparison of the odd harmonic sum against `(1 / 2) * log (2 * M + 1)`.
-/

namespace OMA.P_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H2_R1_H1

open Finset Set

private theorem cot_ge_inv_sub_half {x : ℝ} (h0 : 0 < x) (hpi : x < Real.pi / 2) :
    1 / x - x / 2 ≤ Real.cot x := by
  let f : ℝ → ℝ := fun t => 2 * t * Real.cos t - (2 - t ^ 2) * Real.sin t
  have hderiv : ∀ t : ℝ, HasDerivAt f (t ^ 2 * Real.cos t) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ => 2 * u * Real.cos u)
        (2 * Real.cos t + 2 * t * (-Real.sin t)) t :=
      h1.mul (Real.hasDerivAt_cos t)
    have h3 : HasDerivAt (fun u : ℝ => 2 - u ^ 2) (0 - (2 : ℕ) * t ^ (2 - 1)) t :=
      (hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_pow 2 t)
    have h4 : HasDerivAt (fun u : ℝ => (2 - u ^ 2) * Real.sin u)
        ((0 - (2 : ℕ) * t ^ (2 - 1)) * Real.sin t + (2 - t ^ 2) * Real.cos t) t :=
      h3.mul (Real.hasDerivAt_sin t)
    have h5 : HasDerivAt f
        ((2 * Real.cos t + 2 * t * (-Real.sin t)) -
          ((0 - (2 : ℕ) * t ^ (2 - 1)) * Real.sin t + (2 - t ^ 2) * Real.cos t)) t :=
      h2.sub h4
    have heq : (2 * Real.cos t + 2 * t * (-Real.sin t)) -
        ((0 - (2 : ℕ) * t ^ (2 - 1)) * Real.sin t + (2 - t ^ 2) * Real.cos t) =
        t ^ 2 * Real.cos t := by
      norm_num; ring
    rwa [heq] at h5
  have hmono : MonotoneOn f (Icc 0 (Real.pi / 2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (Real.pi / 2))
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) (Real.pi / 2) := interior_subset ht
      exact mul_nonneg (sq_nonneg t)
        (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht'.1, Real.pi_pos]) ht'.2)
  have hf0 : f 0 = 0 := by simp [f]
  have hfx : 0 ≤ f x := by
    rw [← hf0]
    exact hmono (left_mem_Icc.mpr (by positivity)) ⟨h0.le, hpi.le⟩ h0.le
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  rw [Real.cot_eq_cos_div_sin]
  have hden : 0 < 2 * x * Real.sin x := by positivity
  have hmul : (1 / x - x / 2) * (2 * x * Real.sin x) ≤ (Real.cos x / Real.sin x) * (2 * x * Real.sin x) := by
    have hl : (1 / x - x / 2) * (2 * x * Real.sin x) = (2 - x ^ 2) * Real.sin x := by
      field_simp [ne_of_gt h0]
    have hr : (Real.cos x / Real.sin x) * (2 * x * Real.sin x) = 2 * x * Real.cos x := by
      field_simp [ne_of_gt hsin]
    rw [hl, hr]
    dsimp [f] at hfx
    linarith only [hfx]
  exact le_of_mul_le_mul_right hmul hden

private theorem sum_odd_nat (M : ℕ) :
    ∑ s ∈ range M, ((2 * s + 1 : ℕ) : ℝ) = (M : ℝ) ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private theorem odd_harmonic_log_lower (M : ℕ) (hM : 1 ≤ M) :
    (1 / 2 : ℝ) * Real.log ((2 * M + 1 : ℕ) : ℝ) + (1 - (1 / 2 : ℝ) * Real.log 3) ≤
      ∑ s ∈ range M, (1 : ℝ) / ((2 * s + 1 : ℕ) : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp only [sum_range_one]
    norm_num
  | succ M hM ih =>
    rw [sum_range_succ]
    have hpos1 : (0 : ℝ) < ((2 * M + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((2 * (M + 1) + 1 : ℕ) : ℝ) := by positivity
    have hstep : Real.log ((2 * (M + 1) + 1 : ℕ) : ℝ) - Real.log ((2 * M + 1 : ℕ) : ℝ) ≤
        2 * (1 / ((2 * M + 1 : ℕ) : ℝ)) := by
      rw [← Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      have heq : ((2 * (M + 1) + 1 : ℕ) : ℝ) / ((2 * M + 1 : ℕ) : ℝ) - 1 =
          2 * (1 / ((2 * M + 1 : ℕ) : ℝ)) := by
        have hne : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hne]
        ring
      linarith only [hlog, heq]
    linarith only [ih, hstep]

private theorem log_three_lt : Real.log 3 < 23 / 20 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 23 / 20 by norm_num) 4
  have hval : (3 : ℝ) < ∑ i ∈ range 4, (23 / 20 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [sum_range_succ, Nat.factorial]
  linarith only [hexp, hval]

end OMA.P_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H2_R1_H1

open Finset OMA.P_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H2_R1.H1 := by
  intro M hM
  set p : ℕ := 2 * M + 1
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hinner_term : ∀ s ∈ range M,
      (2 * (p : ℝ) / Real.pi) * (1 / ((2 * s + 1 : ℕ) : ℝ)) -
        (Real.pi / (4 * (p : ℝ))) * ((2 * s + 1 : ℕ) : ℝ) ≤
      Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) := by
    intro s hs
    have hsM : s < M := mem_range.mp hs
    have hxs_pos : 0 < Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * (p : ℝ)) := by positivity
    have hxs_lt : Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * (p : ℝ)) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hlt : ((2 * s + 1 : ℕ) : ℝ) < (p : ℝ) := by
        exact_mod_cast (show 2 * s + 1 < p by dsimp [p]; omega)
      nlinarith only [hpi_pos, hlt]
    have hcot := cot_ge_inv_sub_half hxs_pos hxs_lt
    have hs_pos : (0 : ℝ) < ((2 * s + 1 : ℕ) : ℝ) := by positivity
    have heq : 1 / (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) -
        (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) / 2 =
        (2 * (p : ℝ) / Real.pi) * (1 / ((2 * s + 1 : ℕ) : ℝ)) -
          (Real.pi / (4 * (p : ℝ))) * ((2 * s + 1 : ℕ) : ℝ) := by
      field_simp [ne_of_gt hpR, ne_of_gt hs_pos, Real.pi_ne_zero]
      ring
    linarith only [hcot, heq]
  have hinner_sum := sum_le_sum hinner_term
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_odd_nat] at hinner_sum
  have hharm := odd_harmonic_log_lower M (by omega)
  have hMsq : (M : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 / 4 := by
    have h2M : 2 * (M : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (show 2 * M ≤ p by dsimp [p]; omega)
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith only [h2M, hMnn]
  have hsub_ub : (Real.pi / (4 * (p : ℝ))) * (M : ℝ) ^ 2 ≤ Real.pi / 16 * (p : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hMsq (show (0 : ℝ) ≤ Real.pi / (4 * (p : ℝ)) by positivity)
    have h2 : (Real.pi / (4 * (p : ℝ))) * ((p : ℝ) ^ 2 / 4) = Real.pi / 16 * (p : ℝ) := by
      field_simp [ne_of_gt hpR]
      ring
    linarith only [h1, h2]
  have hconst : (7 / 100 : ℝ) < (2 - Real.log 3) / Real.pi - Real.pi / 16 := by
    have hlog3 := log_three_lt
    have hdiv1 : (17 / 20 : ℝ) / (315 / 100 : ℝ) < (2 - Real.log 3) / Real.pi := by
      rw [div_lt_div_iff₀ (by norm_num) hpi_pos]
      nlinarith only [hlog3, hpi_lt, hpi_pos]
    linarith only [hdiv1, hpi_lt]
  have hharm_scaled := mul_le_mul_of_nonneg_left hharm
    (show (0 : ℝ) ≤ 2 * (p : ℝ) / Real.pi by positivity)
  have halg1 : (2 * (p : ℝ) / Real.pi) *
      ((1 / 2 : ℝ) * Real.log (p : ℝ) + (1 - (1 / 2 : ℝ) * Real.log 3)) =
      (p : ℝ) / Real.pi * Real.log (p : ℝ) + (p : ℝ) * ((2 - Real.log 3) / Real.pi) := by
    field_simp [Real.pi_ne_zero]
  have hS_lb : (p : ℝ) / Real.pi * Real.log (p : ℝ) + (7 / 100 : ℝ) * (p : ℝ) ≤
      ∑ s ∈ range M, Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) := by
    have hc : (7 / 100 : ℝ) * (p : ℝ) < ((2 - Real.log 3) / Real.pi - Real.pi / 16) * (p : ℝ) :=
      mul_lt_mul_of_pos_right hconst hpR
    linarith only [hinner_sum, hharm_scaled, halg1, hsub_ub, hc]
  have hx0_pos : 0 < Real.pi / (2 * (p : ℝ)) := by positivity
  have hx0_lt : Real.pi / (2 * (p : ℝ)) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hp2 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by dsimp [p]; omega)
    nlinarith only [hpi_pos, hp2]
  have hcot0 := cot_ge_inv_sub_half hx0_pos hx0_lt
  have hlead_lb : 4 / Real.pi - Real.pi / (2 * (p : ℝ) ^ 2) ≤
      (2 / (p : ℝ)) * Real.cot (Real.pi / (2 * (p : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hcot0 (show (0 : ℝ) ≤ 2 / (p : ℝ) by positivity)
    have heq : (2 / (p : ℝ)) * (1 / (Real.pi / (2 * (p : ℝ))) - (Real.pi / (2 * (p : ℝ))) / 2) =
        4 / Real.pi - Real.pi / (2 * (p : ℝ) ^ 2) := by
      field_simp [ne_of_gt hpR, Real.pi_ne_zero]
      ring
    linarith only [hmul, heq]
  have hp_ge : (100001 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 100001 ≤ p by dsimp [p]; omega)
  have hlead_nn : 0 ≤ 4 / Real.pi - Real.pi / (2 * (p : ℝ) ^ 2) := by
    have h1 : Real.pi / (2 * (p : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith only [hpi_lt, hp_ge]
    have h2 : 1 ≤ 4 / Real.pi := by rw [one_le_div hpi_pos]; linarith only [hpi_lt]
    linarith only [h1, h2]
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith only [hp_ge])
  have hS_nn : 0 ≤ (p : ℝ) / Real.pi * Real.log (p : ℝ) + (7 / 100 : ℝ) * (p : ℝ) := by positivity
  have hprod := mul_le_mul hlead_lb hS_lb hS_nn (hlead_nn.trans hlead_lb)
  have hexpand : (4 / Real.pi - Real.pi / (2 * (p : ℝ) ^ 2)) *
      ((p : ℝ) / Real.pi * Real.log (p : ℝ) + (7 / 100 : ℝ) * (p : ℝ)) =
      (4 / Real.pi ^ 2) * (p : ℝ) * Real.log (p : ℝ) +
      (28 / (100 * Real.pi)) * (p : ℝ) - Real.log (p : ℝ) / (2 * (p : ℝ)) -
      (7 * Real.pi / 200) / (p : ℝ) := by
    field_simp [ne_of_gt hpR, Real.pi_ne_zero]
    ring
  have hlog_le : Real.log (p : ℝ) ≤ (p : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hpR
    linarith only [h]
  have herr1 : Real.log (p : ℝ) / (2 * (p : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hlog_le]
  have herr2 : (7 * Real.pi / 200) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hpR]
    linarith only [hpi_lt, hp_ge]
  have hsurplus : (2 : ℝ) < (28 / (100 * Real.pi)) * (p : ℝ) := by
    have h1 : (28 / (100 * 3.15) : ℝ) < 28 / (100 * Real.pi) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith only [hpi_lt]
    nlinarith only [h1, hp_ge]
  linarith only [hprod, hexpand, herr1, herr2, hsurplus]
