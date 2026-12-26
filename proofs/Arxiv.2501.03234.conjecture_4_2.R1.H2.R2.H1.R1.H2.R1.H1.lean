import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Analytic proof of `OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1.H1`:
for all `M >= 50000`, `(14 / (3 * pi^2)) * (2 * M + 1) * log (2 * M + 1) <= C0(M) + A(M)`.

We combine two elementary analytic estimates:
1. `(4 / pi^2) * p * log p < C0(M)` via `cot x >= 1 / x - x / 2` on `(0, pi / 2)` and the
   telescoping odd harmonic bound `H_odd(M) >= (1 / 2) * log p + (1 - (1 / 2) * log 3)`;
2. `(1 / 6) * C0(M) <= A(M)` by comparing the first twelve reciprocity integrals `1 <= K <= 12`
   against finite polynomial lower bounds and bounding `C0(M) <= (8 * p / pi^2) * H_odd(M)`.

Together these yield `C0(M) + A(M) >= (7 / 6) * C0(M) >= (14 / (3 * pi^2)) * p * log p`.
-/

open Finset MeasureTheory
open scoped Interval

namespace OMA.P_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1_H1

private noncomputable def H_odd (N : ℕ) : ℝ :=
  ∑ s ∈ range N, (1 : ℝ) / ((2 * s + 1 : ℕ) : ℝ)

private noncomputable def I_integrand (M K : ℕ) (x : ℝ) : ℝ :=
  (x ^ 2) ^ K * (1 - (x ^ 2) ^ (M - K)) * (1 - (x ^ 2) ^ (M + K + 1)) /
    ((1 - (x ^ 2) ^ (2 * M + 1)) * (1 - (x ^ 2) ^ (2 * K + 1)))

private def dyadicExp (K : ℕ) : ℕ :=
  if K ≤ 2 then 3 else if K ≤ 4 then 4 else if K ≤ 10 then 5 else 6

private lemma cot_nonneg_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    0 ≤ Real.cot x := by
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx1⟩
  rw [Real.cot_eq_cos_div_sin]
  exact div_nonneg hcos.le hsin.le

private lemma cot_le_inv {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    Real.cot x ≤ 1 / x := by
  have hle : x ≤ Real.tan x := Real.le_tan hx0.le hx1
  rw [← Real.tan_inv_eq_cot, ← one_div]
  exact one_div_le_one_div_of_le hx0 hle

private lemma cot_ge_inv_sub_half {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ Real.pi / 2) :
    1 / x - x / 2 ≤ Real.cot x := by
  let f : ℝ → ℝ := fun t => 2 * t * Real.cos t - (2 - t ^ 2) * Real.sin t
  have hderiv : ∀ t, HasDerivAt f (t ^ 2 * Real.cos t) t := by
    intro t
    have h1 : HasDerivAt (fun t => 2 * t) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun t => 2 * t * Real.cos t)
        (2 * Real.cos t + 2 * t * (-Real.sin t)) t := h1.mul (Real.hasDerivAt_cos t)
    have h3 : HasDerivAt (fun t : ℝ => 2 - t ^ 2) (-(2 * t)) t := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      simpa using hp.const_sub (2 : ℝ)
    have h4 : HasDerivAt (fun t : ℝ => (2 - t ^ 2) * Real.sin t)
        (-(2 * t) * Real.sin t + (2 - t ^ 2) * Real.cos t) t := h3.mul (Real.hasDerivAt_sin t)
    have hsub := h2.sub h4
    have hval : (2 * Real.cos t + 2 * t * (-Real.sin t)) -
        (-(2 * t) * Real.sin t + (2 - t ^ 2) * Real.cos t) = t ^ 2 * Real.cos t := by ring
    rwa [hval] at hsub
  have hmono : MonotoneOn f (Set.Icc 0 (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
    · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).differentiableAt.continuousAt).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t).deriv]
      rw [interior_Icc] at ht
      have htIcc : t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos, ht.1], ht.2.le⟩
      exact mul_nonneg (sq_nonneg t) (Real.cos_nonneg_of_mem_Icc htIcc)
  have hfx : 0 ≤ f x := by
    have hf0 : f 0 = 0 := by simp [f]
    rw [← hf0]
    exact hmono ⟨le_refl 0, by positivity⟩ ⟨hx0.le, hx1⟩ hx0.le
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hrew : 1 / x - x / 2 = (2 - x ^ 2) / (2 * x) := by field_simp
  rw [Real.cot_eq_cos_div_sin, hrew, div_le_div_iff₀ (by positivity : 0 < 2 * x) hsin]
  dsimp [f] at hfx
  linarith

private lemma sum_odd_nat (M : ℕ) :
    ∑ s ∈ range M, ((2 * s + 1 : ℕ) : ℝ) = (M : ℝ) ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma odd_harmonic_log_lower (M : ℕ) (hM : 1 ≤ M) :
    (1 / 2 : ℝ) * Real.log ((2 * M + 1 : ℕ) : ℝ) + (1 - (1 / 2 : ℝ) * Real.log 3) ≤
      H_odd M := by
  unfold H_odd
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

private lemma log_three_lt : Real.log 3 < 23 / 20 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 23 / 20 by norm_num) 4
  have hval : (3 : ℝ) < ∑ i ∈ range 4, (23 / 20 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [sum_range_succ, Nat.factorial]
  linarith only [hexp, hval]

private lemma C0_gt_log (M : ℕ) (hM : 50000 ≤ M) :
    (4 / Real.pi ^ 2) * ((2 * M + 1 : ℕ) : ℝ) * Real.log ((2 * M + 1 : ℕ) : ℝ) <
      (2 / ((2 * M + 1 : ℕ) : ℝ)) * Real.cot (Real.pi / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
        ∑ s ∈ range M,
          Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) := by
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
    have hxs_lt : Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * (p : ℝ)) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hle : ((2 * s + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (show 2 * s + 1 ≤ p by dsimp [p]; omega)
      nlinarith only [hpi_pos, hle]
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
  unfold H_odd at hharm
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
  have hx0_le : Real.pi / (2 * (p : ℝ)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by dsimp [p]; omega)
    nlinarith only [hpi_pos, hp1]
  have hcot0 := cot_ge_inv_sub_half hx0_pos hx0_le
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

private lemma C0_le_upper (M : ℕ) (hM : 1 ≤ M) :
    (2 / ((2 * M + 1 : ℕ) : ℝ)) *
      Real.cot (Real.pi / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
      (∑ s ∈ range M,
        Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ)))) ≤
    (8 * ((2 * M + 1 : ℕ) : ℝ) / Real.pi ^ 2) * H_odd M := by
  set p : ℝ := ((2 * M + 1 : ℕ) : ℝ)
  have hp : 0 < p := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx0_lt : Real.pi / (2 * p) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have hp1 : (1 : ℝ) < p := by
      dsimp [p]; exact_mod_cast (show 1 < 2 * M + 1 by omega)
    nlinarith
  have hcot0 : Real.cot (Real.pi / (2 * p)) ≤ 2 * p / Real.pi := by
    have h := cot_le_inv (by positivity : 0 < Real.pi / (2 * p)) hx0_lt
    have he : 1 / (Real.pi / (2 * p)) = 2 * p / Real.pi := by field_simp [hpi.ne', hp.ne']
    rwa [he] at h
  have hsum :
      (∑ s ∈ range M, Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * p))) ≤
        (2 * p / Real.pi) * H_odd M := by
    unfold H_odd
    rw [mul_sum]
    apply sum_le_sum
    intro s hs
    have hsM : s < M := mem_range.mp hs
    have harg_pos : 0 < Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * p) := by positivity
    have harg_lt : Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * p) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have hsp : ((2 * s + 1 : ℕ) : ℝ) < p := by
        dsimp [p]; exact_mod_cast (show 2 * s + 1 < 2 * M + 1 by omega)
      nlinarith
    have h := cot_le_inv harg_pos harg_lt
    have he : 1 / (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * p)) =
        (2 * p / Real.pi) * (1 / ((2 * s + 1 : ℕ) : ℝ)) := by
      have hs0 : ((2 * s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hpi.ne', hp.ne', hs0]
    rwa [he] at h
  have hsum_nn : 0 ≤ ∑ s ∈ range M, Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * p)) := by
    apply sum_nonneg
    intro s hs
    have hsM : s < M := mem_range.mp hs
    have harg_lt : Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * p) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have hsp : ((2 * s + 1 : ℕ) : ℝ) < p := by
        dsimp [p]; exact_mod_cast (show 2 * s + 1 < 2 * M + 1 by omega)
      nlinarith
    exact cot_nonneg_of_Ioo (by positivity) harg_lt
  have hprod : Real.cot (Real.pi / (2 * p)) *
      (∑ s ∈ range M, Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * p))) ≤
      (2 * p / Real.pi) * ((2 * p / Real.pi) * H_odd M) :=
    mul_le_mul hcot0 hsum hsum_nn (by positivity)
  have hscaled := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 / p)
  have he : (2 / p) * ((2 * p / Real.pi) * ((2 * p / Real.pi) * H_odd M)) =
      (8 * p / Real.pi ^ 2) * H_odd M := by
    field_simp [hp.ne', hpi.ne']
    ring
  rw [mul_assoc]
  exact hscaled.trans_eq he

private lemma tangent_inv (x c : ℚ) (hx : 0 < x) (hc : 0 < c) : 2 / c - x / c ^ 2 ≤ 1 / x := by
  have h : 2 / c - x / c ^ 2 = (2 * c - x) / c ^ 2 := by field_simp
  rw [h, div_le_div_iff₀ (by positivity) hx]
  nlinarith [sq_nonneg (x - c)]

private lemma lin_sum_odd (c : ℚ) (n : ℕ) :
    ∑ k ∈ range n, (2 * (c + k) + 1) = 2 * c * n + (n : ℚ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma block_odd (m : ℕ) (hm : 0 < m) :
    (1 : ℚ) / 3 ≤ ∑ k ∈ range m, (1 : ℚ) / (2 * ((m + k : ℕ) : ℚ) + 1) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have h1 : ∀ k ∈ range m,
      2 / (3 * (m : ℚ)) - (2 * ((m : ℚ) + k) + 1) / (3 * (m : ℚ)) ^ 2 ≤
        (1 : ℚ) / (2 * ((m + k : ℕ) : ℚ) + 1) := by
    intro k _
    have h := tangent_inv (2 * ((m : ℚ) + k) + 1) (3 * m) (by positivity) (by positivity)
    push_cast; exact h
  have h2 := sum_le_sum h1
  rw [sum_sub_distrib, ← sum_div, ← sum_div, lin_sum_odd, sum_const, card_range, nsmul_eq_mul] at h2
  have h3 : (m : ℚ) * 2 / (3 * (m : ℚ)) - (2 * (m : ℚ) * m + (m : ℚ) ^ 2) / (3 * (m : ℚ)) ^ 2 =
      1 / 3 := by field_simp; ring
  linarith

private lemma harm_pow_odd (j : ℕ) :
    (23 : ℚ) / 15 + (j : ℚ) / 3 ≤ ∑ k ∈ range (3 * 2 ^ j), (1 : ℚ) / (2 * (k : ℚ) + 1) := by
  induction j with
  | zero => norm_num [sum_range_succ]
  | succ j ih =>
    rw [show 3 * 2 ^ (j + 1) = 3 * 2 ^ j + 3 * 2 ^ j by ring, sum_range_add]
    have hb := block_odd (3 * 2 ^ j) (by positivity)
    have hc : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by push_cast; ring
    rw [hc]
    linarith

private lemma six_lt_H_odd (M : ℕ) (hM : 50000 ≤ M) : (6 : ℝ) < H_odd M := by
  have hq : (6 : ℚ) < ∑ k ∈ range M, (1 : ℚ) / (2 * (k : ℚ) + 1) := by
    have h14 := harm_pow_odd 14
    have hle : 3 * 2 ^ 14 ≤ M := le_trans (by norm_num) hM
    generalize 3 * 2 ^ 14 = N at h14 hle
    have hmono : ∑ k ∈ range N, (1 : ℚ) / (2 * (k : ℚ) + 1) ≤
        ∑ k ∈ range M, (1 : ℚ) / (2 * (k : ℚ) + 1) :=
      sum_le_sum_of_subset_of_nonneg (range_mono hle) (fun _ _ _ => by positivity)
    have h6 : (6 : ℚ) < 23 / 15 + ((14 : ℕ) : ℚ) / 3 := by norm_num
    linarith
  have hcast : ((∑ k ∈ range M, (1 : ℚ) / (2 * (k : ℚ) + 1) : ℚ) : ℝ) = H_odd M := by
    unfold H_odd
    push_cast
    apply sum_congr rfl
    intro k _
    ring
  rw [← hcast]
  exact_mod_cast hq

private lemma two_mul_le_log_ratio {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log (1 + t) - Real.log (1 - t) := by
  let g : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u) - 2 * u
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (2 * u ^ 2 / (1 - u ^ 2)) u := by
    intro u hu
    have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
    have hu2 : 1 - u ≠ 0 := by linarith [hu.2, ht1]
    have h1 : HasDerivAt (fun v => Real.log (1 + v)) (1 / (1 + u)) u := by
      have ha : HasDerivAt (fun v : ℝ => 1 + v) 1 u := by simpa using (hasDerivAt_id u).const_add 1
      simpa [one_div] using ha.log hu1
    have h2 : HasDerivAt (fun v => Real.log (1 - v)) (-1 / (1 - u)) u := by
      have ha : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
      simpa [neg_div] using ha.log hu2
    have h3 : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have hsub := (h1.sub h2).sub h3
    have hval : 1 / (1 + u) - (-1 / (1 - u)) - 2 = 2 * u ^ 2 / (1 - u ^ 2) := by
      have h12 : 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
      rw [h12]
      field_simp [hu1, hu2]
      ring
    rwa [hval] at hsub
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro u hu
      exact (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu
      exact (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc 0 t := interior_subset hu
      rw [(hderiv u hu').deriv]
      have hden : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2, ht1]
      exact div_nonneg (by positivity) hden.le
  have hg0 : g 0 = 0 := by simp [g]
  have hgt : 0 ≤ g t := by
    rw [← hg0]
    exact hmono ⟨le_refl 0, ht0⟩ ⟨ht0, le_refl t⟩ ht0
  dsimp [g] at hgt
  linarith

private lemma inv_odd_le_half_log (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set t : ℝ := 1 / ((2 * n + 1 : ℕ) : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one (by positivity)]
    push_cast
    linarith
  have h := two_mul_le_log_ratio ht0 ht1
  have h1t : 0 < 1 + t := by linarith
  have h2t : 0 < 1 - t := by linarith
  have hratio : (1 + t) / (1 - t) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
    dsimp [t]
    have hden : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hden, show (n : ℝ) ≠ 0 by linarith]
    ring
  have hlog : Real.log (1 + t) - Real.log (1 - t) =
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
    rw [← Real.log_div h1t.ne' h2t.ne', hratio,
      Real.log_div (by positivity) (by positivity)]
  rw [hlog] at h
  dsimp [t] at h
  linarith

private lemma H_odd_sub_le_half_log (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    H_odd b - H_odd a ≤ (1 / 2 : ℝ) * Real.log ((b : ℝ) / (a : ℝ)) := by
  unfold H_odd
  have hsplit := sum_range_add_sum_Ico (fun s => (1 : ℝ) / ((2 * s + 1 : ℕ) : ℝ)) hab
  have hsub : (∑ s ∈ range b, (1 : ℝ) / ((2 * s + 1 : ℕ) : ℝ)) -
      (∑ s ∈ range a, (1 : ℝ) / ((2 * s + 1 : ℕ) : ℝ)) =
      ∑ s ∈ Ico a b, (1 : ℝ) / ((2 * s + 1 : ℕ) : ℝ) := by linarith
  rw [hsub]
  have hle : ∑ s ∈ Ico a b, (1 : ℝ) / ((2 * s + 1 : ℕ) : ℝ) ≤
      ∑ s ∈ Ico a b, (1 / 2 : ℝ) * (Real.log ((s + 1 : ℕ) : ℝ) - Real.log (s : ℝ)) := by
    apply sum_le_sum
    intro s hs
    exact inv_odd_le_half_log s (ha.trans (mem_Ico.mp hs).1)
  have htel : ∑ s ∈ Ico a b, (Real.log ((s + 1 : ℕ) : ℝ) - Real.log (s : ℝ)) =
      Real.log (b : ℝ) - Real.log (a : ℝ) :=
    sum_Ico_sub (fun s => Real.log (s : ℝ)) hab
  rw [← mul_sum, htel] at hle
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (ha.trans hab)
  rwa [← Real.log_div hb0.ne' ha0.ne'] at hle

private lemma I_integrand_integrable (M K : ℕ) :
    IntervalIntegrable (I_integrand M K) volume 0 1 := by
  have hm : 0 < 2 * M + 1 := by omega
  have hk : 0 < 2 * K + 1 := by omega
  have hden_pos : ∀ (n : ℕ) (hn : 0 < n) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      0 < ∑ i ∈ range n, (x ^ 2) ^ i := by
    intro n hn x hx
    have h0 : 0 ∈ range n := mem_range.mpr hn
    have hle : (x ^ 2) ^ 0 ≤ ∑ i ∈ range n, (x ^ 2) ^ i :=
      single_le_sum (fun i _ => pow_nonneg (sq_nonneg x) i) h0
    simpa using lt_of_lt_of_le zero_lt_one hle
  have hgeom_eq : ∀ (n : ℕ) (y : ℝ), (1 - y) * ∑ i ∈ range n, y ^ i = 1 - y ^ n := by
    intro n y; have := mul_geom_sum y n; linarith
  let g : ℝ → ℝ := fun x =>
    (x ^ 2) ^ K * (∑ i ∈ range (M - K), (x ^ 2) ^ i) * (∑ i ∈ range (M + K + 1), (x ^ 2) ^ i) /
      ((∑ i ∈ range (2 * M + 1), (x ^ 2) ^ i) * (∑ i ∈ range (2 * K + 1), (x ^ 2) ^ i))
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    apply ContinuousOn.div
    · exact (((continuous_pow 2).pow K).mul
        (continuous_finsetSum _ fun i _ => (continuous_pow 2).pow i) |>.mul
        (continuous_finsetSum _ fun i _ => (continuous_pow 2).pow i)).continuousOn
    · exact ((continuous_finsetSum _ fun i _ => (continuous_pow 2).pow i).mul
        (continuous_finsetSum _ fun i _ => (continuous_pow 2).pow i)).continuousOn
    · intro x hx
      exact mul_ne_zero (hden_pos (2 * M + 1) hm x hx).ne' (hden_pos (2 * K + 1) hk x hx).ne'
  have hint : IntervalIntegrable g volume 0 1 := hcont.intervalIntegrable_of_Icc (by norm_num)
  refine hint.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), Filter.EventuallyEq,
    ae_restrict_iff' measurableSet_Ioc]
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [hne] with x hx1 hxIoc
  have hx0 : 0 < x := hxIoc.1
  have hxlt : x < 1 := lt_of_le_of_ne hxIoc.2 hx1
  have hy_lt : x ^ 2 < 1 := by nlinarith
  have h1y : 1 - x ^ 2 ≠ 0 := by linarith
  have hdm : (∑ i ∈ range (2 * M + 1), (x ^ 2) ^ i) ≠ 0 :=
    (hden_pos (2 * M + 1) hm x ⟨hx0.le, hxlt.le⟩).ne'
  have hdk : (∑ i ∈ range (2 * K + 1), (x ^ 2) ^ i) ≠ 0 :=
    (hden_pos (2 * K + 1) hk x ⟨hx0.le, hxlt.le⟩).ne'
  have hdM : 1 - (x ^ 2) ^ (2 * M + 1) ≠ 0 := by
    rw [← hgeom_eq (2 * M + 1) (x ^ 2)]; exact mul_ne_zero h1y hdm
  have hdK : 1 - (x ^ 2) ^ (2 * K + 1) ≠ 0 := by
    rw [← hgeom_eq (2 * K + 1) (x ^ 2)]; exact mul_ne_zero h1y hdk
  unfold I_integrand
  dsimp only [g]
  rw [div_eq_div_iff (mul_ne_zero hdm hdk) (mul_ne_zero hdM hdK)]
  rw [← hgeom_eq (M - K) (x ^ 2), ← hgeom_eq (M + K + 1) (x ^ 2),
    ← hgeom_eq (2 * M + 1) (x ^ 2), ← hgeom_eq (2 * K + 1) (x ^ 2)]
  ring

private lemma I_integrand_nonneg (M K : ℕ) :
    0 ≤ ∫ x in (0 : ℝ)..1, I_integrand M K x := by
  have hab : (0 : ℝ) ≤ 1 := by norm_num
  have hcongr : (∫ x in (0 : ℝ)..1, I_integrand M K x) =
      ∫ x in (0 : ℝ)..1, if x ∈ Set.Ioo (0 : ℝ) 1 then I_integrand M K x else 0 :=
    intervalIntegral.integral_congr_Ioo_of_le hab (fun x hx => (if_pos hx).symm)
  rw [hcongr]
  apply intervalIntegral.integral_nonneg_of_forall hab
  intro x
  split_ifs with hx
  · unfold I_integrand
    have hy0 : 0 ≤ x ^ 2 := sq_nonneg x
    have hy1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg hy0 K) (sub_nonneg.mpr (pow_le_one₀ hy0 hy1)))
        (sub_nonneg.mpr (pow_le_one₀ hy0 hy1)))
      (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hy0 hy1)) (sub_nonneg.mpr (pow_le_one₀ hy0 hy1)))
  · exact le_rfl

private lemma integral_lower_poly (M K : ℕ) (hKM : K < M) :
    let k := 2 * K + 1
    let Q := (M - K) / k
    (1 / (k : ℝ)) * (2 * H_odd Q - H_odd (2 * Q)) ≤ ∫ x in (0 : ℝ)..1, I_integrand M K x := by
  dsimp only
  set k := 2 * K + 1
  set Q := (M - K) / k
  have hk : 0 < k := by omega
  let P : ℝ → ℝ := fun x =>
    ∑ n ∈ range Q, (x ^ (2 * k * n + 2 * K) - x ^ (2 * k * (n + Q) + 2 * K))
  have hPint : IntervalIntegrable P volume 0 1 := by
    have hPeq : P = ∑ n ∈ range Q, fun x : ℝ => x ^ (2 * k * n + 2 * K) - x ^ (2 * k * (n + Q) + 2 * K) := by
      funext x; simp only [P, Finset.sum_apply]
    rw [hPeq]
    exact IntervalIntegrable.sum (range Q) fun n _ =>
      ((continuous_pow _).sub (continuous_pow _)).intervalIntegrable 0 1
  have hPval : (∫ x in (0 : ℝ)..1, P x) = (1 / (k : ℝ)) * (2 * H_odd Q - H_odd (2 * Q)) := by
    dsimp only [P]
    rw [intervalIntegral.integral_finsetSum]
    · have hterm : ∀ n ∈ range Q,
          (∫ x in (0 : ℝ)..1, (x ^ (2 * k * n + 2 * K) - x ^ (2 * k * (n + Q) + 2 * K))) =
            (1 / (k : ℝ)) *
              (1 / ((2 * n + 1 : ℕ) : ℝ) - 1 / ((2 * (n + Q) + 1 : ℕ) : ℝ)) := by
        intro n _
        rw [intervalIntegral.integral_sub ((continuous_pow _).intervalIntegrable 0 1)
            ((continuous_pow _).intervalIntegrable 0 1), integral_pow, integral_pow]
        simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
        have e1 : ((2 * k * n + 2 * K : ℕ) : ℝ) + 1 = (k : ℝ) * ((2 * n + 1 : ℕ) : ℝ) := by
          have : 2 * k * n + 2 * K + 1 = k * (2 * n + 1) := by dsimp [k]; ring
          exact_mod_cast this
        have e2 : ((2 * k * (n + Q) + 2 * K : ℕ) : ℝ) + 1 =
            (k : ℝ) * ((2 * (n + Q) + 1 : ℕ) : ℝ) := by
          have : 2 * k * (n + Q) + 2 * K + 1 = k * (2 * (n + Q) + 1) := by dsimp [k]; ring
          exact_mod_cast this
        rw [e1, e2]
        have hkR : (k : ℝ) ≠ 0 := by positivity
        have h1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((2 * (n + Q) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hkR, h1, h2]
      rw [sum_congr rfl hterm, ← mul_sum, sum_sub_distrib]
      congr 1
      unfold H_odd
      rw [show 2 * Q = Q + Q by ring, sum_range_add]
      have hshift : (∑ n ∈ range Q, (1 : ℝ) / ((2 * (n + Q) + 1 : ℕ) : ℝ)) =
          ∑ n ∈ range Q, (1 : ℝ) / ((2 * (Q + n) + 1 : ℕ) : ℝ) := by
        apply sum_congr rfl; intro n _; congr 2; omega
      rw [hshift]
      ring
    · intro n _
      exact ((continuous_pow _).sub (continuous_pow _)).intervalIntegrable 0 1
  rw [← hPval]
  have hab : (0 : ℝ) ≤ 1 := by norm_num
  have hpt : ∀ x ∈ Set.Ioo (0 : ℝ) 1, P x ≤ I_integrand M K x := by
    intro x hx
    have hy0 : 0 ≤ x ^ 2 := sq_nonneg x
    have hy1 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    set y : ℝ := x ^ 2
    have h1yk : 0 < 1 - y ^ k := sub_pos.mpr (pow_lt_one₀ hy0 hy1 hk.ne')
    have h1ym : 0 < 1 - y ^ (2 * M + 1) :=
      sub_pos.mpr (pow_lt_one₀ hy0 hy1 (by omega : 2 * M + 1 ≠ 0))
    have h1ym_le : 1 - y ^ (2 * M + 1) ≤ 1 := by linarith [pow_nonneg hy0 (2 * M + 1)]
    have hQk_le : Q * k ≤ M - K := Nat.div_mul_le_self (M - K) k
    have hQ1 : 1 - y ^ (Q * k) ≤ 1 - y ^ (M - K) :=
      sub_le_sub_left (pow_le_pow_of_le_one hy0 hy1.le hQk_le) 1
    have hQ2 : 1 - y ^ (Q * k) ≤ 1 - y ^ (M + K + 1) :=
      sub_le_sub_left (pow_le_pow_of_le_one hy0 hy1.le (by omega)) 1
    have hQnn : 0 ≤ 1 - y ^ (Q * k) := sub_nonneg.mpr (pow_le_one₀ hy0 hy1.le)
    have hgeom : (1 - y ^ k) * ∑ n ∈ range Q, (y ^ k) ^ n = 1 - y ^ (Q * k) := by
      have h := mul_geom_sum (y ^ k) Q
      have hpow : (y ^ k) ^ Q = y ^ (Q * k) := by rw [← pow_mul, mul_comm]
      rw [hpow] at h
      linarith
    have hPeq : P x = y ^ K * (1 - y ^ (Q * k)) * (1 - y ^ (Q * k)) / (1 - y ^ k) := by
      rw [eq_div_iff h1yk.ne']
      dsimp only [P]
      have hrew : (∑ n ∈ range Q, (x ^ (2 * k * n + 2 * K) - x ^ (2 * k * (n + Q) + 2 * K))) =
          y ^ K * (1 - y ^ (Q * k)) * ∑ n ∈ range Q, (y ^ k) ^ n := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        dsimp only [y]
        have e1 : (x ^ 2) ^ K * ((x ^ 2) ^ k) ^ n = x ^ (2 * k * n + 2 * K) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
        have e2 : (x ^ 2) ^ K * (x ^ 2) ^ (Q * k) * ((x ^ 2) ^ k) ^ n =
            x ^ (2 * k * (n + Q) + 2 * K) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
        calc
          x ^ (2 * k * n + 2 * K) - x ^ (2 * k * (n + Q) + 2 * K)
              = (x ^ 2) ^ K * ((x ^ 2) ^ k) ^ n -
                  (x ^ 2) ^ K * (x ^ 2) ^ (Q * k) * ((x ^ 2) ^ k) ^ n := by rw [e1, e2]
          _ = (x ^ 2) ^ K * (1 - (x ^ 2) ^ (Q * k)) * ((x ^ 2) ^ k) ^ n := by ring
      rw [hrew]
      calc
        y ^ K * (1 - y ^ (Q * k)) * (∑ n ∈ range Q, (y ^ k) ^ n) * (1 - y ^ k)
            = y ^ K * (1 - y ^ (Q * k)) * ((1 - y ^ k) * ∑ n ∈ range Q, (y ^ k) ^ n) := by ring
        _ = y ^ K * (1 - y ^ (Q * k)) * (1 - y ^ (Q * k)) := by rw [hgeom]
    rw [hPeq]
    unfold I_integrand
    change y ^ K * (1 - y ^ (Q * k)) * (1 - y ^ (Q * k)) / (1 - y ^ k) ≤
      y ^ K * (1 - y ^ (M - K)) * (1 - y ^ (M + K + 1)) / ((1 - y ^ (2 * M + 1)) * (1 - y ^ k))
    have hnum : y ^ K * (1 - y ^ (Q * k)) * (1 - y ^ (Q * k)) ≤
        y ^ K * (1 - y ^ (M - K)) * (1 - y ^ (M + K + 1)) := by
      have hsq := mul_le_mul hQ1 hQ2 hQnn (hQnn.trans hQ1)
      have := mul_le_mul_of_nonneg_left hsq (pow_nonneg hy0 K)
      simpa only [mul_assoc] using this
    have hden_le : (1 - y ^ (2 * M + 1)) * (1 - y ^ k) ≤ 1 - y ^ k := by
      nlinarith
    calc
      y ^ K * (1 - y ^ (Q * k)) * (1 - y ^ (Q * k)) / (1 - y ^ k)
          ≤ y ^ K * (1 - y ^ (M - K)) * (1 - y ^ (M + K + 1)) / (1 - y ^ k) :=
            div_le_div_of_nonneg_right hnum h1yk.le
      _ ≤ y ^ K * (1 - y ^ (M - K)) * (1 - y ^ (M + K + 1)) /
            ((1 - y ^ (2 * M + 1)) * (1 - y ^ k)) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg (pow_nonneg hy0 K) (hQnn.trans hQ1)) (hQnn.trans hQ2))
              (mul_pos h1ym h1yk) hden_le
  have hP_ae : P ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] I_integrand M K := by
    change ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1), P x ≤ I_integrand M K x
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx1 hxIoc
    exact hpt x ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hx1⟩
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact integral_mono_ae hPint.1 (I_integrand_integrable M K).1 hP_ae

private lemma log_le_dyadic {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Real.log t ≤ (m : ℝ) * (69315 / 100000 : ℝ) + (t / (2 : ℝ) ^ m - 1) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdiv : t = (2 : ℝ) ^ m * (t / (2 : ℝ) ^ m) := by field_simp [h2.ne']
  conv_lhs => rw [hdiv]
  rw [Real.log_mul h2.ne' (div_pos ht h2).ne', Real.log_pow]
  have hlog2 : Real.log 2 < 69315 / 100000 := by linarith [Real.log_two_lt_d9]
  have hsub := Real.log_le_sub_one_of_pos (div_pos ht h2)
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

private lemma term_lower_bound (M K : ℕ) (hM : 50000 ≤ M) (hK : K ∈ Ico 1 13) :
    let k : ℝ := ((2 * K + 1 : ℕ) : ℝ)
    let m := dyadicExp K
    let ub : ℝ := (m : ℝ) * (69315 / 100000 : ℝ) + ((2002 / 1000 : ℝ) * k / (2 : ℝ) ^ m - 1)
    ((9999 / 10000 : ℝ) * (1 / k ^ 2) * (1 - ub / 12)) *
        ((8 * ((2 * M + 1 : ℕ) : ℝ) / Real.pi ^ 2) * H_odd M) ≤
      (4 / Real.pi) *
        (Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
          ∫ x in (0 : ℝ)..1, I_integrand M K x) := by
  dsimp only
  obtain ⟨hK1, hK13⟩ := mem_Ico.mp hK
  have hKM : K < M := by omega
  set kN := 2 * K + 1
  set k : ℝ := (kN : ℝ)
  set p : ℝ := ((2 * M + 1 : ℕ) : ℝ)
  set Q := (M - K) / kN
  set m := dyadicExp K
  set ub : ℝ := (m : ℝ) * (69315 / 100000 : ℝ) + ((2002 / 1000 : ℝ) * k / (2 : ℝ) ^ m - 1)
  have hkN : 3 ≤ kN := by omega
  have hkN_le : kN ≤ 25 := by omega
  have hQ1 : 1 ≤ Q := by
    have : kN ≤ M - K := by omega
    exact Nat.div_pos this (by omega)
  have hQ_le_M : Q ≤ M := (Nat.div_le_self (M - K) kN).trans (Nat.sub_le M K)
  have hM_bound : 2 * (M : ℝ) / (Q : ℝ) ≤ (2002 / 1000 : ℝ) * k := by
    have hdiv : kN * Q + (M - K) % kN = M - K := by
      simpa [Q] using Nat.div_add_mod (M - K) kN
    have hmod : (M - K) % kN ≤ kN - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
    have hkQ : M - 36 ≤ kN * Q := by omega
    have hkQ_R : (M : ℝ) - 36 ≤ k * (Q : ℝ) := by
      have : (M - 36 : ℕ) ≤ kN * Q := hkQ
      have hcast : ((M - 36 : ℕ) : ℝ) ≤ ((kN * Q : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega : 36 ≤ M), Nat.cast_mul] at hcast
      simpa [k] using hcast
    have hMR : (50000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
    have hkR : (0 : ℝ) < k := by positivity
    rw [div_le_iff₀ hQR]
    nlinarith
  have hlog_Q : Real.log (2 * (M : ℝ) / (Q : ℝ)) ≤ ub := by
    have hpos1 : 0 < 2 * (M : ℝ) / (Q : ℝ) := by positivity
    have hpos2 : 0 < (2002 / 1000 : ℝ) * k := by positivity
    exact (Real.log_le_log hpos1 hM_bound).trans (log_le_dyadic hpos2 m)
  have hH_diff1 : H_odd M - H_odd Q ≤ (1 / 2 : ℝ) * Real.log ((M : ℝ) / (Q : ℝ)) :=
    H_odd_sub_le_half_log Q M hQ1 hQ_le_M
  have hH_diff2 : H_odd (2 * Q) - H_odd Q ≤ (1 / 2 : ℝ) * Real.log 2 := by
    have h := H_odd_sub_le_half_log Q (2 * Q) hQ1 (by omega)
    have hQ0 : (Q : ℝ) ≠ 0 := by positivity
    have he : ((2 * Q : ℕ) : ℝ) / (Q : ℝ) = 2 := by push_cast; field_simp [hQ0]
    rwa [he] at h
  have hlog_add : Real.log ((M : ℝ) / (Q : ℝ)) + Real.log 2 = Real.log (2 * (M : ℝ) / (Q : ℝ)) := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    congr 1
    ring
  have hH_comb : H_odd M - (1 / 2 : ℝ) * ub ≤ 2 * H_odd Q - H_odd (2 * Q) := by
    linarith
  have hH6 : (6 : ℝ) < H_odd M := six_lt_H_odd M hM
  have hub_pos : 0 ≤ ub := by
    have h1 : (1 : ℝ) ≤ 2 * (M : ℝ) / (Q : ℝ) := by
      have : (Q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hQ_le_M
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact (Real.log_nonneg h1).trans hlog_Q
  have hfactor_le : (1 - ub / 12) * H_odd M ≤ 2 * H_odd Q - H_odd (2 * Q) := by
    nlinarith
  have hI_lb : (1 / k) * ((1 - ub / 12) * H_odd M) ≤ ∫ x in (0 : ℝ)..1, I_integrand M K x := by
    have hpoly := integral_lower_poly M K hKM
    dsimp only at hpoly
    exact (mul_le_mul_of_nonneg_left hfactor_le (by positivity : 0 ≤ 1 / k)).trans hpoly
  set x : ℝ := Real.pi * k / (2 * p)
  have hx0 : 0 < x := by positivity
  have hx_ub : x ≤ 1 / 100 := by
    dsimp [x, k, p]
    have hpi : Real.pi < 4 := by linarith [Real.pi_lt_four]
    have hk_le : (kN : ℝ) ≤ 25 := by exact_mod_cast hkN_le
    have hp_ge : (100001 : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 100001 ≤ 2 * M + 1 by omega)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hx_pi2 : x ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcot_lb : (9999 / 10000 : ℝ) * (2 * p / (Real.pi * k)) ≤ Real.cot x := by
    have h := cot_ge_inv_sub_half hx0 hx_pi2
    have hinv : 1 / x = 2 * p / (Real.pi * k) := by
      dsimp [x]; field_simp [Real.pi_ne_zero, show p ≠ 0 by positivity, show k ≠ 0 by positivity]
    have hxsq : x / 2 ≤ (1 / 10000 : ℝ) * (1 / x) := by
      rw [mul_one_div, le_div_iff₀ hx0]
      nlinarith
    rw [← hinv]
    linarith
  have h1ub_nn : 0 ≤ 1 - ub / 12 := by
    have hm6 : (m : ℝ) ≤ 6 := by
      have : m ≤ 6 := by dsimp [m, dyadicExp]; split_ifs <;> omega
      exact_mod_cast this
    have hk25 : k ≤ 25 := by dsimp only [k]; exact_mod_cast hkN_le
    have hk_div : (2002 / 1000 : ℝ) * k / (2 : ℝ) ^ m ≤ 4 := by
      dsimp [m, dyadicExp]
      split_ifs with c1 c2 c3
      · have : k ≤ 5 := by dsimp only [k]; exact_mod_cast (show kN ≤ 5 by omega)
        norm_num; linarith
      · have : k ≤ 9 := by dsimp only [k]; exact_mod_cast (show kN ≤ 9 by omega)
        norm_num; linarith
      · have : k ≤ 21 := by dsimp only [k]; exact_mod_cast (show kN ≤ 21 by omega)
        norm_num; linarith
      · norm_num; linarith
    dsimp [ub]
    nlinarith
  have hI_nn : 0 ≤ (1 / k) * ((1 - ub / 12) * H_odd M) := by positivity
  have hcot_nn : 0 ≤ Real.cot x := (by positivity : 0 ≤ (9999 / 10000 : ℝ) * (2 * p / (Real.pi * k))).trans hcot_lb
  have hprod := mul_le_mul hcot_lb hI_lb hI_nn hcot_nn
  have hscaled := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 4 / Real.pi)
  have he : (4 / Real.pi) * ((9999 / 10000 : ℝ) * (2 * p / (Real.pi * k)) *
      ((1 / k) * ((1 - ub / 12) * H_odd M))) =
      ((9999 / 10000 : ℝ) * (1 / k ^ 2) * (1 - ub / 12)) *
        ((8 * p / Real.pi ^ 2) * H_odd M) := by
    field_simp [Real.pi_ne_zero, show k ≠ 0 by positivity]
    ring
  rw [← he]
  exact hscaled

private lemma coeff_sum_ge_sixth :
    (1 / 6 : ℝ) ≤
      ∑ K ∈ Ico 1 13,
        (9999 / 10000 : ℝ) * (1 / ((2 * K + 1 : ℕ) : ℝ) ^ 2) *
          (1 - ((dyadicExp K : ℝ) * (69315 / 100000 : ℝ) +
            ((2002 / 1000 : ℝ) * ((2 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ dyadicExp K - 1)) / 12) := by
  have hIco : Ico 1 13 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  rw [hIco]
  norm_num [dyadicExp]

private lemma A_ge_sixth_C0 (M : ℕ) (hM : 50000 ≤ M) :
    (1 / 6 : ℝ) *
      ((2 / ((2 * M + 1 : ℕ) : ℝ)) *
        Real.cot (Real.pi / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
        (∑ s ∈ range M,
          Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))))) ≤
    (4 / Real.pi) *
      ∑ K ∈ Ico 1 M,
        Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
        ∫ x in (0 : ℝ)..1, I_integrand M K x := by
  have hC0 := C0_le_upper M (by omega)
  have hU_nn : 0 ≤ (8 * ((2 * M + 1 : ℕ) : ℝ) / Real.pi ^ 2) * H_odd M := by
    have h6 := six_lt_H_odd M hM
    positivity
  have hsub : Ico 1 13 ⊆ Ico 1 M := Ico_subset_Ico_right (by omega)
  have hsum_sub :
      (4 / Real.pi) *
        (∑ K ∈ Ico 1 13,
          Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
            ∫ x in (0 : ℝ)..1, I_integrand M K x) ≤
      (4 / Real.pi) *
        (∑ K ∈ Ico 1 M,
          Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
            ∫ x in (0 : ℝ)..1, I_integrand M K x) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro K hKM _
    have hKlt : K < M := (mem_Ico.mp hKM).2
    have harg_lt : Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ)) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have hkp : ((2 * K + 1 : ℕ) : ℝ) < ((2 * M + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * K + 1 < 2 * M + 1 by omega)
      nlinarith [Real.pi_pos]
    exact mul_nonneg (cot_nonneg_of_Ioo (by positivity) harg_lt) (I_integrand_nonneg M K)
  have h12 :
      (1 / 6 : ℝ) * ((8 * ((2 * M + 1 : ℕ) : ℝ) / Real.pi ^ 2) * H_odd M) ≤
      (4 / Real.pi) *
        (∑ K ∈ Ico 1 13,
          Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
            ∫ x in (0 : ℝ)..1, I_integrand M K x) := by
    calc
      (1 / 6 : ℝ) * ((8 * ((2 * M + 1 : ℕ) : ℝ) / Real.pi ^ 2) * H_odd M)
          ≤ (∑ K ∈ Ico 1 13,
              (9999 / 10000 : ℝ) * (1 / ((2 * K + 1 : ℕ) : ℝ) ^ 2) *
                (1 - ((dyadicExp K : ℝ) * (69315 / 100000 : ℝ) +
                  ((2002 / 1000 : ℝ) * ((2 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ dyadicExp K - 1)) / 12)) *
              ((8 * ((2 * M + 1 : ℕ) : ℝ) / Real.pi ^ 2) * H_odd M) :=
            mul_le_mul_of_nonneg_right coeff_sum_ge_sixth hU_nn
      _ = ∑ K ∈ Ico 1 13,
            ((9999 / 10000 : ℝ) * (1 / ((2 * K + 1 : ℕ) : ℝ) ^ 2) *
              (1 - ((dyadicExp K : ℝ) * (69315 / 100000 : ℝ) +
                ((2002 / 1000 : ℝ) * ((2 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ dyadicExp K - 1)) / 12)) *
              ((8 * ((2 * M + 1 : ℕ) : ℝ) / Real.pi ^ 2) * H_odd M) := sum_mul _ _ _
      _ ≤ ∑ K ∈ Ico 1 13,
            (4 / Real.pi) *
              (Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
                ∫ x in (0 : ℝ)..1, I_integrand M K x) :=
            sum_le_sum (fun K hK => term_lower_bound M K hM hK)
      _ = (4 / Real.pi) *
            (∑ K ∈ Ico 1 13,
              Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
                ∫ x in (0 : ℝ)..1, I_integrand M K x) := (mul_sum _ _ _).symm
  exact (mul_le_mul_of_nonneg_left hC0 (by norm_num)).trans (h12.trans hsum_sub)

end OMA.P_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1_H1

open OMA.P_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro M hM
  have hC0 := C0_gt_log M hM
  have hA := A_ge_sixth_C0 M hM
  unfold I_integrand at hA
  have hcoeff : (14 / (3 * Real.pi ^ 2)) * ((2 * M + 1 : ℕ) : ℝ) * Real.log ((2 * M + 1 : ℕ) : ℝ) =
      (7 / 6 : ℝ) * ((4 / Real.pi ^ 2) * ((2 * M + 1 : ℕ) : ℝ) * Real.log ((2 * M + 1 : ℕ) : ℝ)) := by
    ring
  linarith [hC0, hA, hcoeff]
