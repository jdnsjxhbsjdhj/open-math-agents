import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2

open Complex Filter Topology

private theorem hasDerivAt_primitive_on_ball {c : ℕ → ℂ}
    (hc : ∀ r : ℝ, 0 < r → r < 1 → Summable (fun n : ℕ => ‖c n‖ * r ^ n))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun z : ℂ => ∑' n : ℕ, (c n / ((n : ℂ) + 1)) * z ^ (n + 1))
      (∑' n : ℕ, c n * w ^ n) w := by
  have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  set r : ℝ := (‖w‖ + 1) / 2 with hr_def
  have hr_pos : 0 < r := by rw [hr_def]; linarith [norm_nonneg w]
  have hr_lt1 : r < 1 := by rw [hr_def]; linarith
  have hw_mem_r : w ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, hr_def]
    linarith
  have h0_mem_r : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr_pos
  have hu : Summable (fun n : ℕ => ‖c n‖ * r ^ n) := hc r hr_pos hr_lt1
  have hterm_deriv : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
      HasDerivAt (fun z : ℂ => (c n / ((n : ℂ) + 1)) * z ^ (n + 1)) (c n * y ^ n) y := by
    intro n y _
    have hpow : HasDerivAt (fun z : ℂ => z ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * y ^ n) y :=
      hasDerivAt_pow (n + 1) y
    have hmul := hpow.const_mul (c n / ((n : ℂ) + 1))
    have hn_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hsimp : (c n / ((n : ℂ) + 1)) * (((n + 1 : ℕ) : ℂ) * y ^ n) = c n * y ^ n := by
      push_cast
      field_simp [hn_ne]
    rwa [hsimp] at hmul
  have hterm_bound : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
      ‖c n * y ^ n‖ ≤ ‖c n‖ * r ^ n := by
    intro n y hy
    have hy_lt : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy_lt.le n) (norm_nonneg _)
  have hsum0 : Summable (fun n : ℕ => (c n / ((n : ℂ) + 1)) * (0 : ℂ) ^ (n + 1)) := by
    have hzero : (fun n : ℕ => (c n / ((n : ℂ) + 1)) * (0 : ℂ) ^ (n + 1)) = fun _ => 0 := by
      funext n
      simp
    rw [hzero]
    exact summable_zero
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hterm_deriv hterm_bound h0_mem_r hsum0 hw_mem_r

end OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro g c hg_diff hg0 hc_sum hlocal w hw_norm
  set B : Set ℂ := Metric.ball (0 : ℂ) 1
  set S : ℂ → ℂ := fun z => ∑' n : ℕ, c n * z ^ n
  set H : ℂ → ℂ := fun z => ∑' n : ℕ, (c n / ((n : ℂ) + 1)) * z ^ (n + 1)
  have hH_deriv : ∀ z ∈ B, HasDerivAt H (S z) z := fun z hz =>
    OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2.hasDerivAt_primitive_on_ball hc_sum hz
  have hH_diff : DifferentiableOn ℂ H B :=
    fun z hz => (hH_deriv z hz).differentiableAt.differentiableWithinAt
  have hH_ana : AnalyticOnNhd ℂ H B :=
    (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hH_diff
  have hS_eq_deriv : B.EqOn (deriv H) S := fun z hz => (hH_deriv z hz).deriv
  have hS_ana : AnalyticOnNhd ℂ S B := (hH_ana.deriv).congr Metric.isOpen_ball hS_eq_deriv
  have hg_ana : AnalyticOnNhd ℂ g B :=
    (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hg_diff
  have hSg_ana : AnalyticOnNhd ℂ (fun z => S z * g z) B := hS_ana.mul hg_ana
  have hdg_ana : AnalyticOnNhd ℂ (deriv g) B := hg_ana.deriv
  obtain ⟨δ, hδ_pos, hδ_eq⟩ := hlocal
  have hev : (fun z => S z * g z) =ᶠ[nhds (0 : ℂ)] deriv g := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hδ_pos) ?_
    intro z hz
    have hz_norm : ‖z‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact hδ_eq z hz_norm
  have h0_mem : (0 : ℂ) ∈ B := Metric.mem_ball_self zero_lt_one
  have hEqOn : B.EqOn (fun z => S z * g z) (deriv g) :=
    hSg_ana.eqOn_of_preconnected_of_eventuallyEq hdg_ana (convex_ball (0 : ℂ) 1).isPreconnected h0_mem hev
  set q : ℂ → ℂ := fun z => g z * Complex.exp (-H z)
  have hq_deriv : ∀ z ∈ B, HasDerivAt q 0 z := by
    intro z hz
    have hgz : HasDerivAt g (deriv g z) z :=
      (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    have hHz : HasDerivAt H (S z) z := hH_deriv z hz
    have hexp : HasDerivAt (fun t : ℂ => Complex.exp (-H t)) (Complex.exp (-H z) * (-S z)) z :=
      (Complex.hasDerivAt_exp (-H z)).comp z hHz.neg
    have hmul := hgz.mul hexp
    have hzero : deriv g z * Complex.exp (-H z) + g z * (Complex.exp (-H z) * (-S z)) = 0 := by
      have hode : S z * g z = deriv g z := hEqOn hz
      rw [← hode]
      ring
    rwa [hzero] at hmul
  have hq_diff : DifferentiableOn ℂ q B :=
    fun z hz => (hq_deriv z hz).differentiableAt.differentiableWithinAt
  have hq_dzero : B.EqOn (deriv q) 0 := fun z hz => (hq_deriv z hz).deriv
  have hw_mem : w ∈ B := by simpa [B, Metric.mem_ball, dist_zero_right] using hw_norm
  have hqw_eq_q0 : q w = q 0 :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      hq_diff hq_dzero hw_mem h0_mem
  have hH0 : H 0 = 0 := by
    dsimp only [H]
    simp
  have hq0 : q 0 = g 0 := by
    dsimp only [q]
    rw [hH0, neg_zero, Complex.exp_zero, mul_one]
  intro hgw0
  have hqw0 : q w = 0 := by
    dsimp only [q]
    rw [hgw0, zero_mul]
  rw [hqw0, hq0] at hqw_eq_q0
  exact hg0 hqw_eq_q0.symm
