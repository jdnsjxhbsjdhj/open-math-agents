import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1

open Complex Filter Topology

private theorem primitive_ne_one {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro heq
  have hc : χ.conductor = 1 :=
    DirichletCharacter.eq_one_iff_conductor_eq_one.mp heq
  have hp : χ.conductor = d := hχ
  omega

private theorem cayley_differentiableOn_ball {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) :
    DifferentiableOn ℂ (fun w : ℂ => χ.completedLFunction (1 - w)⁻¹) (Metric.ball (0 : ℂ) 1) := by
  have hne : χ ≠ 1 := primitive_ne_one hd hχ
  have hcomp : Differentiable ℂ (DirichletCharacter.completedLFunction χ) :=
    DirichletCharacter.differentiable_completedLFunction hne
  intro w hw
  have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hsub_ne : (1 : ℂ) - w ≠ 0 := by
    intro h0
    have hw1 : w = 1 := by linear_combination -h0
    rw [hw1, norm_one] at hw_lt
    exact lt_irrefl (1 : ℝ) hw_lt
  have hinv : DifferentiableAt ℂ (fun z : ℂ => (1 - z)⁻¹) w :=
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv hsub_ne
  exact (hcomp ((1 - w)⁻¹)).comp w hinv |>.differentiableWithinAt

private theorem cayley_zero_ne_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) (hEven : χ.Even) :
    χ.completedLFunction (1 - (0 : ℂ))⁻¹ ≠ 0 := by
  have hne : χ ≠ 1 := primitive_ne_one hd hχ
  have hd1 : d ≠ 1 := by omega
  have hL1 : χ.LFunction 1 = χ.completedLFunction 1 / χ.gammaFactor 1 :=
    DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 1 (Or.inr hd1)
  rw [hEven.gammaFactor_def 1, Complex.Gammaℝ_one, div_one] at hL1
  have hne1 : χ.LFunction 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hne
  simpa [sub_zero, inv_one, ← hL1] using hne1

private theorem exists_real_pos_ofReal_lt {r : ENNReal} (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ENNReal.ofReal ρ < r := by
  by_cases htop : r = ⊤
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [htop]
    exact ENNReal.ofReal_lt_top
  · have hpos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' htop
    refine ⟨r.toReal / 2, by linarith, ?_⟩
    have hlt : r.toReal / 2 < r.toReal := by linarith
    have hof : ENNReal.ofReal (r.toReal / 2) < ENNReal.ofReal r.toReal :=
      ENNReal.ofReal_lt_ofReal_iff hpos |>.mpr hlt
    rwa [ENNReal.ofReal_toReal htop] at hof

end OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro d _ hd χ hχ hEven
  dsimp only
  set g : ℂ → ℂ := fun w => χ.completedLFunction (1 - w)⁻¹
  set F : ℂ → ℂ := fun w => deriv g w / g w
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1.cayley_differentiableOn_ball hd hχ
  have hg_ana_on : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) :=
    (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hg_diff
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hg_ana0 : AnalyticAt ℂ g 0 := hg_ana_on 0 h0_mem
  have hg0 : g 0 ≠ 0 :=
    OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1.cayley_zero_ne_zero hd hχ hEven
  have hg_cont0 : ContinuousAt g 0 := hg_ana0.continuousAt
  have hne_nhds : ∀ᶠ w in nhds (0 : ℂ), g w ≠ 0 := hg_cont0.eventually_ne hg0
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ne⟩ := Metric.eventually_nhds_iff.mp hne_nhds
  have hF_ana0 : AnalyticAt ℂ F 0 := hg_ana0.deriv.div hg_ana0 hg0
  have hps : HasFPowerSeriesAt F
      (FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ => iteratedDeriv n F 0 / (n.factorial : ℂ))) 0 :=
    hF_ana0.hasFPowerSeriesAt
  obtain ⟨r, hpr⟩ := hps
  obtain ⟨δ₂, hδ₂_pos, hδ₂_lt⟩ :=
    OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1.exists_real_pos_ofReal_lt hpr.r_pos
  set δ : ℝ := min 1 (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁_pos hδ₂_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le1' : δ ≤ δ₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le2' : δ ≤ δ₂ := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨δ, hδ_pos, hδ_le1, fun w hw => ?_⟩
  have hgw_ne : g w ≠ 0 := by
    apply hδ₁_ne
    rw [dist_zero_right]
    exact lt_of_lt_of_le hw hδ_le1'
  have hw_eball : w ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    have h1 : ENNReal.ofReal ‖w‖ ≤ ENNReal.ofReal δ₂ :=
      ENNReal.ofReal_le_ofReal (le_trans (le_of_lt hw) hδ_le2')
    exact lt_of_le_of_lt h1 hδ₂_lt
  have hsum_raw := hpr.hasSum hw_eball
  rw [zero_add] at hsum_raw
  have hsum : HasSum (fun n : ℕ => (iteratedDeriv n F 0 / (n.factorial : ℂ)) * w ^ n) (F w) := by
    refine hsum_raw.congr_fun fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  exact ⟨hgw_ne, hsum⟩
