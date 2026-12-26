import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Metric Set FourierTransform
open scoped ContDiff FourierTransform RealInnerProductSpace

private theorem exists_window (n : ℕ) :
    ∃ W : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, 1 ≤ ‖W x‖) ∧
      Function.support (𝓕⁻ (W : EuclideanSpace ℝ (Fin n) → ℂ)) ⊆ closedBall 0 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  let k : ℝ → ℂ := fun t => (Real.fourierChar t : ℂ)
  have hk : Continuous k := continuous_subtype_val.comp Real.continuous_fourierChar
  have hk0 : k 0 = 1 := by simp [k]
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hk.continuousAt (1 / 2) (by norm_num)
  let ε := min δ 1
  have hε : 0 < ε := lt_min hδ zero_lt_one
  let b : ContDiffBump (0 : E) :=
    ⟨ε / 2, ε, by positivity, by linarith⟩
  have hbpos : 0 < ∫ y : E, b y := by
    refine b.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      b.hasCompactSupport (fun y => b.nonneg' y) (x := 0) ?_
    rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
    exact one_ne_zero
  let a : ℝ := 2 / (∫ y : E, b y)
  have ha : 0 < a := div_pos (by norm_num) hbpos
  let h : E → ℂ := fun y => ↑(a * b y)
  have hh_support : Function.support h ⊆ Function.support b := by
    intro y hy
    contrapose! hy
    simp only [Function.mem_support, not_ne_iff] at hy ⊢
    simp [h, hy]
  have hh_cd : ContDiff ℝ ∞ h := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul b.contDiff)
  let H : SchwartzMap E ℂ := (b.hasCompactSupport.mono hh_support).toSchwartzMap hh_cd
  let W : SchwartzMap E ℂ := 𝓕 H
  refine ⟨W, ?_, ?_⟩
  · intro x hx
    have hx' : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
    let K : E → ℂ := fun y => k (-⟪y, x⟫) * h y
    have hK : Integrable K := by
      have hc : Continuous K :=
        (hk.comp ((continuous_id.inner (continuous_const : Continuous (fun _ : E => x))).neg)).mul
          hh_cd.continuous
      refine hc.integrable_of_hasCompactSupport ?_
      exact (b.hasCompactSupport.mono hh_support).mul_left
    have hreal : (W x).re = ∫ y : E, (K y).re := by
      change Complex.reCLM (W x) = _
      rw [show W x = ∫ y : E, K y by
        change 𝓕 H x = _
        rw [SchwartzMap.fourier_coe, Real.fourier_eq]
        rfl]
      exact (Complex.reCLM.integral_comp_comm hK).symm
    have hpoint (y : E) : (a / 2) * b y ≤ (K y).re := by
      by_cases hy : y ∈ Function.support b
      · have hy' : ‖y‖ < ε := by
          rw [b.support_eq, mem_ball, dist_zero_right] at hy
          exact hy
        have ht : dist (-⟪y, x⟫) 0 < δ := by
          rw [dist_zero_right, Real.norm_eq_abs, abs_neg]
          refine (abs_real_inner_le_norm y x).trans_lt ?_
          exact ((mul_le_mul_of_nonneg_left hx'.le (norm_nonneg y)).trans_eq (mul_one _)).trans_lt
            (hy'.trans_le (min_le_left _ _))
        have hhnear := hnear ht
        rw [hk0, dist_eq_norm] at hhnear
        have hre := Complex.abs_re_le_norm (k (-⟪y, x⟫) - 1)
        simp only [Complex.sub_re, Complex.one_re] at hre
        have hhalf : (1 / 2 : ℝ) ≤ (k (-⟪y, x⟫)).re := by
          linarith [(neg_le_abs ((k (-⟪y, x⟫)).re - 1)).trans hre]
        calc
          _ = (1 / 2) * (a * b y) := by ring
          _ ≤ (k (-⟪y, x⟫)).re * (a * b y) :=
            mul_le_mul_of_nonneg_right hhalf (mul_nonneg ha.le (b.nonneg' y))
          _ = (K y).re := by simp [K, h, Complex.mul_re]
      · have hb : b y = 0 := by simpa [Function.mem_support] using hy
        simp [K, h, hb]
    have hbint : Integrable (fun y : E => b y) :=
      b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    have hcomp := integral_mono (hbint.const_mul (a / 2))
      (Complex.reCLM.integrable_comp hK) hpoint
    have hmass : (∫ y : E, (a / 2) * b y) = 1 := by
      rw [integral_const_mul]
      dsimp [a]
      field_simp [hbpos.ne']
    change (∫ y : E, (a / 2) * b y) ≤ ∫ y : E, (K y).re at hcomp
    rw [hmass, ← hreal] at hcomp
    exact hcomp.trans (Complex.re_le_norm _)
  · change Function.support (𝓕⁻ (W : E → ℂ)) ⊆ closedBall (0 : E) 1
    rw [← SchwartzMap.fourierInv_coe, show 𝓕⁻ W = H by exact fourierInv_fourier_eq H]
    exact hh_support.trans (by
      rw [b.support_eq]
      exact ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_right _ _)))

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := exists_window
