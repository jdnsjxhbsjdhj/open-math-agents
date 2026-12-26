import OMAStatements.S_mo_73010
import Mathlib

open OMA.S_mo_73010

private lemma osc_bound (a b : ℝ) (f f' : ℝ → ℝ) (hab : a < b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hcf' : ContinuousOn f' (Set.Icc a b)) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      (f x - f y) ^ 2 ≤ (b - a) * ∫ t in a..b, f' t ^ 2 := by
  have hle : ∀ u v, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      (f v - f u) ^ 2 ≤ (b - a) * ∫ t in a..b, f' t ^ 2 := by
    intro u v hu hv huv
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
    have hif' : IntervalIntegrable f' MeasureTheory.volume u v :=
      (hcf'.mono hsub).intervalIntegrable_of_Icc huv
    have hif2 : IntervalIntegrable (fun t => f' t ^ 2) MeasureTheory.volume u v :=
      ((hcf'.mono hsub).pow 2).intervalIntegrable_of_Icc huv
    have hftc : f v - f u = ∫ t in u..v, f' t := by
      symm
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f)
        (fun t ht => hd t (hsub (by rwa [Set.uIcc_of_le huv] at ht))) hif'
    rw [hftc]
    have hcs : (∫ t in u..v, f' t) ^ 2 ≤ (v - u) * ∫ t in u..v, f' t ^ 2 := by
      by_cases heq : u = v
      · subst heq; simp
      · have hvu : 0 < v - u := sub_pos.mpr (lt_of_le_of_ne huv heq)
        set m : ℝ := (v - u)⁻¹ * ∫ t in u..v, f' t
        have hnn : 0 ≤ ∫ t in u..v, (f' t - m) ^ 2 :=
          intervalIntegral.integral_nonneg huv fun t _ => sq_nonneg _
        have hexp : (fun t => (f' t - m) ^ 2) =
            fun t => f' t ^ 2 - (2 * m) * f' t + m ^ 2 := by ext t; ring
        rw [hexp,
            intervalIntegral.integral_add (hif2.sub (hif'.const_mul (2 * m)))
              (intervalIntegrable_const (μ := MeasureTheory.volume)),
            intervalIntegral.integral_sub hif2 (hif'.const_mul (2 * m)),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnn
        simp only [smul_eq_mul] at hnn
        have hm_eq : (v - u) * m = ∫ t in u..v, f' t := mul_inv_cancel_left₀ hvu.ne' _
        nlinarith
    have hmono : ∫ t in u..v, f' t ^ 2 ≤ ∫ t in a..b, f' t ^ 2 := by
      have hi_au := ((hcf'.mono (Set.Icc_subset_Icc le_rfl (le_trans huv hv.2))).pow 2).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hu.1
      have hi_vb := ((hcf'.mono (Set.Icc_subset_Icc (le_trans hu.1 huv) le_rfl)).pow 2).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hv.2
      have h1 := intervalIntegral.integral_add_adjacent_intervals hi_au hif2
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hi_au.trans hif2) hi_vb
      simp only [Pi.pow_apply] at h1 h2
      have hnn1 : 0 ≤ ∫ t in a..u, f' t ^ 2 :=
        intervalIntegral.integral_nonneg hu.1 fun t _ => sq_nonneg _
      have hnn2 : 0 ≤ ∫ t in v..b, f' t ^ 2 :=
        intervalIntegral.integral_nonneg hv.2 fun t _ => sq_nonneg _
      linarith
    have hnn_int : 0 ≤ ∫ t in a..b, f' t ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun t _ => sq_nonneg _
    have hlen : v - u ≤ b - a := by linarith [hu.1, hv.2]
    nlinarith
  intro x hx y hy
  rcases le_or_gt y x with hyx | hxy
  · exact hle y x hy hx hyx
  · rw [show (f x - f y) ^ 2 = (f y - f x) ^ 2 by ring]
    exact hle x y hx hy hxy.le

theorem OMA.solution : type_of% @OMA.S_mo_73010.main := by
  refine ⟨osc_bound, ?_, ?_, ?_, by norm_num⟩
  · -- (2) Sup and L^2 Poincare-Wirtinger inequalities
    intro a b f f' hab hd hcf hcf'
    dsimp only
    set E : ℝ := ∫ t in a..b, f' t ^ 2
    set fbar : ℝ := (b - a)⁻¹ * ∫ t in a..b, f t
    have hba : 0 < b - a := sub_pos.mpr hab
    have hEnn : 0 ≤ E := intervalIntegral.integral_nonneg hab.le fun t _ => sq_nonneg _
    have hsup_sq : ∀ x ∈ Set.Icc a b, (f x - fbar) ^ 2 ≤ (b - a) * E := fun x hx => by
      have hdiff_eq : f x - fbar = (b - a)⁻¹ * ∫ y in a..b, (f x - f y) := by
        rw [intervalIntegral.integral_sub (intervalIntegrable_const (μ := MeasureTheory.volume))
              (hcf.intervalIntegrable_of_Icc hab.le),
            intervalIntegral.integral_const]
        simp only [smul_eq_mul, fbar]
        field_simp [hba.ne']
      rw [hdiff_eq]
      have habs_le : ∀ y ∈ Set.Icc a b, |f x - f y| ≤ Real.sqrt ((b - a) * E) := fun y hy => by
        have hsq := osc_bound a b f f' hab hd hcf' x hx y hy
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq
      have habs_int : |∫ y in a..b, (f x - f y)| ≤ (b - a) * Real.sqrt ((b - a) * E) := by
        calc |∫ y in a..b, (f x - f y)|
            ≤ ∫ y in a..b, |f x - f y| := by
              simpa using intervalIntegral.abs_integral_le_integral_abs hab.le
          _ ≤ ∫ _ in a..b, Real.sqrt ((b - a) * E) :=
              intervalIntegral.integral_mono_on hab.le
                (((continuousOn_const.sub hcf).abs).intervalIntegrable_of_Icc hab.le)
                (intervalIntegrable_const (μ := MeasureTheory.volume)) habs_le
          _ = (b - a) * Real.sqrt ((b - a) * E) := by
              rw [intervalIntegral.integral_const]; simp [smul_eq_mul]
      have hfinal : |(b - a)⁻¹ * ∫ y in a..b, (f x - f y)| ≤ Real.sqrt ((b - a) * E) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hba)]
        calc (b - a)⁻¹ * |∫ y in a..b, (f x - f y)|
            ≤ (b - a)⁻¹ * ((b - a) * Real.sqrt ((b - a) * E)) :=
              mul_le_mul_of_nonneg_left habs_int (inv_nonneg.mpr hba.le)
          _ = Real.sqrt ((b - a) * E) := by field_simp [hba.ne']
      calc ((b - a)⁻¹ * ∫ y in a..b, (f x - f y)) ^ 2
          = |(b - a)⁻¹ * ∫ y in a..b, (f x - f y)| ^ 2 := (sq_abs _).symm
        _ ≤ Real.sqrt ((b - a) * E) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hfinal 2
        _ = (b - a) * E := Real.sq_sqrt (mul_nonneg hba.le hEnn)
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hsup_sq x hx)
    · calc ∫ x in a..b, (f x - fbar) ^ 2
          ≤ ∫ _ in a..b, (b - a) * E :=
            intervalIntegral.integral_mono_on hab.le
              (((hcf.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc hab.le)
              (intervalIntegrable_const (μ := MeasureTheory.volume)) hsup_sq
        _ = (b - a) ^ 2 * E := by
            rw [intervalIntegral.integral_const]; simp [smul_eq_mul]; ring
  · -- (3) Zero-energy constancy stability
    intro a b f f' hab hd hcf' hzero x hx
    have hsq := osc_bound a b f f' hab hd hcf' x hx a ⟨le_rfl, hab.le⟩
    rw [hzero, mul_zero] at hsq
    have : f x - f a = 0 := by nlinarith [sq_nonneg (f x - f a)]
    linarith
  · -- (4) 2x2 Blaschke affine metric positivity characterization
    intro p q r
    constructor
    · intro h
      have hp : 0 < p := by simpa using h 1 0 (Or.inl one_ne_zero)
      have hd := h (-q) p (Or.inr hp.ne')
      have hcalc : p * (-q) ^ 2 + 2 * q * (-q) * p + r * p ^ 2 = p * (p * r - q ^ 2) := by ring
      rw [hcalc] at hd
      exact ⟨hp, pos_of_mul_pos_right hd hp.le⟩
    · rintro ⟨hp, hd⟩ x y hxy
      have hsq : p * (p * x ^ 2 + 2 * q * x * y + r * y ^ 2) =
          (p * x + q * y) ^ 2 + (p * r - q ^ 2) * y ^ 2 := by ring
      have hrhs : 0 < (p * x + q * y) ^ 2 + (p * r - q ^ 2) * y ^ 2 := by
        rcases hxy with hx | hy
        · by_cases hy0 : y = 0
          · subst hy0; simp; exact sq_pos_of_ne_zero (mul_ne_zero hp.ne' hx)
          · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy0))
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))
      rw [← hsq] at hrhs
      exact pos_of_mul_pos_right hrhs hp.le
