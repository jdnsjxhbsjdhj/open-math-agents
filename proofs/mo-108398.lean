import OMAStatements.S_mo_108398
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace OMA.S_mo_108398.Proof

open MeasureTheory

private lemma integral_abs_le_sqrt {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    (∫ t in (0 : ℝ)..1, |g t|) ≤ Real.sqrt (∫ t in (0 : ℝ)..1, g t ^ 2) := by
  let m := ∫ t in (0 : ℝ)..1, |g t|
  have hg₂ : IntervalIntegrable (fun t => g t ^ 2) volume 0 1 :=
    (hg.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hgabs : ContinuousOn (fun t => |g t|) (Set.Icc (0 : ℝ) 1) := hg.abs
  have hgm := (hgabs.const_mul (2 * m)).intervalIntegrable_of_Icc zero_le_one (μ := volume)
  have hm := continuousOn_const (c := m ^ 2) (s := Set.Icc (0 : ℝ) 1)
  have hn : 0 ≤ ∫ t in (0 : ℝ)..1, g t ^ 2 - 2 * m * |g t| + m ^ 2 := by
    refine intervalIntegral.integral_nonneg zero_le_one (fun t _ => ?_)
    nlinarith only [sq_nonneg (|g t| - m), sq_abs (g t)]
  rw [intervalIntegral.integral_add (hg₂.sub hgm) (hm.intervalIntegrable_of_Icc zero_le_one),
    intervalIntegral.integral_sub hg₂ hgm, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hn
  change m ≤ _
  refine (le_abs_self m).trans (Real.abs_le_sqrt ?_)
  simp only [sub_zero, smul_eq_mul, one_mul] at hn
  change 0 ≤ (∫ t in (0 : ℝ)..1, g t ^ 2) - 2 * m * m + m ^ 2 at hn
  nlinarith only [hn]

private lemma exists_zero_of_integral_zero {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hmean : ∫ t in (0 : ℝ)..1, u t = 0) :
    ∃ y ∈ Set.Icc (0 : ℝ) 1, u y = 0 := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨l, hl, hmin⟩ := isCompact_Icc.exists_isMinOn hne hu
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hu
  have hi := hu.intervalIntegrable_of_Icc zero_le_one (μ := volume)
  have hl₀ : u l ≤ 0 := by
    have h := intervalIntegral.integral_mono_on zero_le_one
      (continuousOn_const.intervalIntegrable_of_Icc zero_le_one) hi (fun t ht => hmin ht)
    simpa [hmean] using h
  have hr₀ : 0 ≤ u r := by
    have h := intervalIntegral.integral_mono_on zero_le_one
      hi (continuousOn_const.intervalIntegrable_of_Icc zero_le_one) (fun t ht => hmax ht)
    simpa [hmean] using h
  rcases le_total l r with hlr | hrl
  · have hs := Set.Icc_subset_Icc hl.1 hr.2
    obtain ⟨y, hy, hy₀⟩ := intermediate_value_Icc hlr (hu.mono hs) ⟨hl₀, hr₀⟩
    exact ⟨y, hs hy, hy₀⟩
  · have hs := Set.Icc_subset_Icc hr.1 hl.2
    obtain ⟨y, hy, hy₀⟩ := intermediate_value_Icc' hrl (hu.mono hs) ⟨hl₀, hr₀⟩
    exact ⟨y, hs hy, hy₀⟩

private lemma point_bound {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hv : ContinuousOn v (Set.Icc (0 : ℝ) 1))
    (hdu : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (v t) t)
    (hmean : ∫ t in (0 : ℝ)..1, u t = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ Real.sqrt (∫ t in (0 : ℝ)..1, v t ^ 2) := by
  obtain ⟨y, hy, hy₀⟩ := exists_zero_of_integral_zero hu hmean
  intro x hx
  have hs := Set.uIcc_subset_Icc hy hx
  have heq : ∫ t in y..x, v t = u x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hdu t (hs ht)) ((hv.mono hs).intervalIntegrable), hy₀, sub_zero]
  have hnorm := intervalIntegral.norm_integral_le_integral_norm_uIoc
    (f := v) (a := y) (b := x) (μ := volume)
  rw [heq, Real.norm_eq_abs] at hnorm
  simp only [Real.norm_eq_abs, Set.uIoc] at hnorm
  rw [← intervalIntegral.integral_of_le (min_le_max (a := y) (b := x))] at hnorm
  refine hnorm.trans (le_trans ?_ (integral_abs_le_sqrt hv))
  exact intervalIntegral.integral_mono_interval (le_min hy.1 hx.1) min_le_max
    (max_le hy.2 hx.2) (Filter.Eventually.of_forall (fun t => abs_nonneg (v t)))
    (hv.abs.intervalIntegrable_of_Icc zero_le_one)

end OMA.S_mo_108398.Proof

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_108398.main := by
  intro lam a f u v hlam ha hca hcf hcv hdu hdflux hu₀₁ hflux₀₁ hmean x hx
  have hu : ContinuousOn u (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hdu t ht).continuousAt.continuousWithinAt
  have hpt := OMA.S_mo_108398.Proof.point_bound hu hcv hdu hmean
  refine ⟨hpt x hx, ?_⟩
  have ha₂ : IntervalIntegrable (fun t => a t * v t ^ 2) volume 0 1 :=
    (hca.mul (hcv.pow 2)).intervalIntegrable_of_Icc zero_le_one
  have huf : IntervalIntegrable (fun t => u t * f t) volume 0 1 :=
    (hu.mul hcf).intervalIntegrable_of_Icc zero_le_one
  have hprod : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => u s * (a s * v s)) (a t * v t ^ 2 - u t * f t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hval : v t * (a t * v t) + u t * (-f t) = a t * v t ^ 2 - u t * f t := by
      ring
    rw [← hval]
    exact (hdu t ht).mul (hdflux t ht)
  have henergy : (∫ t in (0 : ℝ)..1, a t * v t ^ 2) = ∫ t in (0 : ℝ)..1, u t * f t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (ha₂.sub huf)
    rw [intervalIntegral.integral_sub ha₂ huf, hu₀₁, hflux₀₁, sub_self] at h
    exact sub_eq_zero.mp h
  set D := ∫ t in (0 : ℝ)..1, v t ^ 2
  have hD : 0 ≤ D := intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have hlow : lam * D ≤ ∫ t in (0 : ℝ)..1, a t * v t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one
      (((hcv.pow 2).const_mul lam).intervalIntegrable_of_Icc zero_le_one) ha₂
      (fun t ht => mul_le_mul_of_nonneg_right (ha t ht) (sq_nonneg _))
  have hupper : (∫ t in (0 : ℝ)..1, u t * f t) ≤
      Real.sqrt D * (∫ t in (0 : ℝ)..1, |f t|) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one huf
      ((hcf.abs.const_mul (Real.sqrt D)).intervalIntegrable_of_Icc zero_le_one) ?_
    intro t ht
    calc
      u t * f t ≤ |u t * f t| := le_abs_self _
      _ = |u t| * |f t| := abs_mul _ _
      _ ≤ Real.sqrt D * |f t| := mul_le_mul_of_nonneg_right (hpt t ht) (abs_nonneg _)
  have h := (hlow.trans (henergy.le.trans hupper)).trans
    (mul_le_mul_of_nonneg_left (OMA.S_mo_108398.Proof.integral_abs_le_sqrt hcf)
      (Real.sqrt_nonneg D))
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hlam]
  by_cases hzero : Real.sqrt D = 0
  · rw [hzero, mul_zero]
    exact Real.sqrt_nonneg _
  · have hpos := lt_of_le_of_ne (Real.sqrt_nonneg D) (Ne.symm hzero)
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      Real.sqrt D * (lam * Real.sqrt D) = lam * D := by
        rw [mul_left_comm, ← pow_two, Real.sq_sqrt hD]
      _ ≤ Real.sqrt D * Real.sqrt (∫ t in (0 : ℝ)..1, f t ^ 2) := h
