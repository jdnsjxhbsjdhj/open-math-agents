import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Periodic Navier–Stokes velocity from spatial L¹ and L^(5/3) bounds

The unit-cube estimate is proved by averaging a second-order Taylor remainder
along homothetic copies of the cube. A uniform lower-order L¹ bound and an
L^(5/3) Hessian bound remain as the two independent PDE hypotheses.
-/

open scoped EuclideanGeometry

namespace W589
open Set MeasureTheory
noncomputable section







private theorem cube_preimage : ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}) = WithLp.ofLp ⁻¹' ((univ : Set (Fin 3)).pi (fun _ => Icc (0 : ℝ) 1)) := by
  ext x
  change (∀ i, x i ∈ Icc (0 : ℝ) 1) ↔ ∀ i ∈ (univ : Set (Fin 3)), x i ∈ Icc (0 : ℝ) 1
  exact ⟨fun h i _ => h i, fun h i => h i (mem_univ _)⟩

theorem cube_compact : IsCompact ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}) := by
  rw [cube_preimage]
  exact (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi (fun _ => isCompact_Icc))

theorem cube_volume : volume ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}) = 1 := by
  have hm : MeasurableSet ((univ : Set (Fin 3)).pi (fun _ => Icc (0 : ℝ) 1)) := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  rw [cube_preimage, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hm.nullMeasurableSet]

  rw [volume_pi_pi]
  simp [Real.volume_Icc]

theorem cube_diff_sq {y z : ℝ³} (hy : y ∈ ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1})) (hz : z ∈ ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1})) : ‖z - y‖ ^ 2 ≤ 3 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 3, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      change (z i - y i) ^ 2 ≤ 1
      have h₁ : 0 ≤ 1 - (z i - y i) := by linarith [(hy i).1, (hz i).2]
      have h₂ : 0 ≤ 1 + (z i - y i) := by linarith [(hy i).2, (hz i).1]
      nlinarith [mul_nonneg h₁ h₂]
    _ = 3 := by simp

theorem cube_diff_norm {y z : ℝ³} (hy : y ∈ ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1})) (hz : z ∈ ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1})) :
    ‖z - y‖ ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (cube_diff_sq hy hz)

end
end W589

open MeasureTheory Set

namespace W589

/-- The Jacobian and Hölder exponents leave an integrable singularity. -/
theorem scalar_weight_integrable :
    IntervalIntegrable (fun t : ℝ => t ^ (-(4/5 : ℝ))) volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num)

/-- The exact unit-interval Taylor weight in the three-dimensional estimate. -/
theorem scalar_weight : (∫ t : ℝ in 0..1, t ^ (-(4/5 : ℝ))) = 5 := by
  rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(4/5:ℝ)))]
  norm_num [Real.zero_rpow]

theorem combine_weight {t : ℝ} (ht : 0 < t) :
    t * t ^ (-(9/5 : ℝ)) = t ^ (-(4/5 : ℝ)) := by
  calc
    _ = t ^ (1:ℝ) * t ^ (-(9/5:ℝ)) := by rw [Real.rpow_one]
    _ = t ^ ((1:ℝ) + -(9/5:ℝ)) := (Real.rpow_add ht _ _).symm
    _ = _ := by norm_num

/-- A ray average with homothetic loss t^(-9/5) costs at most 5K
after multiplication by the Taylor factor t. -/
theorem weight_le (g : ℝ → ℝ) (K : ℝ)
    (integrable : IntervalIntegrable (fun t => t*g t) volume 0 1)
    (envelope : ∀ t ∈ Ioc (0:ℝ) 1, g t ≤ t^(-(9/5:ℝ))*K) :
    (∫ t : ℝ in 0..1, t*g t) ≤ 5*K := by
  calc
    _ ≤ ∫ t : ℝ in 0..1, t^(-(4/5:ℝ))*K := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) integrable
        (scalar_weight_integrable.mul_const K)
      intro t ht
      calc
        t*g t ≤ t*(t^(-(9/5:ℝ))*K) :=
          mul_le_mul_of_nonneg_left (envelope t ⟨ht.1,le_of_lt ht.2⟩) (le_of_lt ht.1)
        _ = t^(-(4/5:ℝ))*K := by rw [← mul_assoc, combine_weight ht.1]
    _ = _ := by rw [intervalIntegral.integral_mul_const,scalar_weight]

end W589

namespace W589
open Set MeasureTheory
open scoped ContDiff
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F]

/-- Taylor's order-one formula reflected along the segment.  The weight vanishes at
    the endpoint based at `y`, precisely where cube homotheties become singular. -/
theorem backward_taylor {w : E → F} (hw : ContDiff ℝ ∞ w) (y z : E) :
    w y = w z + fderiv ℝ w z (y - z) +
      ∫ t : ℝ in 0..1, t • iteratedFDeriv ℝ 2 w (y + t • (z - y)) (fun _ => y - z) := by
  let d := y - z
  have h := map_add_eq_sum_add_integral_iteratedFDeriv (f := w) (x := z) (y := d) (n := 1)
    (fun t _ => (contDiff_infty.1 hw 2).contDiffAt)
  have hend : z + d = y := by dsimp [d]; abel
  have hline (t : ℝ) : z + (1-t) • d = y + t • (z-y) := by dsimp [d]; module
  let g := fun t : ℝ => t • iteratedFDeriv ℝ 2 w (y + t • (z - y)) (fun _ => d)
  have hrefl : (∫ t : ℝ in 0..1, g (1 - t)) = ∫ t : ℝ in 0..1, g t := by
    simpa using (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) g 1)
  simp only [hend, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, pow_one] at h
  apply h.trans
  congr 1
  rw [← hrefl]
  apply intervalIntegral.integral_congr
  intro t _
  change (1 - t) • iteratedFDeriv ℝ 2 w (z + t • d) (fun _ => d) =
    (1 - t) • iteratedFDeriv ℝ 2 w (y + (1 - t) • (z-y)) (fun _ => d)
  rw [← hline (1-t)]
  ring_nf

end
end W589

namespace W589
open Set MeasureTheory
open scoped ContDiff
noncomputable section

/-- The averaged Hessian needs only the scalar nonnegative kernel `t`. -/
theorem cube_ray_bound {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w)
    {y z : ℝ³} (hy : y ∈ ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1})) (hz : z ∈ ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1})) :
    ‖w y‖ ≤ ‖w z‖ + Real.sqrt 3 * ‖fderiv ℝ w z‖ +
      3 * ∫ t : ℝ in 0..1, t * ‖iteratedFDeriv ℝ 2 w (y + t • (z-y))‖ := by
  let d := y - z
  let A := fun t : ℝ => iteratedFDeriv ℝ 2 w (y + t • (z-y))
  have hc : Continuous A := ((contDiff_infty.1 hw 2).continuous_iteratedFDeriv').comp (by fun_prop)
  have he : Continuous (fun t : ℝ => A t (fun _ => d)) := hc.eval_const _
  have hn : Continuous (fun t : ℝ => ‖t • A t (fun _ => d)‖) :=
    (continuous_id.smul he).norm
  have hm : Continuous (fun t : ℝ => 3 * (t * ‖A t‖)) :=
    continuous_const.mul (continuous_id.mul hc.norm)
  have hrem : ‖∫ t : ℝ in 0..1, t • A t (fun _ => d)‖ ≤
      3 * ∫ t : ℝ in 0..1, t * ‖A t‖ := by
    rw [← intervalIntegral.integral_const_mul]
    apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    apply intervalIntegral.integral_mono_on zero_le_one (hn.intervalIntegrable _ _) (hm.intervalIntegrable _ _)
    intro t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hl : ‖A t (fun _ => d)‖ ≤ ‖A t‖ * ‖d‖ ^ 2 := by
      simpa using (A t).le_opNorm (fun _ => d)
    have hd : ‖d‖ ^ 2 ≤ 3 := cube_diff_sq hz hy
    have hterm := hl.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg (A t)))
    calc
      _ ≤ t * (‖A t‖ * 3) := mul_le_mul_of_nonneg_left hterm ht.1
      _ = _ := by ring
  have hfirst : ‖fderiv ℝ w z d‖ ≤ Real.sqrt 3 * ‖fderiv ℝ w z‖ := by
    simpa only [mul_comm (Real.sqrt 3)] using ((fderiv ℝ w z).le_opNorm d).trans
      (mul_le_mul_of_nonneg_left (cube_diff_norm hz hy) (norm_nonneg _))
  calc
    ‖w y‖ = ‖w z + fderiv ℝ w z d + ∫ t : ℝ in 0..1, t • A t (fun _ => d)‖ :=
      congrArg norm (backward_taylor hw y z)
    _ ≤ (‖w z‖ + ‖fderiv ℝ w z d‖) + ‖∫ t : ℝ in 0..1, t • A t (fun _ => d)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ _ := add_le_add (add_le_add (le_refl _) hfirst) hrem

end
end W589

namespace W589
open Set MeasureTheory
noncomputable section

/-- Fubini converts a spatial average of Taylor remainders to the homothetic
    averages controlled by the Jacobian estimate. -/
theorem average_homothetic_rays {g : ℝ³ → ℝ} (hg : Continuous g) (y : ℝ³) (K : ℝ)
    (hK : ∀ t ∈ Ioc (0 : ℝ) 1,
      (∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), g (y + t • (z-y))) ≤ t ^ (-(9/5 : ℝ)) * K) :
    IntegrableOn (fun z => ∫ t : ℝ in 0..1, t * g (y + t • (z-y))) ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}) ∧
    (∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), ∫ t : ℝ in 0..1, t * g (y + t • (z-y))) ≤ 5*K := by
  let F := fun p : ℝ × ℝ³ => p.1 * g (y + p.1 • (p.2-y))
  have hcont : Continuous F := by dsimp [F]; fun_prop
  have hclosed : IntegrableOn F (Icc (0:ℝ) 1 ×ˢ ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1})) :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod cube_compact)
  have hprod : Integrable F ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hclosed.mono_set (Set.prod_mono_left Ioc_subset_Icc_self)
  constructor
  · simpa only [IntegrableOn, F, intervalIntegral.integral_of_le zero_le_one] using hprod.integral_prod_right
  · have hswap : (∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), ∫ t : ℝ in 0..1, t * g (y + t • (z-y))) =
        ∫ t : ℝ in 0..1, t * ∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), g (y + t • (z-y)) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_const_mul]
      exact (integral_integral_swap (f := fun t z => F (t,z)) hprod).symm
    rw [hswap]
    apply weight_le _ _ _ hK
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    simpa only [IntegrableOn, F, MeasureTheory.integral_const_mul] using hprod.integral_prod_left

end
end W589

noncomputable section
open Set MeasureTheory
namespace W589

private theorem homothety_mem {y z : ℝ³} (hy : y ∈ ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1})) (hz : z ∈ ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}))
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : y + t • (z - y) ∈ ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}) := by
  intro i
  change 0 ≤ y i + t * (z i - y i) ∧ y i + t * (z i - y i) ≤ 1
  obtain ⟨y0,y1⟩ := hy i
  obtain ⟨z0,z1⟩ := hz i
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) y0, mul_nonneg ht.1.le z0]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr y1),
      mul_nonneg ht.1.le (sub_nonneg.mpr z1)]

theorem cube_holder_one {f : ℝ³ → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hne : ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}).Nonempty) :
    (∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), f z) ≤ (∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), (f z) ^ (5/3 : ℝ)) ^ (3/5 : ℝ) := by
  classical
  letI : IsFiniteMeasure (volume.restrict ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1})) :=
    ⟨by rw [Measure.restrict_apply_univ, cube_volume]; exact ENNReal.one_lt_top⟩
  obtain ⟨m, _, hm⟩ := cube_compact.exists_isMaxOn hne hf.norm.continuousOn
  have hp : MemLp f (ENNReal.ofReal (5/3 : ℝ)) (volume.restrict ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1})) := by
    apply MemLp.of_bound hf.aestronglyMeasurable ‖f m‖
    filter_upwards [ae_restrict_mem (μ := volume) cube_compact.measurableSet] with z hz
    exact hm hz
  have hpq : (5/3 : ℝ).HolderConjugate (5/2 : ℝ) := by
    apply Real.holderConjugate_iff.mpr
    constructor <;> norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}))
    (f := f) (g := fun _ : ℝ³ => (1 : ℝ)) hpq
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall (fun _ => zero_le_one))
    hp (memLp_const 1)
  have hunit : (∫ _ : ℝ³ in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), (1 : ℝ)) = 1 := by
    rw [setIntegral_const, measureReal_def, cube_volume, ENNReal.toReal_one, one_smul]
  simpa only [mul_one, Real.one_rpow, hunit, show 1/(5/3:ℝ) = 3/5 by norm_num] using h

theorem cube_homothety_pullback {f : ℝ³ → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    {y : ℝ³} (hy : y ∈ ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1})) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), f (y + t • (z-y))) ≤ (t^3)⁻¹ * ∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), f z := by
  classical
  let w : ℝ³ := (1-t) • y
  let F : ℝ³ → ℝ := ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}).indicator f
  have ha (z : ℝ³) : y + t • (z - y) = w + t • z := by
    dsimp [w]
    rw [smul_sub, sub_smul, one_smul]
    abel
  have IF : Integrable F :=
    (hf.continuousOn.integrableOn_compact cube_compact).integrable_indicator cube_compact.measurableSet
  have IF' : Integrable (fun z : ℝ³ => F (w+t • z)) := (IF.comp_add_left w).comp_smul ht.1.ne'
  have F0 (x : ℝ³) : 0 ≤ F x := by
    exact Set.indicator_nonneg (fun a _ => hf0 a) x
  calc
    _ = ∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), F (w + t • z) := by
      apply setIntegral_congr_fun cube_compact.measurableSet
      intro z hz
      change f (y + t • (z-y)) = F (w + t • z)
      rw [←ha z]
      exact (Set.indicator_of_mem (homothety_mem hy hz ht) f).symm
    _ ≤ ∫ z, F (w + t • z) := setIntegral_le_integral IF'
      (Filter.Eventually.of_forall (fun z => F0 (w+t • z)))
    _ = (t^3)⁻¹ * ∫ z, F (w+z) := by
      simpa [show Module.finrank ℝ ℝ³ = 3 from finrank_euclideanSpace_fin, smul_eq_mul] using
        (Measure.integral_comp_smul_of_nonneg volume (fun z : ℝ³ => F (w+z)) t (hR := ht.1.le))
    _ = (t^3)⁻¹ * ∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), f z := by
      rw [integral_add_left_eq_self F w]
      congr 1
      exact integral_indicator cube_compact.measurableSet

theorem cube_homothety_holder {g : ℝ³ → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    {y : ℝ³} (hy : y ∈ ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1})) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), g (y + t • (z-y))) ≤
      t ^ (-(9/5 : ℝ)) * (∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), (g z) ^ (5/3 : ℝ)) ^ (3/5 : ℝ) := by
  have hc : Continuous (fun z : ℝ³ => g (y + t • (z-y))) := by fun_prop
  have h1 := cube_holder_one hc (fun z => hg0 _) ⟨y,hy⟩
  have hgpow : Continuous (fun z : ℝ³ => (g z) ^ (5/3 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 5/3)).comp hg
  have h2 := cube_homothety_pullback hgpow (fun z => Real.rpow_nonneg (hg0 z) _) hy ht
  have h3 : 0 ≤ ∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), (g (y + t • (z-y))) ^ (5/3 : ℝ) :=
    integral_nonneg (fun z => Real.rpow_nonneg (hg0 _) _)
  have h4 : 0 ≤ ∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), (g z) ^ (5/3 : ℝ) :=
    integral_nonneg (fun z => Real.rpow_nonneg (hg0 _) _)
  have hfactor : ((t^3)⁻¹ : ℝ) ^ (3/5 : ℝ) = t ^ (-(9/5 : ℝ)) := by
    have hexp : ((t^3)⁻¹ : ℝ) = t ^ (-3 : ℝ) := by
      rw [Real.rpow_neg ht.1.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hexp, ←Real.rpow_mul ht.1.le]
    norm_num
  calc
    _ ≤ _ := h1
    _ ≤ ((t^3)⁻¹ * (∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), (g z) ^ (5/3 : ℝ))) ^ (3/5 : ℝ) :=
      Real.rpow_le_rpow h3 h2 (by norm_num)
    _ = _ := by rw [Real.mul_rpow (inv_nonneg.mpr (pow_nonneg ht.1.le 3)) h4, hfactor]

end W589

namespace W589
open Set MeasureTheory
open scoped ContDiff
noncomputable section

/-- Explicit cube estimate in dimension three, with strictly subquadratic
    integrability of the Hessian.  Periodicity is unnecessary on the cube. -/
theorem cube_sobolev {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w) {y : ℝ³} (hy : y ∈ ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1})) :
    ‖w y‖ ≤ (∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), ‖w z‖ + Real.sqrt 3 * ‖fderiv ℝ w z‖) +
      15 * (∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), ‖iteratedFDeriv ℝ 2 w z‖ ^ (5/3:ℝ)) ^ (3/5:ℝ) := by
  let g := fun x : ℝ³ => ‖iteratedFDeriv ℝ 2 w x‖
  let K := (∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), (g z) ^ (5/3:ℝ)) ^ (3/5:ℝ)
  let L := fun z : ℝ³ => ‖w z‖ + Real.sqrt 3 * ‖fderiv ℝ w z‖
  let R := fun z : ℝ³ => ∫ t : ℝ in 0..1, t*g (y+t • (z-y))
  have hg : Continuous g := ((contDiff_infty.1 hw 2).continuous_iteratedFDeriv').norm
  obtain ⟨hRi,hRK⟩ := average_homothetic_rays hg y K
    (fun t ht => cube_homothety_holder hg (fun _ => norm_nonneg _) hy ht)
  have hL : Continuous L := hw.continuous.norm.add
    (continuous_const.mul (hw.continuous_fderiv (by simp)).norm)
  have hLi : IntegrableOn L ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}) := hL.continuousOn.integrableOn_compact cube_compact
  have h3Ri : IntegrableOn (fun z => 3*R z) ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}) := hRi.const_mul 3
  have hconst : IntegrableOn (fun _ : ℝ³ => ‖w y‖) ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}) :=
    continuous_const.continuousOn.integrableOn_compact cube_compact
  have hpt : ∀ z ∈ ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), ‖w y‖ ≤ L z + 3*R z := fun z hz => cube_ray_bound hw hy hz
  have h := setIntegral_mono_on hconst (hLi.add h3Ri) cube_compact.measurableSet hpt
  have hc : (∫ _z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), ‖w y‖) = ‖w y‖ := by
    rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, cube_volume, ENNReal.toReal_one, one_smul]
  rw [hc] at h
  change ‖w y‖ ≤ ∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), (L z + 3*R z) at h
  rw [integral_add hLi h3Ri, integral_const_mul] at h
  change ‖w y‖ ≤ (∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), L z) + 15*K
  change (∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), R z) ≤ 5*K at hRK
  linarith

end
end W589

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry W589
open scoped Laplacian

/-- A uniform spatial L¹ bound for velocity and its first derivative. -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
  ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ), ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x) ∧
  (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
  ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
  (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
    ∃ A : ℝ, ∀ t ∈ Ico 0 T, (∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), ‖v z t‖ + Real.sqrt 3 * ‖fderiv ℝ (v · t) z‖) ≤ A

/-- A uniform spatial L^(5/3) bound for the velocity Hessian. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
  ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ), ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x) ∧
  (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
  ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
  (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
    ∃ B : ℝ, ∀ t ∈ Ico 0 T, (∫ z in ({x : ℝ³ | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}), ‖iteratedFDeriv ℝ 2 (v · t) z‖ ^ (5/3 : ℝ)) ^ (3/5 : ℝ) ≤ B

/- The following periodic representative and spatial-slice lemmas are due to
   Efim S. Markov (@fomamarkov-creator), in the canonical sibling R2.H2.R1. -/
lemma single_coord_eq (i j : Fin 3) (a : ℝ) :
    (EuclideanSpace.single i a) j = if j = i then a else 0 := by
  simp [EuclideanSpace.single, PiLp.single_apply]

lemma isOnePeriodic_add_int {α : Sort*} {f : ℝ³ → α} (hf : IsOnePeriodic f)
    (x : ℝ³) (i : Fin 3) (n : ℤ) :
    f (x + EuclideanSpace.single i (n : ℝ)) = f x := by
  induction n using Int.induction_on with
  | zero =>
      simp only [Int.cast_zero]
      have h0 : EuclideanSpace.single i (0 : ℝ) = (0 : ℝ³) := by
        ext j; rw [single_coord_eq]; simp
      rw [h0, add_zero]
  | succ k ih =>
      have hstep : x + EuclideanSpace.single i (((k + 1 : ℤ) : ℝ)) =
          (x + EuclideanSpace.single i ((k : ℤ) : ℝ)) + EuclideanSpace.single i 1 := by
        ext j
        simp only [PiLp.add_apply, single_coord_eq]
        push_cast
        split_ifs <;> ring
      rw [hstep, hf, ih]
  | pred k ih =>
      have hstep : (x + EuclideanSpace.single i (((-k - 1 : ℤ) : ℝ))) + EuclideanSpace.single i 1 =
          x + EuclideanSpace.single i (((-k : ℤ) : ℝ)) := by
        ext j
        simp only [PiLp.add_apply, single_coord_eq]
        push_cast
        split_ifs <;> ring
      have hper := hf (x + EuclideanSpace.single i (((-k - 1 : ℤ) : ℝ))) i
      rw [hstep, ih] at hper
      exact hper.symm

lemma exists_unitCube_rep {α : Sort*} {f : ℝ³ → α} (hf : IsOnePeriodic f) (x : ℝ³) :
    ∃ y ∈ ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), f x = f y := by
  let y : ℝ³ := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => Int.fract (x i))
  have hy_coord : ∀ i : Fin 3, y i = Int.fract (x i) := fun _ => rfl
  have hy_mem : y ∈ ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³) := by
    intro i
    rw [hy_coord i]
    exact ⟨Int.fract_nonneg (x i), (Int.fract_lt_one (x i)).le⟩
  refine ⟨y, hy_mem, ?_⟩
  have h0 : x = y + EuclideanSpace.single 0 (⌊x 0⌋ : ℝ) +
      EuclideanSpace.single 1 (⌊x 1⌋ : ℝ) + EuclideanSpace.single 2 (⌊x 2⌋ : ℝ) := by
    ext i
    simp only [PiLp.add_apply, hy_coord, single_coord_eq]
    fin_cases i
    · have h1 : (0 : Fin 3) ≠ 1 := by decide
      have h2 : (0 : Fin 3) ≠ 2 := by decide
      simp only [Fin.zero_eta, ↓reduceIte, h1, h2, add_zero]
      exact (Int.fract_add_floor (x 0)).symm
    · have h0' : (1 : Fin 3) ≠ 0 := by decide
      have h2 : (1 : Fin 3) ≠ 2 := by decide
      simp only [Fin.mk_one, ↓reduceIte, h0', h2, add_zero]
      exact (Int.fract_add_floor (x 1)).symm
    · have h0' : (2 : Fin 3) ≠ 0 := by decide
      have h1 : (2 : Fin 3) ≠ 1 := by decide
      simp only [Fin.reduceFinMk, ↓reduceIte, h0', h1, add_zero]
      exact (Int.fract_add_floor (x 2)).symm
  rw [h0]
  rw [isOnePeriodic_add_int hf _ 2 ⌊x 2⌋,
      isOnePeriodic_add_int hf _ 1 ⌊x 1⌋,
      isOnePeriodic_add_int hf _ 0 ⌊x 0⌋]

lemma slice_x_Ico {v : ℝ³ → ℝ → ℝ³} {T : ℝ}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (v · t) := by
  have : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿v) (x, t)) univ :=
    hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨mem_univ _, ht⟩)
  exact contDiffOn_univ.mp this

theorem main : H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2.H2 := by
  intro h1 h2 u₀ hu₀ T hT v p hsol
  obtain ⟨A, hA⟩ := h1 u₀ hu₀ T hT v p hsol
  obtain ⟨B, hB⟩ := h2 u₀ hu₀ T hT v p hsol
  refine ⟨A + 15*B, fun x t ht => ?_⟩
  obtain ⟨y, hy, hxy⟩ := exists_unitCube_rep (hsol.2.2.2.2.2.1 t ht) x
  have hsm := slice_x_Ico hsol.2.2.2.1 ht
  rw [hxy]
  exact (cube_sobolev hsm hy).trans (add_le_add (hA t ht) (mul_le_mul_of_nonneg_left (hB t ht) (by norm_num)))

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
