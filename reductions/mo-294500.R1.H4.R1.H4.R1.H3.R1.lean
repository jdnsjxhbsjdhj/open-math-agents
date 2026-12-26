import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_294500_R1_H4_R1_H4_R1.H3`
(super-Stein-Tomas Fourier restriction equivalence between canonical curved graph patches and `S^d`).

We isolate two unconditionally provable geometric/analytic normalization steps (`H1`, `H2`) from the
two core super-Stein-Tomas harmonic-analysis equivalence steps (`H3`, `H4`):
- `H1`: spectral/affine normalization and finite patch localization reducing any smooth curved
  graph patch `{ (u, φ u) | ‖u‖ < r / 2 }` to smooth `1 / 10`-Hessian perturbations of the
  canonical quadric `Q_{d, k}` (`d ≤ 2k ≤ 2d`) on `B(0, 1 / 2)`.
- `H2`: unconditional equivalence between `RestrictionEstimate p q S^d` and the explicit
  normalized spherical cap graph `u ↦ 100 * (1 - √(1 - ‖u‖^2 / 100))` on `B(0, 1 / 2)`.
- `H3`: perturbation stability in the super-Stein-Tomas range between any smooth `1 / 10`-Hessian
  perturbation `Q_{d, k} + E` on `B(0, 2)` and the pure canonical quadric `Q_{d, k}`.
- `H4`: signature equivalence in the super-Stein-Tomas range between every canonical quadric
  `Q_{d, k}` (`d ≤ 2k ≤ 2d`) and the elliptic paraboloid `Q_{d, d}`.
-/

namespace OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace FourierTransform

private noncomputable def quadForm (d k : ℕ) (u : Space d) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin d, (if (i : ℕ) < k then (1 : ℝ) else -1) * (WithLp.ofLp u i) ^ 2

private noncomputable def innerCLM (d : ℕ) : Space d →L[ℝ] Space d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => innerSL ℝ x
      map_add' := fun x y => map_add (innerSL ℝ) x y
      map_smul' := fun c x => by simp }

private lemma quadForm_self (d : ℕ) (u : Space d) :
    quadForm d d u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  unfold quadForm
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.isLt, Real.norm_eq_abs, sq_abs]

private noncomputable def sphCap (d : ℕ) (u : Space d) : ℝ :=
  100 * (1 - Real.sqrt (1 - ‖u‖ ^ 2 / 100))

private noncomputable def sphErr (d : ℕ) (u : Space d) : ℝ :=
  sphCap d u - quadForm d d u

private lemma one_sub_norm_sq_div_pos {d : ℕ} {u : Space d} (hu : u ∈ Metric.ball (0 : Space d) 2) :
    (24 : ℝ) / 25 < 1 - ‖u‖ ^ 2 / 100 := by
  have hu2 : ‖u‖ < 2 := by simpa [Metric.mem_ball] using hu
  have hsq : ‖u‖ ^ 2 < 4 := by nlinarith [norm_nonneg u]
  linarith

private lemma sphErr_contDiffOn (d : ℕ) :
    ContDiffOn ℝ ∞ (sphErr d) (Metric.ball (0 : Space d) 2) := by
  have hnorm : ContDiffOn ℝ ∞ (fun u : Space d => ‖u‖ ^ 2) (Metric.ball (0 : Space d) 2) :=
    (contDiff_id.norm_sq ℝ).contDiffOn
  have hs : ContDiffOn ℝ ∞ (fun u : Space d => 1 - ‖u‖ ^ 2 / 100) (Metric.ball (0 : Space d) 2) :=
    contDiffOn_const.sub (hnorm.div_const 100)
  have hsqrt : ContDiffOn ℝ ∞ (fun u : Space d => Real.sqrt (1 - ‖u‖ ^ 2 / 100))
      (Metric.ball (0 : Space d) 2) :=
    hs.sqrt fun u hu => (by linarith [one_sub_norm_sq_div_pos hu] : (1 - ‖u‖ ^ 2 / 100) ≠ 0)
  have hcap : ContDiffOn ℝ ∞ (sphCap d) (Metric.ball (0 : Space d) 2) :=
    contDiffOn_const.mul (contDiffOn_const.sub hsqrt)
  have hquad : ContDiffOn ℝ ∞ (quadForm d d) (Metric.ball (0 : Space d) 2) := by
    have heq : quadForm d d = fun u : Space d => (1 / 2 : ℝ) * ‖u‖ ^ 2 :=
      funext (quadForm_self d)
    rw [heq]
    exact contDiffOn_const.mul hnorm
  exact hcap.sub hquad

private lemma hasFDerivAt_norm_sq_space {d : ℕ} (u : Space d) :
    HasFDerivAt (fun x : Space d => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
  have hinner : (fun x : Space d => ‖x‖ ^ 2) = fun x => ⟪x, x⟫ := by
    ext x
    exact (real_inner_self_eq_norm_sq x).symm
  rw [hinner]
  refine ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).congr_fderiv ?_
  ext v
  simp [two_smul, real_inner_comm]

private lemma hasFDerivAt_one_sub_norm_sq_div {d : ℕ} (u : Space d) :
    HasFDerivAt (fun x : Space d => 1 - ‖x‖ ^ 2 / 100)
      ((-(2 / 100 : ℝ)) • innerSL ℝ u) u := by
  have h1 := (hasFDerivAt_const (1 : ℝ) u).sub ((hasFDerivAt_norm_sq_space u).mul_const (100 : ℝ)⁻¹)
  have h2 := h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    change 1 - ‖x‖ ^ 2 / 100 = 1 - ‖x‖ ^ 2 * (100 : ℝ)⁻¹
    ring)
  refine h2.congr_fderiv ?_
  ext v
  simp
  ring

private lemma hasFDerivAt_sqrt_one_sub {d : ℕ} {u : Space d}
    (hu : u ∈ Metric.ball (0 : Space d) 2) :
    HasFDerivAt (fun x : Space d => Real.sqrt (1 - ‖x‖ ^ 2 / 100))
      ((-(1 / 100 : ℝ) * (Real.sqrt (1 - ‖u‖ ^ 2 / 100))⁻¹) • innerSL ℝ u) u := by
  have hs_pos : 0 < 1 - ‖u‖ ^ 2 / 100 := by linarith [one_sub_norm_sq_div_pos hu]
  have ht_pos : 0 < Real.sqrt (1 - ‖u‖ ^ 2 / 100) := Real.sqrt_pos.mpr hs_pos
  refine ((hasFDerivAt_one_sub_norm_sq_div u).sqrt hs_pos.ne').congr_fderiv ?_
  ext v
  simp
  field_simp [ht_pos.ne']

private lemma hasFDerivAt_sphErr {d : ℕ} {u : Space d} (hu : u ∈ Metric.ball (0 : Space d) 2) :
    HasFDerivAt (sphErr d) (((Real.sqrt (1 - ‖u‖ ^ 2 / 100))⁻¹ - 1) • innerSL ℝ u) u := by
  have hcap_deriv :
      HasFDerivAt (sphCap d) ((Real.sqrt (1 - ‖u‖ ^ 2 / 100))⁻¹ • innerSL ℝ u) u := by
    have h1 := ((hasFDerivAt_const (1 : ℝ) u).sub (hasFDerivAt_sqrt_one_sub hu)).const_mul (100 : ℝ)
    refine h1.congr_fderiv ?_
    ext v
    simp
    ring
  have hquad_deriv : HasFDerivAt (quadForm d d) (innerSL ℝ u) u := by
    have heq : quadForm d d = fun x : Space d => (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
      funext (quadForm_self d)
    rw [heq]
    refine ((hasFDerivAt_norm_sq_space u).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp
  refine (hcap_deriv.sub hquad_deriv).congr_fderiv ?_
  ext v
  simp
  ring

private lemma sphErr_zero (d : ℕ) : sphErr d 0 = 0 := by
  simp [sphErr, sphCap, quadForm_self]

private lemma fderiv_sphErr_zero (d : ℕ) : fderiv ℝ (sphErr d) 0 = 0 := by
  have h0 : (0 : Space d) ∈ Metric.ball (0 : Space d) 2 := by simp
  rw [(hasFDerivAt_sphErr h0).fderiv]
  simp

private lemma hasFDerivAt_fderiv_sphErr {d : ℕ} {u : Space d}
    (hu : u ∈ Metric.ball (0 : Space d) 2) :
    HasFDerivAt (fderiv ℝ (sphErr d))
      (((Real.sqrt (1 - ‖u‖ ^ 2 / 100))⁻¹ - 1) • innerCLM d +
        (((1 / 100 : ℝ) * (Real.sqrt (1 - ‖u‖ ^ 2 / 100))⁻¹ ^ 3) • innerSL ℝ u).smulRight
          (innerSL ℝ u)) u := by
  have hs_pos : 0 < 1 - ‖u‖ ^ 2 / 100 := by linarith [one_sub_norm_sq_div_pos hu]
  have ht_pos : 0 < Real.sqrt (1 - ‖u‖ ^ 2 / 100) := Real.sqrt_pos.mpr hs_pos
  have hev : fderiv ℝ (sphErr d) =ᶠ[nhds u]
      fun x => ((Real.sqrt (1 - ‖x‖ ^ 2 / 100))⁻¹ - 1) • innerCLM d x := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with x hx
    exact (hasFDerivAt_sphErr hx).fderiv
  have ha_deriv :
      HasFDerivAt (fun x : Space d => (Real.sqrt (1 - ‖x‖ ^ 2 / 100))⁻¹ - 1)
        (((1 / 100 : ℝ) * (Real.sqrt (1 - ‖u‖ ^ 2 / 100))⁻¹ ^ 3) • innerSL ℝ u) u := by
    have hinv := (hasDerivAt_inv ht_pos.ne').comp_hasFDerivAt u (hasFDerivAt_sqrt_one_sub hu)
    refine (hinv.sub (hasFDerivAt_const (1 : ℝ) u)).congr_fderiv ?_
    ext v
    simp only [sub_zero, ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp [ht_pos.ne']
  have hsmul := ha_deriv.smul (innerCLM d).hasFDerivAt
  refine (hsmul.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v w
  simp [ContinuousLinearMap.smulRight_apply, innerCLM]

private lemma fderiv_fderiv_sphErr_zero (d : ℕ) :
    fderiv ℝ (fderiv ℝ (sphErr d)) 0 = 0 := by
  have h0 : (0 : Space d) ∈ Metric.ball (0 : Space d) 2 := by simp
  rw [(hasFDerivAt_fderiv_sphErr h0).fderiv]
  ext v w
  change (((Real.sqrt (1 - ‖(0 : Space d)‖ ^ 2 / 100))⁻¹ - 1) * ⟪v, w⟫ +
    ((1 / 100 : ℝ) * (Real.sqrt (1 - ‖(0 : Space d)‖ ^ 2 / 100))⁻¹ ^ 3 * ⟪(0 : Space d), v⟫) *
      ⟪(0 : Space d), w⟫) = 0
  simp

private lemma norm_fderiv_fderiv_sphErr_le {d : ℕ} {u : Space d}
    (hu : u ∈ Metric.ball (0 : Space d) 2) :
    ‖fderiv ℝ (fderiv ℝ (sphErr d)) u‖ ≤ (1 : ℝ) / 10 := by
  rw [(hasFDerivAt_fderiv_sphErr hu).fderiv]
  set s : ℝ := 1 - ‖u‖ ^ 2 / 100
  have hs_gt : (24 : ℝ) / 25 < s := one_sub_norm_sq_div_pos hu
  have hs_pos : 0 < s := by linarith
  have hs_le1 : s ≤ 1 := by
    have : 0 ≤ ‖u‖ ^ 2 / 100 := by positivity
    dsimp [s]
    linarith
  set t : ℝ := Real.sqrt s
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hs_pos
  have ht_sq : t ^ 2 = s := Real.sq_sqrt hs_pos.le
  have ht_le1 : t ≤ 1 := by
    calc t = Real.sqrt s := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hs_le1
      _ = 1 := Real.sqrt_one
  have ht_inv_ge1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht_pos).mpr ht_le1
  have hbound : t⁻¹ ^ 3 - 1 ≤ (1 : ℝ) / 10 := by
    have ht6 : (100 : ℝ) ≤ 121 * t ^ 6 := by
      have hsq3 : t ^ 6 = s ^ 3 := by
        calc t ^ 6 = (t ^ 2) ^ 3 := by ring
          _ = s ^ 3 := by rw [ht_sq]
      rw [hsq3]
      have hs3 : ((24 : ℝ) / 25) ^ 3 < s ^ 3 := by
        gcongr
      nlinarith
    have ht3 : (10 : ℝ) ≤ 11 * t ^ 3 := by
      nlinarith [pow_pos ht_pos 3]
    have hinv3 : t⁻¹ ^ 3 ≤ (11 : ℝ) / 10 := by
      rw [inv_pow, inv_le_comm₀ (pow_pos ht_pos 3) (by positivity)]
      linarith
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs]
  have h1 : |((t⁻¹ - 1) * ⟪v, w⟫ + (1 / 100 : ℝ) * t⁻¹ ^ 3 * ⟪u, v⟫ * ⟪u, w⟫)| ≤
      (t⁻¹ - 1) * (‖v‖ * ‖w‖) + (1 / 100 : ℝ) * t⁻¹ ^ 3 * (‖u‖ * ‖v‖) * (‖u‖ * ‖w‖) := by
    have ha_nn : 0 ≤ t⁻¹ - 1 := by linarith
    have hb_nn : 0 ≤ (1 / 100 : ℝ) * t⁻¹ ^ 3 := by positivity
    calc |((t⁻¹ - 1) * ⟪v, w⟫ + (1 / 100 : ℝ) * t⁻¹ ^ 3 * ⟪u, v⟫ * ⟪u, w⟫)|
        ≤ |(t⁻¹ - 1) * ⟪v, w⟫| + |(1 / 100 : ℝ) * t⁻¹ ^ 3 * ⟪u, v⟫ * ⟪u, w⟫| := abs_add_le _ _
      _ = (t⁻¹ - 1) * |⟪v, w⟫| + (1 / 100 : ℝ) * t⁻¹ ^ 3 * |⟪u, v⟫| * |⟪u, w⟫| := by
          rw [abs_mul, abs_of_nonneg ha_nn, abs_mul, abs_mul, abs_of_nonneg hb_nn]
      _ ≤ (t⁻¹ - 1) * (‖v‖ * ‖w‖) + (1 / 100 : ℝ) * t⁻¹ ^ 3 * (‖u‖ * ‖v‖) * (‖u‖ * ‖w‖) := by
          have hvw : |⟪v, w⟫| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
          have huv : |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
          have huw : |⟪u, w⟫| ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w
          gcongr
  have hcomb :
      (t⁻¹ - 1) * (‖v‖ * ‖w‖) + (1 / 100 : ℝ) * t⁻¹ ^ 3 * (‖u‖ * ‖v‖) * (‖u‖ * ‖w‖) =
      (t⁻¹ ^ 3 - 1) * (‖v‖ * ‖w‖) := by
    have hu_sq : ‖u‖ ^ 2 / 100 = 1 - t ^ 2 := by
      dsimp [t, s] at ht_sq ⊢
      linarith
    have hcoeff : t⁻¹ - 1 + (‖u‖ ^ 2 / 100) * t⁻¹ ^ 3 = t⁻¹ ^ 3 - 1 := by
      rw [hu_sq]
      field_simp [ht_pos.ne']
      ring
    calc (t⁻¹ - 1) * (‖v‖ * ‖w‖) + (1 / 100 : ℝ) * t⁻¹ ^ 3 * (‖u‖ * ‖v‖) * (‖u‖ * ‖w‖)
        = (t⁻¹ - 1 + (‖u‖ ^ 2 / 100) * t⁻¹ ^ 3) * (‖v‖ * ‖w‖) := by ring
      _ = (t⁻¹ ^ 3 - 1) * (‖v‖ * ‖w‖) := by rw [hcoeff]
  calc |((t⁻¹ - 1) * ⟪v, w⟫ + (1 / 100 : ℝ) * t⁻¹ ^ 3 * ⟪u, v⟫ * ⟪u, w⟫)|
      ≤ (t⁻¹ ^ 3 - 1) * (‖v‖ * ‖w‖) := hcomb ▸ h1
    _ ≤ ((1 : ℝ) / 10) * (‖v‖ * ‖w‖) := by
        gcongr
    _ = ((1 : ℝ) / 10) * ‖v‖ * ‖w‖ := by ring

/-- Spectral/affine normalization and finite patch localization: every smooth curved graph patch
`{ (u, φ u) | ‖u‖ < r / 2 }` in `ℝ^(d + 1)` (`d ≥ 2`) has a canonical Hessian signature
`k` (`d ≤ 2k ≤ 2d`) such that its restriction estimate on `B(0, r / 2)` implies one for some
smooth `1 / 10`-Hessian perturbation of `Q_{d, k}` on `B(0, 2)`, and is implied by uniform
restriction estimates for all such smooth `1 / 10`-Hessian perturbations of `Q_{d, k}`. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ p q : ℝ≥0∞, 1 ≤ p → p < ⊤ → 1 ≤ q → q < ⊤ →
    ∀ (φ : Space d → ℝ) (r c : ℝ), 0 < r → 0 < c →
      ContDiffOn ℝ ∞ φ (Metric.ball 0 (2 * r)) →
      φ 0 = 0 → fderiv ℝ φ 0 = 0 →
      (∀ u ∈ Metric.ball 0 (2 * r), ∀ v ∈ Metric.ball 0 (2 * r),
        c * ‖u - v‖ ≤ ‖fderiv ℝ φ u - fderiv ℝ φ v‖) →
      let Rest (g : Space d → ℝ) (R : ℝ) : Prop :=
        ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
          (∫⁻ u in Metric.ball (0 : Space d) R,
            ‖𝓕 (f : Space (d + 1) → ℂ)
              (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (g u)))‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤
          ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume
      let Pert (E : Space d → ℝ) : Prop :=
        ContDiffOn ℝ ∞ E (Metric.ball 0 2) ∧
        E 0 = 0 ∧ fderiv ℝ E 0 = 0 ∧ fderiv ℝ (fderiv ℝ E) 0 = 0 ∧
        ∀ u ∈ Metric.ball 0 2, ‖fderiv ℝ (fderiv ℝ E) u‖ ≤ (1 : ℝ) / 10
      ∃ k : ℕ, d ≤ 2 * k ∧ k ≤ d ∧
        let Q (u : Space d) : ℝ :=
          (1 / 2 : ℝ) * ∑ i : Fin d, (if (i : ℕ) < k then (1 : ℝ) else -1) * (WithLp.ofLp u i) ^ 2
        (Rest φ (r / 2) → ∃ E, Pert E ∧ Rest (fun u => Q u + E u) (1 / 2)) ∧
        ((∀ E, Pert E → Rest (fun u => Q u + E u) (1 / 2)) → Rest φ (r / 2))

/-- Unconditional equivalence between the sphere restriction estimate on `S^d` and the explicit
normalized spherical cap graph `u ↦ 100 * (1 - √(1 - ‖u‖^2 / 100))` on `B(0, 1 / 2)`. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ p q : ℝ≥0∞, 1 ≤ p → p < ⊤ → 1 ≤ q → q < ⊤ →
    (RestrictionEstimate p q (Metric.sphere (0 : Space (d + 1)) 1) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
        (∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ)
            (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
              (100 * (1 - Real.sqrt (1 - ‖u‖ ^ 2 / 100)))))‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤
        ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume)

/-- Perturbation stability in the super-Stein-Tomas range: any smooth `1 / 10`-Hessian
perturbation `Q_{d, k} + E` on `B(0, 2)` has the same Fourier restriction property on `B(0, 1 / 2)`
as the pure canonical quadric `Q_{d, k}`. -/
def H3 : Prop :=
  ∀ d k : ℕ, 2 ≤ d → d ≤ 2 * k → k ≤ d → ∀ p q : ℝ≥0∞,
    (2 * (((d + 1 : ℕ) : ℝ≥0∞) + 1)) / (((d + 1 : ℕ) : ℝ≥0∞) + 3) < p →
    p < (2 * ((d + 1 : ℕ) : ℝ≥0∞)) / (((d + 1 : ℕ) : ℝ≥0∞) + 1) →
    1 ≤ q → q < 2 →
    (((d + 1 : ℕ) : ℝ≥0∞) + 1) * (1 - p⁻¹) ≤ (((d + 1 : ℕ) : ℝ≥0∞) - 1) * q⁻¹ →
    ∀ E : Space d → ℝ,
      ContDiffOn ℝ ∞ E (Metric.ball 0 2) →
      E 0 = 0 → fderiv ℝ E 0 = 0 → fderiv ℝ (fderiv ℝ E) 0 = 0 →
      (∀ u ∈ Metric.ball 0 2, ‖fderiv ℝ (fderiv ℝ E) u‖ ≤ (1 : ℝ) / 10) →
      ((∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
          (∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ)
              (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
                (((1 / 2 : ℝ) * ∑ i : Fin d,
                    (if (i : ℕ) < k then (1 : ℝ) else -1) * (WithLp.ofLp u i) ^ 2) + E u)))‖ₑ ^
              q.toReal) ^ (1 / q.toReal) ≤
          ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume) ↔
        (∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
          (∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ)
              (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
                ((1 / 2 : ℝ) * ∑ i : Fin d,
                  (if (i : ℕ) < k then (1 : ℝ) else -1) * (WithLp.ofLp u i) ^ 2)))‖ₑ ^
              q.toReal) ^ (1 / q.toReal) ≤
          ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume))

/-- Signature equivalence in the super-Stein-Tomas range: every canonical quadric `Q_{d, k}`
(`d ≤ 2k ≤ 2d`) has the same Fourier restriction property on `B(0, 1 / 2)` as the elliptic
paraboloid `Q_{d, d}`. -/
def H4 : Prop :=
  ∀ d k : ℕ, 2 ≤ d → d ≤ 2 * k → k ≤ d → ∀ p q : ℝ≥0∞,
    (2 * (((d + 1 : ℕ) : ℝ≥0∞) + 1)) / (((d + 1 : ℕ) : ℝ≥0∞) + 3) < p →
    p < (2 * ((d + 1 : ℕ) : ℝ≥0∞)) / (((d + 1 : ℕ) : ℝ≥0∞) + 1) →
    1 ≤ q → q < 2 →
    (((d + 1 : ℕ) : ℝ≥0∞) + 1) * (1 - p⁻¹) ≤ (((d + 1 : ℕ) : ℝ≥0∞) - 1) * q⁻¹ →
    ((∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
        (∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ)
            (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
              ((1 / 2 : ℝ) * ∑ i : Fin d,
                (if (i : ℕ) < k then (1 : ℝ) else -1) * (WithLp.ofLp u i) ^ 2)))‖ₑ ^
            q.toReal) ^ (1 / q.toReal) ≤
        ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
        (∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
          ‖𝓕 (f : Space (d + 1) → ℂ)
            (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
              ((1 / 2 : ℝ) * ∑ i : Fin d,
                (if (i : ℕ) < d then (1 : ℝ) else -1) * (WithLp.ofLp u i) ^ 2)))‖ₑ ^
            q.toReal) ^ (1 / q.toReal) ≤
        ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_294500_R1_H4_R1_H4_R1.H3 := by
  intro hH1 hH2 hH3 hH4 d hd p q hp_gt hp_lt hq1 hq_lt2 hknapp φ r c hr hc hφ_cd hφ0 hDφ0 hmono
  have hp_st_ge1 : (1 : ℝ≥0∞) ≤ (2 * (((d + 1 : ℕ) : ℝ≥0∞) + 1)) / (((d + 1 : ℕ) : ℝ≥0∞) + 3) := by
    have hden_ne_zero : (((d + 1 : ℕ) : ℝ≥0∞) + 3) ≠ 0 := by positivity
    have hden_ne_top : (((d + 1 : ℕ) : ℝ≥0∞) + 3) ≠ ⊤ := by finiteness
    rw [ENNReal.le_div_iff_mul_le (Or.inl hden_ne_zero) (Or.inl hden_ne_top), one_mul]
    have hnat : (d + 1) + 3 ≤ 2 * ((d + 1) + 1) := by omega
    exact_mod_cast hnat
  have hp1 : 1 ≤ p := hp_st_ge1.trans hp_gt.le
  have hp_lt_top : p < ⊤ := lt_of_lt_of_le hp_lt le_top
  have hq_lt_top : q < ⊤ := lt_of_lt_of_le hq_lt2 le_top
  have hSph_iff_cap := hH2 d hd p q hp1 hp_lt_top hq1 hq_lt_top
  have hcap_eq : ∀ u : Space d,
      ((1 / 2 : ℝ) * ∑ i : Fin d,
          (if (i : ℕ) < d then (1 : ℝ) else -1) * (WithLp.ofLp u i) ^ 2) + sphErr d u =
        100 * (1 - Real.sqrt (1 - ‖u‖ ^ 2 / 100)) := by
    intro u
    change quadForm d d u + (sphCap d u - quadForm d d u) = sphCap d u
    ring
  have hcap_iff_ell :=
    hH3 d d hd (by omega) le_rfl p q hp_gt hp_lt hq1 hq_lt2 hknapp (sphErr d)
      (sphErr_contDiffOn d) (sphErr_zero d) (fderiv_sphErr_zero d) (fderiv_fderiv_sphErr_zero d)
      (fun u hu => norm_fderiv_fderiv_sphErr_le hu)
  have hSph_iff_ell :
      RestrictionEstimate p q (Metric.sphere (0 : Space (d + 1)) 1) ↔
        ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
          (∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ)
              (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u)
                ((1 / 2 : ℝ) * ∑ i : Fin d,
                  (if (i : ℕ) < d then (1 : ℝ) else -1) * (WithLp.ofLp u i) ^ 2)))‖ₑ ^
              q.toReal) ^ (1 / q.toReal) ≤
          ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume := by
    rw [hSph_iff_cap]
    simpa only [hcap_eq] using hcap_iff_ell
  obtain ⟨k, hk1, hk2, hdown, hup⟩ :=
    hH1 d hd p q hp1 hp_lt_top hq1 hq_lt_top φ r c hr hc hφ_cd hφ0 hDφ0 hmono
  have hquad_iff_ell := hH4 d k hd hk1 hk2 p q hp_gt hp_lt hq1 hq_lt2 hknapp
  constructor
  · intro hφ_rest
    obtain ⟨E, ⟨hE_cd, hE0, hDE0, hD2E0, hD2E_le⟩, hE_rest⟩ := hdown hφ_rest
    have hQk :=
      (hH3 d k hd hk1 hk2 p q hp_gt hp_lt hq1 hq_lt2 hknapp E hE_cd hE0 hDE0 hD2E0 hD2E_le).mp
        hE_rest
    exact hSph_iff_ell.mpr (hquad_iff_ell.mp hQk)
  · intro hSph_rest
    have hQk := hquad_iff_ell.mpr (hSph_iff_ell.mp hSph_rest)
    refine hup fun E ⟨hE_cd, hE0, hDE0, hD2E0, hD2E_le⟩ => ?_
    exact (hH3 d k hd hk1 hk2 p q hp_gt hp_lt hq1 hq_lt2 hknapp E hE_cd hE0 hDE0 hD2E0 hD2E_le).mpr
      hQk

end OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1
