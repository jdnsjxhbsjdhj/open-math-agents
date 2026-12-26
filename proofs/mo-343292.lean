import OMAStatements.S_mo_343292
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Disproof of MO 343292 (conjugate points vs unique connecting curves)

On `ℝ²` consider the smooth warped-product Riemannian metric
`g(x, y) = diag((1 + y²)⁻¹, 1)`, zero force field `F ≡ 0` (ordinary geodesics), and the compact
smooth regular sublevel ellipse
`M = {(x, y) ∈ ℝ² | (4 / π²) (x - π / 2)² + y² ≤ 1}`.

The geodesic equations integrate in closed form: `x' / (1 + y²) = ℓ` is constant and
`y'' + ℓ² y = 0`. Every pair of points in `M` has `|x₁ - x₀| ≤ π` and is joined by a unique
affine geodesic `γ : [0, 1] → M` (and, when `x ≠ y`, a unique unit-speed geodesic
`γ : [0, T] → M` with `T > 0`): vertical segments when `x₀ = x₁`, the equator `(t, 0)` when
`|x₁ - x₀| = π`, and for `0 < |x₁ - x₀| < π` via the strictly increasing closed-form function
`Φ(u) = u + ((y₀ + y₁)² / 4) F₊(u / 2) + ((y₀ - y₁)² / 4) F₋(u / 2)` on `(0, π)`. Strict
geodesic convexity of `M` follows from `ρ''(t) > 0` at every stationary point of `ρ ∘ γ` with
`ρ(t) ≥ 0` and `|x(t) - π / 2| ≤ π / 2` (using `4 / π² > 2 / 5`).

Yet along the unit-speed equator `γ₀(t) = (t, 0) ∈ M` (`t ∈ [0, π]`), `exp_{(0,0)}(t, (vₓ, vᵧ))`
has second coordinate `(vᵧ / vₓ) sin(vₓ t)` for `vₓ > 0`, whose full differential at
`(π, (1, 0))` vanishes identically, so `D_{t, ξ} exp_{(0,0)}(π, (1, 0))` is not surjective
(rank `1 < 2`). Thus `(0, 0)` and `(π, 0)` are conjugate points in `M`.
-/

namespace Mo343292Proof

private abbrev R2 : Type := Fin 2 → ℝ

private noncomputable def cEll : ℝ := 4 / Real.pi ^ 2

private lemma cEll_pos : 0 < cEll := by
  unfold cEll
  positivity

private lemma cEll_gt_two_fifths : (2 : ℝ) / 5 < cEll := by
  unfold cEll
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsq : Real.pi ^ 2 < 10 := by nlinarith
  rw [div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos hpi0)]
  linarith

private noncomputable def rho (x : R2) : ℝ :=
  cEll * (x 0 - Real.pi / 2) ^ 2 + (x 1) ^ 2 - 1

private noncomputable def gMat (x : R2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 + (x 1) ^ 2)⁻¹, 0], ![0, 1]]

private noncomputable def gInvMat (x : R2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 + (x 1) ^ 2, 0], ![0, 1]]

private def fZero (_ _ : R2) : R2 := 0

private lemma one_add_sq_pos (y : ℝ) : 0 < 1 + y ^ 2 := by positivity

private lemma one_add_sq_ne (y : ℝ) : 1 + y ^ 2 ≠ 0 := ne_of_gt (one_add_sq_pos y)

private lemma gMat_inv (x : R2) : (gMat x)⁻¹ = gInvMat x := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gMat, gInvMat, Matrix.mul_apply, Fin.sum_univ_two, one_add_sq_ne]

private lemma gMat_isSmooth : OMA.S_mo_343292.IsSmoothRiemannianMetric gMat := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 => (1 + (x 1) ^ 2)⁻¹)
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 => 1 + (x 1) ^ 2) :=
        contDiff_const.add ((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2)
      exact h1.inv (fun x => one_add_sq_ne (x 1))
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  · intro x i j
    fin_cases i <;> fin_cases j <;> simp [gMat]
  · intro x v hv
    unfold OMA.S_mo_343292.gInner
    simp only [Fin.sum_univ_two, gMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, add_zero, zero_add, one_mul]
    have h0 : 0 ≤ (1 + (x 1) ^ 2)⁻¹ * v 0 * v 0 := by
      have : (1 + (x 1) ^ 2)⁻¹ * v 0 * v 0 = (1 + (x 1) ^ 2)⁻¹ * (v 0) ^ 2 := by ring
      rw [this]; positivity
    have h1 : 0 ≤ v 1 * v 1 := mul_self_nonneg (v 1)
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro h
        apply hv
        ext i; fin_cases i <;> assumption
      have : 0 < v 1 * v 1 := mul_self_pos.mpr hv1
      linarith
    · have : 0 < (1 + (x 1) ^ 2)⁻¹ * v 0 * v 0 := by
        have hp : 0 < (1 + (x 1) ^ 2)⁻¹ := inv_pos.mpr (one_add_sq_pos (x 1))
        have hq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hv0
        nlinarith
      linarith

private lemma fZero_isSmooth : OMA.S_mo_343292.IsSmoothForce fZero := by
  intro k
  exact contDiff_const

private lemma hasFDerivAt_g00 (x : R2) :
    HasFDerivAt (fun y : R2 => (1 + (y 1) ^ 2)⁻¹)
      ((-(2 * x 1) / (1 + (x 1) ^ 2) ^ 2) •
        (ContinuousLinearMap.proj (1 : Fin 2) (R := ℝ) (φ := fun _ : Fin 2 => ℝ))) x := by
  have hp : HasFDerivAt (fun y : R2 => y 1)
      (ContinuousLinearMap.proj (1 : Fin 2) (R := ℝ) (φ := fun _ : Fin 2 => ℝ)) x :=
    (ContinuousLinearMap.proj (1 : Fin 2) (R := ℝ) (φ := fun _ : Fin 2 => ℝ)).hasFDerivAt
  have hsq : HasFDerivAt (fun y : R2 => (y 1) ^ 2)
      ((2 * x 1) •
        (ContinuousLinearMap.proj (1 : Fin 2) (R := ℝ) (φ := fun _ : Fin 2 => ℝ))) x :=
    (hp.pow 2).congr_fderiv (by ext v; simp [smul_eq_mul])
  have hadd : HasFDerivAt (fun y : R2 => 1 + (y 1) ^ 2)
      ((2 * x 1) •
        (ContinuousLinearMap.proj (1 : Fin 2) (R := ℝ) (φ := fun _ : Fin 2 => ℝ))) x :=
    ((hasFDerivAt_const (1 : ℝ) x).add hsq).congr_fderiv (by simp)
  have hinv := (hasDerivAt_inv (one_add_sq_ne (x 1))).comp_hasFDerivAt x hadd
  refine hinv.congr_fderiv ?_
  ext v
  simp [smul_eq_mul]
  ring

private lemma fderiv_g00_single (x : R2) (i : Fin 2) :
    fderiv ℝ (fun y : R2 => gMat y 0 0) x (Pi.single i 1) =
      if i = 1 then -(2 * x 1) / (1 + (x 1) ^ 2) ^ 2 else 0 := by
  have h := (hasFDerivAt_g00 x).fderiv
  change fderiv ℝ (fun y : R2 => (1 + (y 1) ^ 2)⁻¹) x (Pi.single i 1) = _
  rw [h]
  fin_cases i <;> simp

private lemma fderiv_g_const {i j : Fin 2} (h : ¬(i = 0 ∧ j = 0)) (x v : R2) :
    fderiv ℝ (fun y : R2 => gMat y i j) x v = 0 := by
  fin_cases i <;> fin_cases j
  · exact absurd ⟨rfl, rfl⟩ h
  · change fderiv ℝ (fun _ : R2 => (0 : ℝ)) x v = 0; simp
  · change fderiv ℝ (fun _ : R2 => (0 : ℝ)) x v = 0; simp
  · change fderiv ℝ (fun _ : R2 => (1 : ℝ)) x v = 0; simp

private lemma christoffel_val (x : R2) (k i j : Fin 2) :
    OMA.S_mo_343292.christoffel gMat x k i j =
      if k = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then -(x 1) / (1 + (x 1) ^ 2)
      else if k = 1 ∧ i = 0 ∧ j = 0 then x 1 / (1 + (x 1) ^ 2) ^ 2
      else 0 := by
  unfold OMA.S_mo_343292.christoffel
  rw [gMat_inv]
  have hd : 1 + (x 1) ^ 2 ≠ 0 := one_add_sq_ne (x 1)
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, gInvMat, fderiv_g00_single, fderiv_g_const]
  · field_simp [hd]
  · field_simp [hd]
  · field_simp [hd]

private lemma christoffel_000 (x : R2) : OMA.S_mo_343292.christoffel gMat x 0 0 0 = 0 := by
  simp [christoffel_val]

private lemma christoffel_001 (x : R2) :
    OMA.S_mo_343292.christoffel gMat x 0 0 1 = -(x 1) / (1 + (x 1) ^ 2) := by
  simp [christoffel_val]

private lemma christoffel_010 (x : R2) :
    OMA.S_mo_343292.christoffel gMat x 0 1 0 = -(x 1) / (1 + (x 1) ^ 2) := by
  simp [christoffel_val]

private lemma christoffel_011 (x : R2) : OMA.S_mo_343292.christoffel gMat x 0 1 1 = 0 := by
  simp [christoffel_val]

private lemma christoffel_100 (x : R2) :
    OMA.S_mo_343292.christoffel gMat x 1 0 0 = x 1 / (1 + (x 1) ^ 2) ^ 2 := by
  simp [christoffel_val]

private lemma christoffel_101 (x : R2) : OMA.S_mo_343292.christoffel gMat x 1 0 1 = 0 := by
  simp [christoffel_val]

private lemma christoffel_110 (x : R2) : OMA.S_mo_343292.christoffel gMat x 1 1 0 = 0 := by
  simp [christoffel_val]

private lemma christoffel_111 (x : R2) : OMA.S_mo_343292.christoffel gMat x 1 1 1 = 0 := by
  simp [christoffel_val]

private lemma rho_isCompactSmooth : OMA.S_mo_343292.IsCompactSmoothDomain rho := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rho
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 => x 0 - Real.pi / 2) :=
      (contDiff_apply ℝ ℝ (0 : Fin 2)).sub contDiff_const
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 => x 1) := contDiff_apply ℝ ℝ (1 : Fin 2)
    exact ((contDiff_const.mul (h0.pow 2)).add (h1.pow 2)).sub contDiff_const
  · refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hc : Continuous rho := by
        unfold rho
        continuity
      exact isClosed_le hc continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall (0 : R2)]
      refine ⟨Real.pi + 1, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      change rho x ≤ 0 at hx
      unfold rho at hx
      have hc0 : 0 < cEll := cEll_pos
      have hx0_sq : cEll * (x 0 - Real.pi / 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
      have hx1_sq : (x 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0 - Real.pi / 2)]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hx0_b : |x 0 - Real.pi / 2| ≤ Real.pi / 2 := by
        have hsq : (x 0 - Real.pi / 2) ^ 2 ≤ (Real.pi / 2) ^ 2 := by
          unfold cEll at hx0_sq
          have h4 : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi
          rw [div_mul_eq_mul_div, div_le_one h4] at hx0_sq
          linarith
        nlinarith [sq_abs (x 0 - Real.pi / 2), abs_nonneg (x 0 - Real.pi / 2)]
      have hx1_b : |x 1| ≤ 1 := by
        nlinarith [sq_abs (x 1), abs_nonneg (x 1)]
      rw [pi_norm_le_iff_of_nonneg (by linarith)]
      intro i
      fin_cases i
      · rw [Real.norm_eq_abs]
        change |x 0| ≤ Real.pi + 1
        have hab := abs_le.mp hx0_b
        rw [abs_le]; constructor <;> linarith [hab.1, hab.2, hpi]
      · rw [Real.norm_eq_abs]
        change |x 1| ≤ Real.pi + 1
        linarith [hx1_b, hpi]
  · refine ⟨![Real.pi / 2, 0], ?_⟩
    simp [rho]
  · intro x hx hfd
    have hp0 : HasFDerivAt (fun y : R2 => y 0 - Real.pi / 2)
        (ContinuousLinearMap.proj (0 : Fin 2)) x :=
      ((ContinuousLinearMap.proj (0 : Fin 2) (R := ℝ)
        (φ := fun _ : Fin 2 => ℝ)).hasFDerivAt.sub
        (hasFDerivAt_const (Real.pi / 2) x)).congr_fderiv (by simp)
    have hp1 : HasFDerivAt (fun y : R2 => y 1)
        (ContinuousLinearMap.proj (1 : Fin 2)) x :=
      (ContinuousLinearMap.proj (1 : Fin 2) (R := ℝ) (φ := fun _ : Fin 2 => ℝ)).hasFDerivAt
    have hd : HasFDerivAt rho
        ((2 * cEll * (x 0 - Real.pi / 2)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2) +
          (2 * x 1) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)) x := by
      unfold rho
      have ha := (hp0.pow 2).const_mul cEll
      have hb := hp1.pow 2
      exact ((ha.add hb).sub (hasFDerivAt_const (1 : ℝ) x)).congr_fderiv (by
        ext v; simp [smul_eq_mul]; ring)
    have h0 := congrArg (fun L : R2 →L[ℝ] ℝ => L (Pi.single 0 1)) (hd.fderiv.symm.trans hfd)
    have h1 := congrArg (fun L : R2 →L[ℝ] ℝ => L (Pi.single 1 1)) (hd.fderiv.symm.trans hfd)
    simp at h0 h1
    have hx0 : x 0 - Real.pi / 2 = 0 := h0.resolve_left (ne_of_gt cEll_pos)
    have hx1 : x 1 = 0 := h1
    unfold rho at hx
    rw [hx0, hx1] at hx
    norm_num at hx

private lemma rho_mem_x_bounds {x : R2} (hx : rho x ≤ 0) :
    0 ≤ x 0 ∧ x 0 ≤ Real.pi := by
  unfold rho cEll at hx
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (4 / Real.pi ^ 2) * (x 0 - Real.pi / 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
  have h2 : 4 * (x 0 - Real.pi / 2) ^ 2 ≤ Real.pi ^ 2 := by
    have hps : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi
    rw [div_mul_eq_mul_div, div_le_one hps] at h1
    exact h1
  constructor <;> nlinarith

private lemma rho_mem_cEll_sq_le_one {x : ℝ} (hx : 0 ≤ x ∧ x ≤ Real.pi) :
    cEll * (x - Real.pi / 2) ^ 2 ≤ 1 := by
  unfold cEll
  have hpi : 0 < Real.pi := Real.pi_pos
  have hps : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi
  rw [div_mul_eq_mul_div, div_le_one hps]
  nlinarith

private noncomputable def expX (x₀ y₀ l w t : ℝ) : ℝ :=
  let u := l * t
  x₀ + u + ((y₀ ^ 2 + w ^ 2) / 2) * u +
    ((y₀ ^ 2 - w ^ 2) / 4) * Real.sin (2 * u) +
    (y₀ * w / 2) * (1 - Real.cos (2 * u))

private noncomputable def expY (y₀ l w t : ℝ) : ℝ :=
  y₀ * Real.cos (l * t) + w * Real.sin (l * t)

private noncomputable def myExp (x : R2) (t : ℝ) (ξ : R2) : R2 :=
  if ξ 0 = 0 then
    ![x 0, x 1 + ξ 1 * t]
  else
    let l := ξ 0 / (1 + (x 1) ^ 2)
    let w := ξ 1 / l
    ![expX (x 0) (x 1) l w t, expY (x 1) l w t]

private lemma hasDerivAt_expY (y₀ l w t : ℝ) :
    HasDerivAt (expY y₀ l w) (l * (-y₀ * Real.sin (l * t) + w * Real.cos (l * t))) t := by
  unfold expY
  have hu : HasDerivAt (fun s => l * s) l t := by
    simpa using (hasDerivAt_id t).const_mul l
  have hc := (Real.hasDerivAt_cos (l * t)).comp t hu |>.const_mul y₀
  have hs := (Real.hasDerivAt_sin (l * t)).comp t hu |>.const_mul w
  exact (hc.add hs).congr_deriv (by ring)

private lemma hasDerivAt_expY' (y₀ l w t : ℝ) :
    HasDerivAt (fun s => l * (-y₀ * Real.sin (l * s) + w * Real.cos (l * s)))
      (-(l ^ 2) * expY y₀ l w t) t := by
  unfold expY
  have hu : HasDerivAt (fun s => l * s) l t := by
    simpa using (hasDerivAt_id t).const_mul l
  have hs := (Real.hasDerivAt_sin (l * t)).comp t hu |>.const_mul (-y₀)
  have hc := (Real.hasDerivAt_cos (l * t)).comp t hu |>.const_mul w
  exact ((hs.add hc).const_mul l).congr_deriv (by ring)

private lemma hasDerivAt_expX (x₀ y₀ l w t : ℝ) :
    HasDerivAt (expX x₀ y₀ l w) (l * (1 + (expY y₀ l w t) ^ 2)) t := by
  unfold expX expY
  have hu : HasDerivAt (fun s => l * s) l t := by
    simpa using (hasDerivAt_id t).const_mul l
  have h2u : HasDerivAt (fun s => 2 * (l * s)) (2 * l) t := by
    simpa [mul_assoc] using hu.const_mul 2
  have h1 : HasDerivAt (fun s => x₀ + l * s) l t :=
    (hasDerivAt_const t x₀).add hu |>.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s => ((y₀ ^ 2 + w ^ 2) / 2) * (l * s))
      (((y₀ ^ 2 + w ^ 2) / 2) * l) t := hu.const_mul _
  have h3 : HasDerivAt (fun s => ((y₀ ^ 2 - w ^ 2) / 4) * Real.sin (2 * (l * s)))
      (((y₀ ^ 2 - w ^ 2) / 4) * (Real.cos (2 * (l * t)) * (2 * l))) t :=
    ((Real.hasDerivAt_sin _).comp t h2u).const_mul _
  have h4 : HasDerivAt (fun s => (y₀ * w / 2) * (1 - Real.cos (2 * (l * s))))
      ((y₀ * w / 2) * (Real.sin (2 * (l * t)) * (2 * l))) t := by
    have hc := ((Real.hasDerivAt_cos _).comp t h2u)
    exact (((hasDerivAt_const t (1 : ℝ)).sub hc).const_mul _).congr_deriv (by ring)
  refine (((h1.add h2).add h3).add h4).congr_deriv ?_
  have hsc : Real.sin (2 * (l * t)) = 2 * Real.sin (l * t) * Real.cos (l * t) :=
    Real.sin_two_mul (l * t)
  have hcc : Real.cos (2 * (l * t)) = 2 * Real.cos (l * t) ^ 2 - 1 :=
    Real.cos_two_mul (l * t)
  have hpy : Real.sin (l * t) ^ 2 + Real.cos (l * t) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (l * t)
  rw [hsc, hcc]
  linear_combination -l * w ^ 2 * hpy

private lemma hasDerivAt_const_add_mul (a b t : ℝ) :
    HasDerivAt (fun r : ℝ => a + b * r) b t :=
  ((hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul b)).congr_deriv (by ring)

private lemma hasDerivAt_one_sub (t : ℝ) : HasDerivAt (fun r : ℝ => 1 - r) (-1) t :=
  ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)

private lemma hasDerivAt_expX' (_x₀ y₀ l w t : ℝ) :
    HasDerivAt (fun s => l * (1 + (expY y₀ l w s) ^ 2))
      (2 * l * expY y₀ l w t * (l * (-y₀ * Real.sin (l * t) + w * Real.cos (l * t)))) t := by
  have hy := hasDerivAt_expY y₀ l w t
  have hsq : HasDerivAt (fun s => (expY y₀ l w s) ^ 2)
      (2 * expY y₀ l w t * (l * (-y₀ * Real.sin (l * t) + w * Real.cos (l * t)))) t :=
    (hy.pow 2).congr_deriv (by ring)
  exact (((hasDerivAt_const t (1 : ℝ)).add hsq).const_mul l).congr_deriv (by ring)

private lemma deriv_pi_apply {γ : ℝ → R2} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) (k : Fin 2) :
    (deriv γ t) k = deriv (fun s => γ s k) t := by
  have hk : HasDerivAt (fun s => γ s k) ((deriv γ t) k) t :=
    (ContinuousLinearMap.proj k (R := ℝ) (φ := fun _ : Fin 2 => ℝ)).hasFDerivAt.comp_hasDerivAt
      t hγ.hasDerivAt
  exact hk.deriv.symm

private lemma myExp_ode (x ξ : R2) :
    OMA.S_mo_343292.IsGenCurve gMat fZero (fun t => myExp x t ξ) := by
  by_cases hv : ξ 0 = 0
  · have hfn : (fun t => myExp x t ξ) = fun t => ![x 0, x 1 + ξ 1 * t] := by
      ext t i; simp [myExp, hv]
    rw [hfn]
    refine ⟨?_, ?_⟩
    · rw [contDiff_pi]
      intro i
      fin_cases i
      · exact contDiff_const
      · exact contDiff_const.add (contDiff_const.mul contDiff_id)
    · intro t
      have hderiv0 : ∀ s, deriv (fun r => (![x 0, x 1 + ξ 1 * r] : R2) 0) s = 0 := fun s =>
        deriv_const s (x 0)
      have hderiv1 : ∀ s, deriv (fun r => (![x 0, x 1 + ξ 1 * r] : R2) 1) s = ξ 1 := fun s =>
        (hasDerivAt_const_add_mul (x 1) (ξ 1) s).deriv
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simp only [Fin.sum_univ_two, christoffel_000, christoffel_001, christoffel_010,
          christoffel_011, fZero, Pi.zero_apply, hderiv0]
        rw [deriv_const]; ring
      · simp only [Fin.sum_univ_two, christoffel_100, christoffel_101, christoffel_110,
          christoffel_111, fZero, Pi.zero_apply, hderiv0, hderiv1]
        rw [deriv_const]; ring
  · set l : ℝ := ξ 0 / (1 + (x 1) ^ 2)
    set w : ℝ := ξ 1 / l
    have hfn : (fun t => myExp x t ξ) =
        fun t => ![expX (x 0) (x 1) l w t, expY (x 1) l w t] := by
      ext t i; simp [myExp, hv, l, w]
    rw [hfn]
    refine ⟨?_, ?_⟩
    · rw [contDiff_pi]
      intro i
      fin_cases i
      · unfold expX
        have hu : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => l * t) := contDiff_const.mul contDiff_id
        have h2u : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 2 * (l * t)) := contDiff_const.mul hu
        exact (((contDiff_const.add hu).add (contDiff_const.mul hu)).add
          (contDiff_const.mul (Real.contDiff_sin.comp h2u))).add
          (contDiff_const.mul (contDiff_const.sub (Real.contDiff_cos.comp h2u)))
      · unfold expY
        have hu : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => l * t) := contDiff_const.mul contDiff_id
        exact (contDiff_const.mul (Real.contDiff_cos.comp hu)).add
          (contDiff_const.mul (Real.contDiff_sin.comp hu))
    · intro t
      have hd0 : ∀ s, deriv (fun r => (![expX (x 0) (x 1) l w r, expY (x 1) l w r] : R2) 0) s =
          l * (1 + (expY (x 1) l w s) ^ 2) := fun s => (hasDerivAt_expX _ _ _ _ s).deriv
      have hd1 : ∀ s, deriv (fun r => (![expX (x 0) (x 1) l w r, expY (x 1) l w r] : R2) 1) s =
          l * (-x 1 * Real.sin (l * s) + w * Real.cos (l * s)) :=
        fun s => (hasDerivAt_expY _ _ _ s).deriv
      have hdd0 : deriv (fun s => deriv
          (fun r => (![expX (x 0) (x 1) l w r, expY (x 1) l w r] : R2) 0) s) t =
          2 * l * expY (x 1) l w t *
            (l * (-x 1 * Real.sin (l * t) + w * Real.cos (l * t))) := by
        simp_rw [hd0]; exact (hasDerivAt_expX' (x 0) (x 1) l w t).deriv
      have hdd1 : deriv (fun s => deriv
          (fun r => (![expX (x 0) (x 1) l w r, expY (x 1) l w r] : R2) 1) s) t =
          -(l ^ 2) * expY (x 1) l w t := by
        simp_rw [hd1]; exact (hasDerivAt_expY' _ _ _ t).deriv
      have hpos : 1 + (expY (x 1) l w t) ^ 2 ≠ 0 := one_add_sq_ne _
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rw [hdd0]
        simp only [Fin.sum_univ_two, christoffel_000, christoffel_001, christoffel_010,
          christoffel_011, fZero, Pi.zero_apply, hd0, hd1]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [hpos]; ring
      · simp only [Fin.sum_univ_two, christoffel_100, christoffel_101, christoffel_110,
          christoffel_111, fZero, Pi.zero_apply, hdd1, hd0]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [hpos]; ring

private lemma myExp_zero (x ξ : R2) : myExp x 0 ξ = x := by
  by_cases hv : ξ 0 = 0
  · ext i; fin_cases i <;> simp [myExp, hv]
  · ext i; fin_cases i <;> simp [myExp, hv, expX, expY]

private lemma myExp_deriv_zero (x ξ : R2) : deriv (fun t => myExp x t ξ) 0 = ξ := by
  have hcd := (myExp_ode x ξ).1
  have hdiff : DifferentiableAt ℝ (fun t => myExp x t ξ) 0 :=
    (hcd.differentiable (by simp)).differentiableAt
  ext k
  rw [deriv_pi_apply hdiff k]
  by_cases hv : ξ 0 = 0
  · have hfn : ∀ t, myExp x t ξ = ![x 0, x 1 + ξ 1 * t] := fun t => by
      ext i; simp [myExp, hv]
    simp_rw [hfn]
    fin_cases k
    · change deriv (fun _ : ℝ => x 0) 0 = ξ 0; rw [deriv_const, hv]
    · exact (hasDerivAt_const_add_mul (x 1) (ξ 1) 0).deriv
  · set l : ℝ := ξ 0 / (1 + (x 1) ^ 2)
    have hl : l ≠ 0 := div_ne_zero hv (one_add_sq_ne (x 1))
    set w : ℝ := ξ 1 / l
    have hfn : ∀ t, myExp x t ξ = ![expX (x 0) (x 1) l w t, expY (x 1) l w t] := fun t => by
      ext i; simp [myExp, hv, l, w]
    simp_rw [hfn]
    fin_cases k
    · change deriv (expX (x 0) (x 1) l w) 0 = ξ 0
      rw [(hasDerivAt_expX _ _ _ _ 0).deriv]
      simp [expY, l, div_mul_cancel₀ _ (one_add_sq_ne (x 1))]
    · change deriv (expY (x 1) l w) 0 = ξ 1
      rw [(hasDerivAt_expY _ _ _ 0).deriv]
      simp [w, mul_div_cancel₀ _ hl]

private lemma contDiff_top_deriv_diff {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Differentiable ℝ (deriv f) := by
  have h2 : ContDiff ℝ 2 f :=
    hf.of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
      WithTop.coe_le_coe.mpr le_top)
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp h2).2.2
  exact h1.differentiable (by simp)

private lemma ellipse_dd_pos {c l X Y Z : ℝ} (hc : (2 : ℝ) / 5 < c) (hl : l ≠ 0)
    (hcX2 : c * X ^ 2 ≤ 1) (hstat : c * l * X * (1 + Y ^ 2) = -Y * Z) :
    0 < 2 * c * (l * (1 + Y ^ 2)) ^ 2 +
      4 * c * l * X * Y * Z + 2 * Z ^ 2 - 2 * l ^ 2 * Y ^ 2 := by
  set s : ℝ := Y ^ 2
  have hs0 : 0 ≤ s := sq_nonneg Y
  have h1s : 0 < 1 + s := one_add_sq_pos Y
  have h1sne : 1 + s ≠ 0 := ne_of_gt h1s
  have hsub : c * l * X = -Y * Z / (1 + s) := eq_div_of_mul_eq h1sne hstat
  have h2eq : 2 * c * (l * (1 + s)) ^ 2 + 4 * c * l * X * Y * Z + 2 * Z ^ 2 - 2 * l ^ 2 * s =
      2 * l ^ 2 * (c * (1 + s) ^ 2 - s) + 2 * Z ^ 2 * (1 - s) / (1 + s) := by
    have hrw : 4 * c * l * X * Y * Z = 4 * (c * l * X) * Y * Z := by ring
    rw [hrw, hsub]
    have hys : Y ^ 2 = s := rfl
    field_simp [h1sne]
    linear_combination -4 * Z ^ 2 * hys
  rw [h2eq]
  have hl2 : 0 < l ^ 2 := sq_pos_of_ne_zero hl
  by_cases hs1 : s ≤ 1
  · have ht1 : 0 < c * (1 + s) ^ 2 - s := by nlinarith
    have ht2 : 0 ≤ 2 * Z ^ 2 * (1 - s) / (1 + s) :=
      div_nonneg (by nlinarith [sq_nonneg Z]) (le_of_lt h1s)
    nlinarith
  · have hsgt : 1 < s := lt_of_not_ge hs1
    have hspos : 0 < s := by linarith
    have hsq_rel : s * Z ^ 2 ≤ c * l ^ 2 * (1 + s) ^ 2 := by
      have he : (-Y * Z) ^ 2 = (c * l * X * (1 + s)) ^ 2 := congrArg (· ^ 2) hstat.symm
      have h1 : s * Z ^ 2 = c * (c * X ^ 2) * l ^ 2 * (1 + s) ^ 2 := by
        dsimp [s]; linarith
      rw [h1]
      have hfac : 0 ≤ c * l ^ 2 * (1 + s) ^ 2 := by positivity
      nlinarith
    have hZ_le : Z ^ 2 ≤ c * l ^ 2 * (1 + s) ^ 2 / s :=
      (le_div_iff₀ hspos).mpr (by linarith)
    have hneg_fac : 2 * (1 - s) / (1 + s) < 0 :=
      div_neg_of_neg_of_pos (by linarith) h1s
    have hlow : 2 * (c * l ^ 2 * (1 + s) ^ 2 / s) * (1 - s) / (1 + s) ≤
        2 * Z ^ 2 * (1 - s) / (1 + s) := by
      have hmul := mul_le_mul_of_nonpos_right hZ_le (le_of_lt hneg_fac)
      have ha : 2 * (c * l ^ 2 * (1 + s) ^ 2 / s) * (1 - s) / (1 + s) =
          (c * l ^ 2 * (1 + s) ^ 2 / s) * (2 * (1 - s) / (1 + s)) := by ring
      have hb : 2 * Z ^ 2 * (1 - s) / (1 + s) = Z ^ 2 * (2 * (1 - s) / (1 + s)) := by ring
      linarith
    have hnum : 0 < c * s ^ 3 + (c - 1) * s ^ 2 + c * s + c := by
      have hpoly : 0 < 2 * s * (s - 1) ^ 2 + s ^ 2 + 2 := by nlinarith
      nlinarith [sq_nonneg s]
    have hcomb : 2 * l ^ 2 * (c * (1 + s) ^ 2 - s) +
        2 * (c * l ^ 2 * (1 + s) ^ 2 / s) * (1 - s) / (1 + s) =
        2 * l ^ 2 * (c * s ^ 3 + (c - 1) * s ^ 2 + c * s + c) / s := by
      field_simp [ne_of_gt hspos, h1sne]; ring
    have hpos_r : 0 < 2 * l ^ 2 * (c * s ^ 3 + (c - 1) * s ^ 2 + c * s + c) / s :=
      div_pos (by nlinarith) hspos
    linarith

private lemma myExp_unique {x ξ : R2} {γ : ℝ → R2}
    (hγ : OMA.S_mo_343292.IsGenCurve gMat fZero γ) (h0 : γ 0 = x) (hd0 : deriv γ 0 = ξ) :
    ∀ t : ℝ, γ t = myExp x t ξ := by
  let gx : ℝ → ℝ := fun t => γ t 0
  let gy : ℝ → ℝ := fun t => γ t 1
  have hgx_cd : ContDiff ℝ (⊤ : ℕ∞) gx := (contDiff_pi.mp hγ.1) 0
  have hgy_cd : ContDiff ℝ (⊤ : ℕ∞) gy := (contDiff_pi.mp hγ.1) 1
  have hgx_d : Differentiable ℝ gx := hgx_cd.differentiable (by simp)
  have hgy_d : Differentiable ℝ gy := hgy_cd.differentiable (by simp)
  have hgx'_d : Differentiable ℝ (deriv gx) := contDiff_top_deriv_diff hgx_cd
  have hgy'_d : Differentiable ℝ (deriv gy) := contDiff_top_deriv_diff hgy_cd
  have hode0 : ∀ t, deriv (deriv gx) t -
      2 * gy t / (1 + (gy t) ^ 2) * deriv gx t * deriv gy t = 0 := by
    intro t
    have h := hγ.2 t 0
    simp only [Fin.sum_univ_two, christoffel_000, christoffel_001, christoffel_010,
      christoffel_011, fZero, Pi.zero_apply, zero_mul, add_zero, zero_add] at h
    change deriv (deriv gx) t + (-(gy t) / (1 + gy t ^ 2) * deriv gx t * deriv gy t +
      -(gy t) / (1 + gy t ^ 2) * deriv gy t * deriv gx t) = 0 at h
    linear_combination h
  have hode1 : ∀ t, deriv (deriv gy) t +
      gy t / (1 + (gy t) ^ 2) ^ 2 * (deriv gx t) ^ 2 = 0 := by
    intro t
    have h := hγ.2 t 1
    simp only [Fin.sum_univ_two, christoffel_100, christoffel_101, christoffel_110,
      christoffel_111, fZero, Pi.zero_apply, zero_mul, add_zero] at h
    change deriv (deriv gy) t +
      gy t / (1 + gy t ^ 2) ^ 2 * deriv gx t * deriv gx t = 0 at h
    linarith [show gy t / (1 + gy t ^ 2) ^ 2 * deriv gx t * deriv gx t =
      gy t / (1 + gy t ^ 2) ^ 2 * (deriv gx t) ^ 2 by ring]
  let l : ℝ := ξ 0 / (1 + (x 1) ^ 2)
  have hconst_l : ∀ t, deriv gx t / (1 + (gy t) ^ 2) = l := by
    have hdz : ∀ t, deriv (fun s => deriv gx s / (1 + (gy s) ^ 2)) t = 0 := by
      intro t
      have ha := (hgx'_d t).hasDerivAt
      have hb : HasDerivAt (fun s => 1 + (gy s) ^ 2) (2 * gy t * deriv gy t) t :=
        ((hasDerivAt_const t (1 : ℝ)).add ((hgy_d t).hasDerivAt.pow 2)).congr_deriv (by ring)
      have hq : HasDerivAt (fun s => deriv gx s / (1 + (gy s) ^ 2))
          ((deriv (deriv gx) t * (1 + (gy t) ^ 2) - deriv gx t * (2 * gy t * deriv gy t)) /
            (1 + (gy t) ^ 2) ^ 2) t := ha.div hb (one_add_sq_ne (gy t))
      rw [hq.deriv]
      have hd : 1 + (gy t) ^ 2 ≠ 0 := one_add_sq_ne (gy t)
      have ho := hode0 t
      field_simp [hd] at ho ⊢
      linarith
    intro t
    have hdiff_q : Differentiable ℝ (fun s => deriv gx s / (1 + (gy s) ^ 2)) := fun s =>
      (hgx'_d s).div ((differentiable_const 1).add (hgy_d.pow 2) s) (one_add_sq_ne _)
    have heq := is_const_of_deriv_eq_zero hdiff_q hdz t 0
    rw [heq]
    have hgx0 : deriv gx 0 = ξ 0 := by
      rw [← deriv_pi_apply ((hγ.1.differentiable (by simp)) 0) 0, hd0]
    have hgy0 : gy 0 = x 1 := congrFun h0 1
    simp [l, hgx0, hgy0]
  have hgx_eq : ∀ t, deriv gx t = l * (1 + (gy t) ^ 2) := fun t => by
    have h := hconst_l t
    exact (div_eq_iff (one_add_sq_ne (gy t))).mp h
  have hgy_eq : ∀ t, deriv (deriv gy) t = -(l ^ 2) * gy t := fun t => by
    have ho := hode1 t
    rw [hgx_eq t] at ho
    have hd : 1 + (gy t) ^ 2 ≠ 0 := one_add_sq_ne (gy t)
    field_simp [hd] at ho
    linarith
  have hgx0_val : gx 0 = x 0 := congrFun h0 0
  have hgy0_val : gy 0 = x 1 := congrFun h0 1
  have hgy'0_val : deriv gy 0 = ξ 1 := by
    rw [← deriv_pi_apply ((hγ.1.differentiable (by simp)) 0) 1, hd0]
  by_cases hv : ξ 0 = 0
  · have hl0 : l = 0 := by simp [l, hv]
    have hgy'_const : ∀ t, deriv gy t = ξ 1 := fun t => by
      have heq := is_const_of_deriv_eq_zero hgy'_d (fun s => by rw [hgy_eq s, hl0]; ring) t 0
      rw [heq, hgy'0_val]
    have hgy_lin : ∀ t, gy t = x 1 + ξ 1 * t := fun t => by
      have hd_sub : ∀ s, HasDerivAt (fun r => gy r - (x 1 + ξ 1 * r)) 0 s := fun s =>
        ((hgy_d s).hasDerivAt.sub (hasDerivAt_const_add_mul (x 1) (ξ 1) s)).congr_deriv
          (by rw [hgy'_const s, sub_self])
      have heq := is_const_of_deriv_eq_zero
        (fun s => (hd_sub s).differentiableAt) (fun s => (hd_sub s).deriv) t 0
      simp only [mul_zero, add_zero] at heq
      linarith
    have hgx_const : ∀ t, gx t = x 0 := fun t => by
      have heq := is_const_of_deriv_eq_zero hgx_d (fun s => by rw [hgx_eq s, hl0]; ring) t 0
      rw [heq, hgx0_val]
    intro t; ext i; fin_cases i
    · simp [myExp, hv, hgx_const t, gx]
    · simp [myExp, hv, hgy_lin t, gy]
  · have hl : l ≠ 0 := div_ne_zero hv (one_add_sq_ne (x 1))
    set w : ℝ := ξ 1 / l
    let h : ℝ → ℝ := fun t => gy t - expY (x 1) l w t
    let h' : ℝ → ℝ := fun t => deriv gy t - l * (-x 1 * Real.sin (l * t) + w * Real.cos (l * t))
    have hh_d : ∀ t, HasDerivAt h (h' t) t := fun t =>
      (hgy_d t).hasDerivAt.sub (hasDerivAt_expY _ _ _ t)
    have hh'_d : ∀ t, HasDerivAt h' (-(l ^ 2) * h t) t := fun t => by
      have h1 : HasDerivAt h' (deriv (deriv gy) t - -(l ^ 2) * expY (x 1) l w t) t :=
        (hgy'_d t).hasDerivAt.sub (hasDerivAt_expY' (x 1) l w t)
      refine h1.congr_deriv ?_
      rw [hgy_eq t]; dsimp only [h]; ring
    have hE_const : ∀ t, l ^ 2 * (h t) ^ 2 + (h' t) ^ 2 = 0 := by
      have hEd : ∀ t, HasDerivAt (fun s => l ^ 2 * (h s) ^ 2 + (h' s) ^ 2) 0 t := fun t => by
        have ha := ((hh_d t).pow 2).const_mul (l ^ 2)
        have hb := (hh'_d t).pow 2
        exact (ha.add hb).congr_deriv (by ring)
      intro t
      have heq := is_const_of_deriv_eq_zero
        (fun s => (hEd s).differentiableAt) (fun s => (hEd s).deriv) t 0
      rw [heq]
      have h0h : h 0 = 0 := by simp [h, hgy0_val, expY]
      have h0h' : h' 0 = 0 := by simp [h', hgy'0_val, w, mul_div_cancel₀ _ hl]
      rw [h0h, h0h']; ring
    have hgy_sol : ∀ t, gy t = expY (x 1) l w t := fun t => by
      have hE := hE_const t
      have hl2 : 0 < l ^ 2 := sq_pos_of_ne_zero hl
      have hhsq : (h t) ^ 2 = 0 := by nlinarith [sq_nonneg (h t), sq_nonneg (h' t)]
      have hh0 : h t = 0 := sq_eq_zero_iff.mp hhsq
      dsimp [h] at hh0; linarith
    have hgx_sol : ∀ t, gx t = expX (x 0) (x 1) l w t := fun t => by
      have hdiff : ∀ s, HasDerivAt (fun r => gx r - expX (x 0) (x 1) l w r) 0 s := fun s => by
        have h1 := (hgx_d s).hasDerivAt.sub (hasDerivAt_expX (x 0) (x 1) l w s)
        refine h1.congr_deriv ?_
        rw [hgx_eq s, hgy_sol s, sub_self]
      have heq := is_const_of_deriv_eq_zero
        (fun s => (hdiff s).differentiableAt) (fun s => (hdiff s).deriv) t 0
      have h0e : expX (x 0) (x 1) l w 0 = x 0 := by simp [expX]
      rw [hgx0_val, h0e, sub_self] at heq; linarith
    intro t; ext i; fin_cases i
    · simp [myExp, hv, l, w, hgx_sol t, gx]
    · simp [myExp, hv, l, w, hgy_sol t, gy]

private lemma myExp_isExpMap : OMA.S_mo_343292.IsExpMap gMat fZero myExp :=
  fun x ξ => ⟨myExp_ode x ξ, myExp_zero x ξ, myExp_deriv_zero x ξ,
    fun _ hγ h0 hd0 => myExp_unique hγ h0 hd0⟩

private lemma second_deriv_nonpos_of_max {h h' h'' : ℝ → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo a b)
    (hh : ∀ t, HasDerivAt h (h' t) t) (hh' : ∀ t, HasDerivAt h' (h'' t) t)
    (hmax : ∀ t ∈ Set.Icc a b, h t ≤ h t₀) : h'' t₀ ≤ 0 := by
  have hloc : IsLocalMax h t₀ := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [Icc_mem_nhds ht₀.1 ht₀.2] with t ht using hmax t ht
  have h'0 : h' t₀ = 0 := hloc.hasDerivAt_eq_zero (hh t₀)
  by_contra hpos
  have hgt : 0 < h'' t₀ := lt_of_not_ge hpos
  have htend := hasDerivAt_iff_tendsto_slope.mp (hh' t₀)
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  rcases htend (h'' t₀ / 2) (by linarith) with ⟨δ, hδ, hball⟩
  set δ' : ℝ := min (δ / 2) ((b - t₀) / 2)
  have hδ' : 0 < δ' := lt_min (by linarith) (by linarith [ht₀.2])
  have hltb : t₀ + δ' < b := by
    have : δ' ≤ (b - t₀) / 2 := min_le_right _ _
    linarith [ht₀.2]
  have hmvt : ∃ c ∈ Set.Ioo t₀ (t₀ + δ'), h' c = (h (t₀ + δ') - h t₀) / (t₀ + δ' - t₀) :=
    exists_hasDerivAt_eq_slope h h' (by linarith)
      (fun t _ => (hh t).continuousAt.continuousWithinAt)
      (fun t _ => hh t)
  rcases hmvt with ⟨c, hc, hce⟩
  have hcmem : c ∈ ({t₀}ᶜ : Set ℝ) := ne_of_gt hc.1
  have hcdist : dist c t₀ < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hc.1])]
    have : δ' ≤ δ / 2 := min_le_left _ _
    linarith [hc.2]
  have hsb := hball hcmem hcdist
  rw [Real.dist_eq, slope_def_field, h'0, sub_zero] at hsb
  have hslope_pos : 0 < h' c / (c - t₀) := by
    have := (abs_lt.mp hsb).1; linarith
  have h'c_pos : 0 < h' c := (div_pos_iff_of_pos_right (by linarith [hc.1])).mp hslope_pos
  have hle : h (t₀ + δ') ≤ h t₀ := hmax (t₀ + δ') ⟨by linarith [ht₀.1], le_of_lt hltb⟩
  have hfrac_le : (h (t₀ + δ') - h t₀) / (t₀ + δ' - t₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

private lemma myExp_stays_in_M {x ξ : R2} {T : ℝ} (hT : 0 < T)
    (hx : rho x ≤ 0) (hy : rho (myExp x T ξ) ≤ 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, rho (myExp x t ξ) ≤ 0 := by
  by_cases hv : ξ 0 = 0
  · intro t ht
    have hfn : ∀ s, myExp x s ξ = ![x 0, x 1 + ξ 1 * s] := fun s => by
      ext i; simp [myExp, hv]
    rw [hfn t]
    rw [hfn T] at hy
    unfold rho at hx hy ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy ⊢
    have hu : 0 ≤ t / T ∧ t / T ≤ 1 := ⟨div_nonneg ht.1 (le_of_lt hT),
      (div_le_one hT).mpr ht.2⟩
    have hconv : x 1 + ξ 1 * t = (1 - t / T) * x 1 + (t / T) * (x 1 + ξ 1 * T) := by
      field_simp [ne_of_gt hT]; ring
    have hsq : (x 1 + ξ 1 * t) ^ 2 ≤ max ((x 1) ^ 2) ((x 1 + ξ 1 * T) ^ 2) := by
      rw [hconv]
      have h0 : 0 ≤ 1 - t / T := by linarith
      have h1 : 0 ≤ t / T := hu.1
      have hcomb : ((1 - t / T) * x 1 + (t / T) * (x 1 + ξ 1 * T)) ^ 2 ≤
          (1 - t / T) * (x 1) ^ 2 + (t / T) * (x 1 + ξ 1 * T) ^ 2 := by
        nlinarith [sq_nonneg (x 1 - (x 1 + ξ 1 * T)), mul_nonneg h0 h1]
      have ha : (x 1) ^ 2 ≤ max ((x 1) ^ 2) ((x 1 + ξ 1 * T) ^ 2) := le_max_left _ _
      have hb : (x 1 + ξ 1 * T) ^ 2 ≤ max ((x 1) ^ 2) ((x 1 + ξ 1 * T) ^ 2) := le_max_right _ _
      nlinarith
    rcases le_max_iff.mp hsq with h | h <;> linarith
  · set l : ℝ := ξ 0 / (1 + (x 1) ^ 2)
    have hl : l ≠ 0 := div_ne_zero hv (one_add_sq_ne (x 1))
    set w : ℝ := ξ 1 / l
    let gx : ℝ → ℝ := expX (x 0) (x 1) l w
    let gy : ℝ → ℝ := expY (x 1) l w
    let gy' : ℝ → ℝ := fun s => l * (-x 1 * Real.sin (l * s) + w * Real.cos (l * s))
    let h : ℝ → ℝ := fun s => cEll * (gx s - Real.pi / 2) ^ 2 + (gy s) ^ 2 - 1
    let h' : ℝ → ℝ := fun s =>
      2 * cEll * (gx s - Real.pi / 2) * (l * (1 + (gy s) ^ 2)) + 2 * gy s * gy' s
    let h'' : ℝ → ℝ := fun s =>
      2 * cEll * (l * (1 + (gy s) ^ 2)) ^ 2 +
        4 * cEll * l * (gx s - Real.pi / 2) * gy s * gy' s +
        2 * (gy' s) ^ 2 - 2 * l ^ 2 * (gy s) ^ 2
    have hh : ∀ s, HasDerivAt h (h' s) s := fun s => by
      have ha := ((hasDerivAt_expX (x 0) (x 1) l w s).sub
        (hasDerivAt_const s (Real.pi / 2))).pow 2 |>.const_mul cEll
      have hb := (hasDerivAt_expY (x 1) l w s).pow 2
      exact ((ha.add hb).sub (hasDerivAt_const s (1 : ℝ))).congr_deriv (by
        dsimp [h', gx, gy, gy']; ring)
    have hh' : ∀ s, HasDerivAt h' (h'' s) s := fun s => by
      have hX := (hasDerivAt_expX (x 0) (x 1) l w s).sub (hasDerivAt_const s (Real.pi / 2))
      have hXp := hasDerivAt_expX' (x 0) (x 1) l w s
      have ha := ((hX.const_mul (2 * cEll)).mul hXp)
      have hb := ((hasDerivAt_expY (x 1) l w s).const_mul 2).mul (hasDerivAt_expY' (x 1) l w s)
      exact (ha.add hb).congr_deriv (by dsimp [h'', gx, gy, gy']; ring)
    have hcont : Continuous h := continuous_iff_continuousAt.mpr fun s => (hh s).continuousAt
    -- On [0, T], h attains a maximum at some t₀
    have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, le_of_lt hT⟩
    rcases isCompact_Icc.exists_isMaxOn hne hcont.continuousOn with ⟨t₀, ht₀_mem, ht₀_max⟩
    have hh0 : h 0 ≤ 0 := by
      have := hx; unfold rho at this; simpa [h, gx, gy, expX, expY] using this
    have hhT : h T ≤ 0 := by
      have := hy; unfold rho at this; simpa [myExp, hv, l, w, h, gx, gy] using this
    have hmax_le : h t₀ ≤ 0 := by
      by_contra hpos
      have hgt : 0 < h t₀ := lt_of_not_ge hpos
      have ht0_ne0 : t₀ ≠ 0 := fun he => by rw [he] at hgt; linarith
      have ht0_neT : t₀ ≠ T := fun he => by rw [he] at hgt; linarith
      have ht0_ioo : t₀ ∈ Set.Ioo 0 T :=
        ⟨lt_of_le_of_ne ht₀_mem.1 ht0_ne0.symm, lt_of_le_of_ne ht₀_mem.2 ht0_neT⟩
      have hloc : IsLocalMax h t₀ := by
        rw [IsLocalMax, IsMaxFilter]
        filter_upwards [Icc_mem_nhds ht0_ioo.1 ht0_ioo.2] with s hs using ht₀_max hs
      have hstat : h' t₀ = 0 := hloc.hasDerivAt_eq_zero (hh t₀)
      have h2le : h'' t₀ ≤ 0 := second_deriv_nonpos_of_max ht0_ioo hh hh' (fun s hs => ht₀_max hs)
      -- Bounds on gx t₀: gx is monotone so gx t₀ ∈ [0, π]
      have hxb0 := rho_mem_x_bounds hx
      have hxbT : 0 ≤ gx T ∧ gx T ≤ Real.pi := by
        have := rho_mem_x_bounds hy; simpa [myExp, hv, l, w, gx] using this
      have hgx0 : gx 0 = x 0 := by simp [gx, expX]
      have hgx_t0 : 0 ≤ gx t₀ ∧ gx t₀ ≤ Real.pi := by
        rcases lt_or_gt_of_ne hl with hlneg | hlpos
        · have hanti : Antitone gx := antitone_of_deriv_nonpos
            (fun s => (hasDerivAt_expX _ _ _ _ s).differentiableAt)
            (fun s => by
              rw [(hasDerivAt_expX _ _ _ _ s).deriv]
              exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hlneg) (by positivity))
          exact ⟨le_trans hxbT.1 (hanti ht₀_mem.2), le_trans (hanti ht₀_mem.1) (by linarith)⟩
        · have hmono : Monotone gx := monotone_of_deriv_nonneg
            (fun s => (hasDerivAt_expX _ _ _ _ s).differentiableAt)
            (fun s => by
              rw [(hasDerivAt_expX _ _ _ _ s).deriv]
              exact mul_nonneg (le_of_lt hlpos) (by positivity))
          exact ⟨le_trans hxb0.1 (by linarith [hmono ht₀_mem.1]), le_trans (hmono ht₀_mem.2) hxbT.2⟩
      have hcX2 : cEll * (gx t₀ - Real.pi / 2) ^ 2 ≤ 1 := rho_mem_cEll_sq_le_one hgx_t0
      have hrel : cEll * l * (gx t₀ - Real.pi / 2) * (1 + (gy t₀) ^ 2) =
          -(gy t₀) * gy' t₀ := by
        dsimp only [h'] at hstat; linarith
      have h2pos : 0 < h'' t₀ :=
        ellipse_dd_pos cEll_gt_two_fifths hl hcX2 hrel
      linarith
    intro t ht
    have : h t ≤ h t₀ := ht₀_max ht
    have hval : rho (myExp x t ξ) = h t := by
      unfold rho; simp [myExp, hv, l, w, h, gx, gy]
    linarith

private noncomputable def Fp (v : ℝ) : ℝ :=
  (v + Real.sin v * Real.cos v) / (Real.cos v) ^ 2

private noncomputable def Fm (v : ℝ) : ℝ :=
  (v - Real.sin v * Real.cos v) / (Real.sin v) ^ 2

private noncomputable def Phi (y₀ y₁ u : ℝ) : ℝ :=
  u + ((y₀ + y₁) ^ 2 / 4) * Fp (u / 2) + ((y₀ - y₁) ^ 2 / 4) * Fm (u / 2)

private lemma sin_sub_mul_cos_pos {v : ℝ} (hv0 : 0 < v) (hv1 : v < Real.pi / 2) :
    0 < Real.sin v - v * Real.cos v := by
  let g : ℝ → ℝ := fun s => Real.sin s - s * Real.cos s
  have hg : ∀ s, HasDerivAt g (s * Real.sin s) s := fun s => by
    have h1 := Real.hasDerivAt_sin s
    have h2 := (hasDerivAt_id s).mul (Real.hasDerivAt_cos s)
    exact (h1.sub h2).congr_deriv (by dsimp only [id]; ring)
  rcases exists_hasDerivAt_eq_slope g (fun s => s * Real.sin s) hv0
      (fun s _ => (hg s).continuousAt.continuousWithinAt)
      (fun s _ => hg s) with ⟨c, hc, hce⟩
  have hcs : 0 < Real.sin c :=
    Real.sin_pos_of_pos_of_lt_pi hc.1 (by linarith [hc.2, hv1, Real.pi_pos])
  have hcp : 0 < c * Real.sin c := mul_pos hc.1 hcs
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero] at hce
  have := (div_pos_iff_of_pos_right hv0).mp (hce ▸ hcp)
  exact this

private lemma v_sub_sin_cos_nonneg {v : ℝ} (hv0 : 0 ≤ v) :
    0 ≤ v - Real.sin v * Real.cos v := by
  have h2 : Real.sin (2 * v) ≤ 2 * v := Real.sin_le (by linarith)
  rw [Real.sin_two_mul] at h2
  linarith

private lemma v_sub_sin_cos_le_cube {v : ℝ} (hv0 : 0 ≤ v) :
    v - Real.sin v * Real.cos v ≤ v ^ 3 := by
  let g : ℝ → ℝ := fun s => s ^ 3 - (s - Real.sin s * Real.cos s)
  have hg : ∀ s, HasDerivAt g (3 * s ^ 2 - 2 * Real.sin s ^ 2) s := fun s => by
    have h1 : HasDerivAt (fun r : ℝ => r ^ 3) (3 * s ^ 2) s :=
      ((hasDerivAt_id s).pow 3).congr_deriv (by dsimp only [id]; ring)
    have h2 : HasDerivAt (fun r : ℝ => r - Real.sin r * Real.cos r)
        (2 * Real.sin s ^ 2) s := by
      have ha := hasDerivAt_id s
      have hb := (Real.hasDerivAt_sin s).mul (Real.hasDerivAt_cos s)
      exact (ha.sub hb).congr_deriv (by
        linear_combination -(Real.sin_sq_add_cos_sq s))
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hg s).continuousAt.continuousWithinAt)
      (fun s _ => (hg s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hg s).deriv]
        have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
        have hsin : |Real.sin s| ≤ s := by
          calc |Real.sin s| ≤ |s| := Real.abs_sin_le_abs
            _ = s := abs_of_nonneg hs0
        have hsq : Real.sin s ^ 2 ≤ s ^ 2 := by
          rw [← sq_abs (Real.sin s)]
          exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
        nlinarith)
  have hge := hmono (Set.mem_Ici.mpr le_rfl) hv0 hv0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hge
  dsimp only [g] at hge
  linarith

private lemma Fp_nonneg {v : ℝ} (hv0 : 0 < v) (hv1 : v < Real.pi / 2) : 0 ≤ Fp v := by
  unfold Fp
  have hs : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hv1⟩
  positivity

private lemma Fm_nonneg {v : ℝ} (hv0 : 0 < v) : 0 ≤ Fm v := by
  unfold Fm
  exact div_nonneg (v_sub_sin_cos_nonneg (le_of_lt hv0)) (sq_nonneg _)

private lemma Fp_strictMonoOn : StrictMonoOn Fp (Set.Ioo 0 (Real.pi / 2)) := by
  have hnum : ∀ v ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Fp (2 * (Real.cos v + v * Real.sin v) / (Real.cos v) ^ 3) v := by
    intro v hv
    have hc : Real.cos v ≠ 0 :=
      ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩)
    have ha : HasDerivAt (fun s => s + Real.sin s * Real.cos s) (2 * Real.cos v ^ 2) v := by
      have h1 := hasDerivAt_id v
      have h2 := (Real.hasDerivAt_sin v).mul (Real.hasDerivAt_cos v)
      exact (h1.add h2).congr_deriv (by
        linear_combination -(Real.sin_sq_add_cos_sq v))
    have hb : HasDerivAt (fun s => Real.cos s ^ 2) (-2 * Real.cos v * Real.sin v) v :=
      ((Real.hasDerivAt_cos v).pow 2).congr_deriv (by ring)
    refine (ha.div hb (pow_ne_zero 2 hc)).congr_deriv ?_
    field_simp [hc]
    linear_combination Real.cos v * Real.sin_sq_add_cos_sq v
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / 2)) ?_ ?_
  · intro v hv; exact (hnum v hv).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ioo] at hv
    rw [(hnum v hv).deriv]
    have hs : 0 < Real.sin v :=
      Real.sin_pos_of_pos_of_lt_pi hv.1 (by linarith [hv.2, Real.pi_pos])
    have hc : 0 < Real.cos v :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩
    exact div_pos (by nlinarith [hv.1]) (pow_pos hc 3)

private lemma Fm_strictMonoOn : StrictMonoOn Fm (Set.Ioo 0 (Real.pi / 2)) := by
  have hnum : ∀ v ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt Fm (2 * (Real.sin v - v * Real.cos v) / (Real.sin v) ^ 3) v := by
    intro v hv
    have hs : Real.sin v ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hv.1 (by linarith [hv.2, Real.pi_pos]))
    have ha : HasDerivAt (fun s => s - Real.sin s * Real.cos s) (2 * Real.sin v ^ 2) v := by
      have h1 := hasDerivAt_id v
      have h2 := (Real.hasDerivAt_sin v).mul (Real.hasDerivAt_cos v)
      exact (h1.sub h2).congr_deriv (by
        linear_combination -(Real.sin_sq_add_cos_sq v))
    have hb : HasDerivAt (fun s => Real.sin s ^ 2) (2 * Real.sin v * Real.cos v) v :=
      ((Real.hasDerivAt_sin v).pow 2).congr_deriv (by ring)
    refine (ha.div hb (pow_ne_zero 2 hs)).congr_deriv ?_
    field_simp [hs]
    linear_combination Real.sin v * Real.sin_sq_add_cos_sq v
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / 2)) ?_ ?_
  · intro v hv; exact (hnum v hv).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ioo] at hv
    rw [(hnum v hv).deriv]
    have hs : 0 < Real.sin v :=
      Real.sin_pos_of_pos_of_lt_pi hv.1 (by linarith [hv.2, Real.pi_pos])
    exact div_pos (by linarith [sin_sub_mul_cos_pos hv.1 hv.2]) (pow_pos hs 3)

private lemma Phi_strictMonoOn (y₀ y₁ : ℝ) : StrictMonoOn (Phi y₀ y₁) (Set.Ioo 0 Real.pi) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  unfold Phi
  have hv₁ : u₁ / 2 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
  have hv₂ : u₂ / 2 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
  have hvlt : u₁ / 2 < u₂ / 2 := by linarith
  have h1 : Fp (u₁ / 2) ≤ Fp (u₂ / 2) := le_of_lt (Fp_strictMonoOn hv₁ hv₂ hvlt)
  have h2 : Fm (u₁ / 2) ≤ Fm (u₂ / 2) := le_of_lt (Fm_strictMonoOn hv₁ hv₂ hvlt)
  nlinarith [sq_nonneg (y₀ + y₁), sq_nonneg (y₀ - y₁)]

private lemma Phi_continuousOn (y₀ y₁ : ℝ) : ContinuousOn (Phi y₀ y₁) (Set.Ioo 0 Real.pi) := by
  unfold Phi Fp Fm
  refine continuousOn_id.add ?_ |>.add ?_
  · refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)
    · exact (continuous_id.div_const 2).continuousOn.add
        ((Real.continuous_sin.comp (continuous_id.div_const 2)).mul
          (Real.continuous_cos.comp (continuous_id.div_const 2))).continuousOn
    · exact ((Real.continuous_cos.comp (continuous_id.div_const 2)).pow 2).continuousOn
    · intro u hu
      exact pow_ne_zero 2 (ne_of_gt (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2]⟩))
  · refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)
    · exact (continuous_id.div_const 2).continuousOn.sub
        ((Real.continuous_sin.comp (continuous_id.div_const 2)).mul
          (Real.continuous_cos.comp (continuous_id.div_const 2))).continuousOn
    · exact ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2).continuousOn
    · intro u hu
      exact pow_ne_zero 2 (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1])
        (by linarith [hu.2, Real.pi_pos])))

private lemma Phi_ge_id {y₀ y₁ u : ℝ} (hu : u ∈ Set.Ioo 0 Real.pi) : u ≤ Phi y₀ y₁ u := by
  unfold Phi
  have h1 := Fp_nonneg (show 0 < u / 2 by linarith [hu.1])
    (show u / 2 < Real.pi / 2 by linarith [hu.2])
  have h2 := Fm_nonneg (show 0 < u / 2 by linarith [hu.1])
  nlinarith [sq_nonneg (y₀ + y₁), sq_nonneg (y₀ - y₁)]

private lemma Phi_linear_bound {y₀ y₁ u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ Real.pi / 2) :
    Phi y₀ y₁ u ≤ (1 + (y₀ + y₁) ^ 2 / 2 + (y₀ - y₁) ^ 2 * Real.pi ^ 2 / 32) * u := by
  set v : ℝ := u / 2
  have hv0 : 0 < v := by dsimp [v]; linarith
  have hv1 : v ≤ Real.pi / 4 := by dsimp [v]; linarith
  have hFp : Fp v ≤ 4 * v := by
    unfold Fp
    have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos v :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hv1
    have hcos_sq : (1 / 2 : ℝ) ≤ Real.cos v ^ 2 := by
      rw [Real.cos_pi_div_four] at hcos_ge
      have hpos : 0 ≤ Real.sqrt 2 / 2 := by positivity
      have hsq := pow_le_pow_left₀ hpos hcos_ge 2
      have : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hnum : v + Real.sin v * Real.cos v ≤ 2 * v := by
      have hsin : Real.sin v ≤ v := Real.sin_le (le_of_lt hv0)
      have hcos : Real.cos v ≤ 1 := Real.cos_le_one v
      have hsp : 0 ≤ Real.sin v :=
        le_of_lt (Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos]))
      nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hFm : Fm v ≤ Real.pi ^ 2 / 4 * v := by
    unfold Fm
    have hsin_ge : 2 / Real.pi * v ≤ Real.sin v :=
      Real.mul_le_sin (le_of_lt hv0) (by linarith [Real.pi_pos])
    have hsin_sq : (2 / Real.pi * v) ^ 2 ≤ Real.sin v ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_ge 2
    have hnum : v - Real.sin v * Real.cos v ≤ v ^ 3 := v_sub_sin_cos_le_cube (le_of_lt hv0)
    have hsp : 0 < Real.sin v ^ 2 :=
      sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos]))
    rw [div_le_iff₀ hsp]
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hid : Real.pi ^ 2 / 4 * v * (2 / Real.pi * v) ^ 2 = v ^ 3 := by
      field_simp [hpi_ne]; ring
    have hmul : Real.pi ^ 2 / 4 * v * (2 / Real.pi * v) ^ 2 ≤
        Real.pi ^ 2 / 4 * v * Real.sin v ^ 2 :=
      mul_le_mul_of_nonneg_left hsin_sq (by positivity)
    linarith
  unfold Phi
  change u + ((y₀ + y₁) ^ 2 / 4) * Fp v + ((y₀ - y₁) ^ 2 / 4) * Fm v ≤ _
  have hu_eq : u = 2 * v := by dsimp [v]; ring
  rw [hu_eq]
  nlinarith [sq_nonneg (y₀ + y₁), sq_nonneg (y₀ - y₁)]

private lemma expX_eq_Phi {x₀ y₀ y₁ u : ℝ} (hu : u ∈ Set.Ioo 0 Real.pi) :
    expX x₀ y₀ u ((y₁ - y₀ * Real.cos u) / Real.sin u) 1 = x₀ + Phi y₀ y₁ u := by
  set v : ℝ := u / 2
  set s : ℝ := Real.sin v
  set c : ℝ := Real.cos v
  have hu_eq : u = 2 * v := by dsimp [v]; ring
  have hsv : s ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2, Real.pi_pos]))
  have hcv : c ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2]⟩)
  have hpy : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  have hs2 : Real.sin u = 2 * s * c := by rw [hu_eq]; exact Real.sin_two_mul v
  have hc2 : Real.cos u = c ^ 2 - s ^ 2 := by rw [hu_eq]; exact Real.cos_two_mul' v
  have hs4 : Real.sin (2 * u) = 4 * s * c * (c ^ 2 - s ^ 2) := by
    rw [Real.sin_two_mul u, hs2, hc2]; ring
  have hc4 : 1 - Real.cos (2 * u) = 8 * s ^ 2 * c ^ 2 := by
    rw [Real.cos_two_mul' u, hs2, hc2]
    linear_combination -(c ^ 2 + s ^ 2 + 1) * hpy
  set a : ℝ := (y₀ + y₁) / 2
  set b : ℝ := (y₀ - y₁) / 2
  have hy0 : y₀ = a + b := by dsimp [a, b]; ring
  have hy1 : y₁ = a - b := by dsimp [a, b]; ring
  have hw : (y₁ - y₀ * Real.cos u) / Real.sin u = a * s / c - b * c / s := by
    have hnum : y₁ - y₀ * (c ^ 2 - s ^ 2) = 2 * (a * s ^ 2 - b * c ^ 2) := by
      rw [hy0, hy1, ← mul_one (a - b), ← hpy]; ring
    rw [hs2, hc2, hnum]; field_simp [hsv, hcv]
  have hsum : y₀ ^ 2 + (a * s / c - b * c / s) ^ 2 = a ^ 2 / c ^ 2 + b ^ 2 / s ^ 2 := by
    rw [hy0]; field_simp [hsv, hcv]
    linear_combination (a ^ 2 * s ^ 2 + b ^ 2 * c ^ 2) * hpy
  have hosc : (y₀ ^ 2 - (a * s / c - b * c / s) ^ 2) / 4 * (4 * s * c * (c ^ 2 - s ^ 2)) +
      (y₀ * (a * s / c - b * c / s) / 2) * (8 * s ^ 2 * c ^ 2) =
      a ^ 2 * s / c - b ^ 2 * c / s := by
    have hpy2 : (c ^ 2 - s ^ 2) ^ 2 + 4 * s ^ 2 * c ^ 2 = 1 := by
      linear_combination (c ^ 2 + s ^ 2 + 1) * hpy
    have hfact : (y₀ ^ 2 - (a * s / c - b * c / s) ^ 2) / 4 * (4 * s * c * (c ^ 2 - s ^ 2)) +
        (y₀ * (a * s / c - b * c / s) / 2) * (8 * s ^ 2 * c ^ 2) =
        (a ^ 2 * s / c - b ^ 2 * c / s) * ((c ^ 2 - s ^ 2) ^ 2 + 4 * s ^ 2 * c ^ 2) := by
      rw [hy0]; field_simp [hsv, hcv]; ring
    rw [hfact, hpy2, mul_one]
  unfold expX Phi Fp Fm
  simp only [mul_one]
  rw [hw, hs4, hc4, hsum, add_assoc _ _ ((y₀ * _ / 2) * _), hosc]
  change x₀ + u + (a ^ 2 / c ^ 2 + b ^ 2 / s ^ 2) / 2 * u + (a ^ 2 * s / c - b ^ 2 * c / s) =
    x₀ + (u + ((y₀ + y₁) ^ 2 / 4) * ((v + s * c) / c ^ 2) +
      ((y₀ - y₁) ^ 2 / 4) * ((v - s * c) / s ^ 2))
  rw [hu_eq, hy0, hy1]
  field_simp [hsv, hcv]
  ring

private lemma expX_ge_add_u {x₀ y₀ l w : ℝ} (hl : 0 < l) :
    x₀ + l ≤ expX x₀ y₀ l w 1 := by
  have hmono : Monotone (fun t => expX x₀ y₀ l w t - (x₀ + l * t)) :=
    monotone_of_deriv_nonneg
      (fun t => (hasDerivAt_expX _ _ _ _ t).differentiableAt.sub
        ((differentiable_const x₀).add (differentiable_id.const_mul l) t))
      (fun t => by
        have h1 := hasDerivAt_expX x₀ y₀ l w t
        have h2 := hasDerivAt_const_add_mul x₀ l t
        have h12 : HasDerivAt (fun r => expX x₀ y₀ l w r - (x₀ + l * r))
            (l * (1 + (expY y₀ l w t) ^ 2) - l) t := h1.sub h2
        rw [h12.deriv]
        nlinarith [sq_nonneg (expY y₀ l w t)])
  have hge := hmono (show (0 : ℝ) ≤ 1 by norm_num)
  have h0 : expX x₀ y₀ l w 0 = x₀ := by simp [expX]
  change expX x₀ y₀ l w 0 - (x₀ + l * 0) ≤ expX x₀ y₀ l w 1 - (x₀ + l * 1) at hge
  rw [h0] at hge
  linarith

private lemma unique_affine_pos_dx {x y : R2} (hx : rho x ≤ 0) (hy : rho y ≤ 0)
    (hlt : x 0 < y 0) :
    ∃! ξ : R2, myExp x 1 ξ = y ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, rho (myExp x t ξ) ≤ 0 := by
  have hxb := rho_mem_x_bounds hx
  have hyb := rho_mem_x_bounds hy
  set dx : ℝ := y 0 - x 0
  have hdx0 : 0 < dx := by dsimp [dx]; linarith
  have hdx_le : dx ≤ Real.pi := by dsimp [dx]; linarith
  by_cases hdx_pi : dx = Real.pi
  · have hx0 : x 0 = 0 := by dsimp [dx] at hdx_pi; linarith
    have hy0 : y 0 = Real.pi := by dsimp [dx] at hdx_pi; linarith
    have hx1 : x 1 = 0 := by
      unfold rho cEll at hx; rw [hx0] at hx
      have hne : Real.pi ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos Real.pi_pos)
      have : (4 / Real.pi ^ 2) * (0 - Real.pi / 2) ^ 2 = 1 := by field_simp [hne]; ring
      nlinarith
    have hy1 : y 1 = 0 := by
      unfold rho cEll at hy; rw [hy0] at hy
      have hne : Real.pi ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos Real.pi_pos)
      have : (4 / Real.pi ^ 2) * (Real.pi - Real.pi / 2) ^ 2 = 1 := by field_simp [hne]; ring
      nlinarith
    refine ⟨![Real.pi, 0], ⟨?_, ?_⟩, ?_⟩
    · ext i; fin_cases i
      · simp [myExp, ne_of_gt Real.pi_pos, hx0, hx1, hy0, expX]
      · simp [myExp, ne_of_gt Real.pi_pos, hx1, hy1, expY]
    · intro t ht
      have hval : myExp x t ![Real.pi, 0] = ![Real.pi * t, 0] := by
        ext i; fin_cases i
        · simp [myExp, ne_of_gt Real.pi_pos, hx0, hx1, expX]
        · simp [myExp, ne_of_gt Real.pi_pos, hx1, expY]
      rw [hval]; unfold rho cEll
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_pow two_ne_zero, add_zero, sub_nonpos]
      have hps : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      rw [div_mul_eq_mul_div, div_le_one hps]
      have hfac : 4 * (Real.pi * t - Real.pi / 2) ^ 2 = Real.pi ^ 2 * (2 * t - 1) ^ 2 := by ring
      have hle1 : (2 * t - 1) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      nlinarith
    · rintro ξ ⟨h1, _⟩
      by_cases hv : ξ 0 = 0
      · have := congrFun h1 0; simp [myExp, hv] at this; linarith
      · have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hpos_l : 0 < ξ 0 := by
          by_contra hle
          have hlneg : ξ 0 < 0 := lt_of_le_of_ne (le_of_not_gt hle) hv
          have hanti : Antitone (expX (x 0) (x 1) (ξ 0 / (1 + (x 1) ^ 2))
              (ξ 1 / (ξ 0 / (1 + (x 1) ^ 2)))) :=
            antitone_of_deriv_nonpos
              (fun s => (hasDerivAt_expX _ _ _ _ s).differentiableAt)
              (fun s => by
                rw [(hasDerivAt_expX _ _ _ _ s).deriv]
                exact mul_nonpos_of_nonpos_of_nonneg
                  (div_nonpos_of_nonpos_of_nonneg (le_of_lt hlneg) (by positivity))
                  (by positivity))
          have hle0 := hanti (show (0 : ℝ) ≤ 1 by norm_num)
          have h0x : expX (x 0) (x 1) (ξ 0 / (1 + (x 1) ^ 2))
              (ξ 1 / (ξ 0 / (1 + (x 1) ^ 2))) 0 = x 0 := by simp [expX]
          have heq := congrFun h1 0
          simp [myExp, hv] at heq
          linarith
        have hge := expX_ge_add_u (x₀ := 0) (y₀ := 0) (l := ξ 0) (w := ξ 1 / ξ 0) hpos_l
        have heq0 : expX 0 0 (ξ 0) (ξ 1 / ξ 0) 1 = Real.pi := by
          have h := congrFun h1 0
          simpa [myExp, hv, hx0, hx1, hy0] using h
        have heq1 : expY 0 (ξ 0) (ξ 1 / ξ 0) 1 = 0 := by
          have h := congrFun h1 1
          simpa [myExp, hv, hx1, hy1] using h
        have hle_pi : ξ 0 ≤ Real.pi := by linarith
        by_cases hlt_pi : ξ 0 < Real.pi
        · have hsin : Real.sin (ξ 0) ≠ 0 :=
            ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos_l hlt_pi)
          simp only [expY, zero_mul, zero_add, mul_one] at heq1
          have hw0 : ξ 1 / ξ 0 = 0 := (mul_eq_zero.mp heq1).resolve_right hsin
          rw [hw0] at heq0
          simp [expX] at heq0
          linarith
        · have hxi0 : ξ 0 = Real.pi := le_antisymm hle_pi (le_of_not_gt hlt_pi)
          rw [hxi0] at heq0
          simp only [expX, zero_add, mul_one, zero_pow two_ne_zero, zero_sub, zero_mul,
            zero_div, add_zero, Real.sin_two_mul, Real.sin_pi, mul_zero] at heq0
          have hw_sq : (ξ 1 / Real.pi) ^ 2 = 0 := by nlinarith [Real.pi_pos]
          have hxi1 : ξ 1 = 0 := by
            have := sq_eq_zero_iff.mp hw_sq
            exact (div_eq_zero_iff.mp this).resolve_right hpi_ne
          ext i; fin_cases i <;> simp [hxi0, hxi1]
  · have hdx_lt : dx < Real.pi := lt_of_le_of_ne hdx_le hdx_pi
    let K : ℝ := 1 + (x 1 + y 1) ^ 2 / 2 + (x 1 - y 1) ^ 2 * Real.pi ^ 2 / 32
    have hK_ge : 1 ≤ K := by
      dsimp [K]
      linarith [show (0 : ℝ) ≤ (x 1 + y 1) ^ 2 / 2 + (x 1 - y 1) ^ 2 * Real.pi ^ 2 / 32 by
        positivity]
    let u₀ : ℝ := min (dx / (2 * K)) (Real.pi / 2)
    have hu₀_pos : 0 < u₀ := lt_min (by positivity) (by linarith [Real.pi_pos])
    have hu₀_le_dx : u₀ ≤ dx := by
      calc u₀ ≤ dx / (2 * K) := min_le_left _ _
        _ ≤ dx := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hu₀_val : Phi (x 1) (y 1) u₀ < dx := by
      have hb := Phi_linear_bound (y₀ := x 1) (y₁ := y 1) hu₀_pos (min_le_right _ _)
      have hKu : K * u₀ ≤ dx / 2 := by
        have h1 : u₀ ≤ dx / (2 * K) := min_le_left _ _
        calc K * u₀ ≤ K * (dx / (2 * K)) := mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = dx / 2 := by field_simp [show K ≠ 0 by linarith]
      dsimp [K] at hKu
      linarith
    have hdx_val : dx ≤ Phi (x 1) (y 1) dx := Phi_ge_id ⟨hdx0, hdx_lt⟩
    have hsub_icc : Set.Icc u₀ dx ⊆ Set.Ioo 0 Real.pi := fun s hs =>
      ⟨lt_of_lt_of_le hu₀_pos hs.1, lt_of_le_of_lt hs.2 hdx_lt⟩
    have hmem_iv : dx ∈ Set.Icc (Phi (x 1) (y 1) u₀) (Phi (x 1) (y 1) dx) :=
      ⟨le_of_lt hu₀_val, hdx_val⟩
    rcases intermediate_value_Icc hu₀_le_dx
        ((Phi_continuousOn (x 1) (y 1)).mono hsub_icc) hmem_iv with ⟨u, hu_icc, hu_eq⟩
    have hu_ioo : u ∈ Set.Ioo 0 Real.pi := hsub_icc hu_icc
    have hsu : Real.sin u ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hu_ioo.1 hu_ioo.2)
    let w : ℝ := (y 1 - x 1 * Real.cos u) / Real.sin u
    let ξ₀ : R2 := ![u * (1 + (x 1) ^ 2), u * w]
    have hξ₀_ne : ξ₀ 0 ≠ 0 := mul_ne_zero (ne_of_gt hu_ioo.1) (one_add_sq_ne (x 1))
    have hξ₀_l : ξ₀ 0 / (1 + (x 1) ^ 2) = u := mul_div_cancel_right₀ u (one_add_sq_ne (x 1))
    have hξ₀_w : ξ₀ 1 / u = w := mul_div_cancel_left₀ w (ne_of_gt hu_ioo.1)
    have hξ₀_end : myExp x 1 ξ₀ = y := by
      ext i; fin_cases i
      · change myExp x 1 ξ₀ 0 = y 0
        simp only [myExp, hξ₀_ne, ite_false, hξ₀_l, hξ₀_w, Matrix.cons_val_zero]
        rw [expX_eq_Phi hu_ioo, hu_eq]; dsimp [dx]; ring
      · change myExp x 1 ξ₀ 1 = y 1
        simp only [myExp, hξ₀_ne, ite_false, hξ₀_l, hξ₀_w, Matrix.cons_val_one, expY, mul_one]
        dsimp [w]; field_simp [hsu]; ring
    refine ⟨ξ₀, ⟨hξ₀_end, myExp_stays_in_M one_pos hx (hξ₀_end ▸ hy)⟩, ?_⟩
    rintro ξ ⟨hend, _⟩
    by_cases hv : ξ 0 = 0
    · have := congrFun hend 0; simp [myExp, hv] at this; linarith
    · set l : ℝ := ξ 0 / (1 + (x 1) ^ 2)
      set w' : ℝ := ξ 1 / l
      have hl_pos : 0 < l := by
        by_contra hle
        have hlneg : l < 0 := lt_of_le_of_ne (le_of_not_gt hle)
          (div_ne_zero hv (one_add_sq_ne (x 1)))
        have hanti : Antitone (expX (x 0) (x 1) l w') :=
          antitone_of_deriv_nonpos
            (fun s => (hasDerivAt_expX _ _ _ _ s).differentiableAt)
            (fun s => by
              rw [(hasDerivAt_expX _ _ _ _ s).deriv]
              exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hlneg) (by positivity))
        have h1 := hanti (show (0 : ℝ) ≤ 1 by norm_num)
        have h0x : expX (x 0) (x 1) l w' 0 = x 0 := by simp [expX]
        have he0 : expX (x 0) (x 1) l w' 1 = y 0 := by
          have := congrFun hend 0; simpa [myExp, hv, l, w'] using this
        linarith
      have he0 : expX (x 0) (x 1) l w' 1 = y 0 := by
        have := congrFun hend 0; simpa [myExp, hv, l, w'] using this
      have he1 : expY (x 1) l w' 1 = y 1 := by
        have := congrFun hend 1; simpa [myExp, hv, l, w'] using this
      have hl_le : l ≤ dx := by
        have := expX_ge_add_u (x₀ := x 0) (y₀ := x 1) (l := l) (w := w') hl_pos
        dsimp [dx]; linarith
      have hl_ioo : l ∈ Set.Ioo 0 Real.pi := ⟨hl_pos, lt_of_le_of_lt hl_le hdx_lt⟩
      have hsl : Real.sin l ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hl_ioo.1 hl_ioo.2)
      have hw'_eq : w' = (y 1 - x 1 * Real.cos l) / Real.sin l := by
        unfold expY at he1; simp only [mul_one] at he1
        exact (eq_div_iff hsl).mpr (by linarith)
      rw [hw'_eq, expX_eq_Phi hl_ioo] at he0
      have hphi_eq : Phi (x 1) (y 1) l = Phi (x 1) (y 1) u := by
        rw [hu_eq]; dsimp [dx]; linarith
      have hl_eq_u : l = u := (Phi_strictMonoOn (x 1) (y 1)).injOn hl_ioo hu_ioo hphi_eq
      ext i; fin_cases i
      · change ξ 0 = u * (1 + (x 1) ^ 2)
        rw [← hl_eq_u]; exact (div_mul_cancel₀ (ξ 0) (one_add_sq_ne (x 1))).symm
      · change ξ 1 = u * w
        have hww : w' = w := by rw [hw'_eq, hl_eq_u]
        rw [← hl_eq_u, ← hww]
        exact (mul_div_cancel₀ (ξ 1) (ne_of_gt hl_pos)).symm

private lemma myExp_scale (x ξ : R2) (c t : ℝ) :
    myExp x (c * t) ξ = myExp x t (c • ξ) := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_mul, zero_smul, myExp_zero]
    ext i; fin_cases i <;> simp [myExp]
  · by_cases hv : ξ 0 = 0
    · have hcv : (c • ξ) 0 = 0 := by simp [hv]
      ext i; fin_cases i
      · simp [myExp, hv, hcv]
      · simp [myExp, hv, hcv]; ring
    · have hcv : (c • ξ) 0 ≠ 0 := by simp [mul_ne_zero hc hv]
      set l : ℝ := ξ 0 / (1 + (x 1) ^ 2)
      set w : ℝ := ξ 1 / l
      have hl : (c • ξ) 0 / (1 + (x 1) ^ 2) = c * l := by
        simp [l, Pi.smul_apply, smul_eq_mul]; ring
      have hw : (c • ξ) 1 / (c * l) = w := by
        simp only [w, Pi.smul_apply, smul_eq_mul]
        have hd : l ≠ 0 := div_ne_zero hv (one_add_sq_ne (x 1))
        field_simp [hc, hd]
      have harg : l * (c * t) = (c * l) * t := by ring
      ext i; fin_cases i
      · change myExp x (c * t) ξ 0 = myExp x t (c • ξ) 0
        simp only [myExp, hv, hcv, ite_false, Matrix.cons_val_zero]
        change expX (x 0) (x 1) l w (c * t) =
          expX (x 0) (x 1) ((c • ξ) 0 / (1 + (x 1) ^ 2))
            ((c • ξ) 1 / ((c • ξ) 0 / (1 + (x 1) ^ 2))) t
        rw [hl, hw]; unfold expX; dsimp only; rw [harg]
      · change myExp x (c * t) ξ 1 = myExp x t (c • ξ) 1
        simp only [myExp, hv, hcv, ite_false, Matrix.cons_val_one]
        change expY (x 1) l w (c * t) =
          expY (x 1) ((c • ξ) 0 / (1 + (x 1) ^ 2))
            ((c • ξ) 1 / ((c • ξ) 0 / (1 + (x 1) ^ 2))) t
        rw [hl, hw]; unfold expY; rw [harg]

private lemma myExp_reverse (x ξ : R2) :
    ∀ t : ℝ, myExp (myExp x 1 ξ) t (-deriv (fun s => myExp x s ξ) 1) = myExp x (1 - t) ξ := by
  let γ : ℝ → R2 := fun t => myExp x (1 - t) ξ
  have hbase := myExp_ode x ξ
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ := hbase.1.comp (contDiff_const.sub contDiff_id)
  have hγ_diff : Differentiable ℝ (fun s => myExp x s ξ) := hbase.1.differentiable (by simp)
  have hγ_ode : OMA.S_mo_343292.IsGenCurve gMat fZero γ := by
    refine ⟨hγ_cd, fun t k => ?_⟩
    have hd1 : ∀ i : Fin 2, ∀ s,
        deriv (fun r => γ r i) s = -deriv (fun r => myExp x r ξ i) (1 - s) := by
      intro i s
      have hi : HasDerivAt (fun r => myExp x r ξ i)
          (deriv (fun r => myExp x r ξ i) (1 - s)) (1 - s) :=
        ((ContinuousLinearMap.proj i (R := ℝ)
          (φ := fun _ : Fin 2 => ℝ)).hasFDerivAt.comp_hasDerivAt (1 - s)
          (hγ_diff (1 - s)).hasDerivAt).differentiableAt.hasDerivAt
      have hcomp : HasDerivAt (fun r => γ r i)
          (deriv (fun r => myExp x r ξ i) (1 - s) * (-1)) s :=
        hi.comp s (hasDerivAt_one_sub s)
      exact hcomp.deriv.trans (by ring)
    have hd2 : deriv (fun s => deriv (fun r => γ r k) s) t =
        deriv (fun s => deriv (fun r => myExp x r ξ k) s) (1 - t) := by
      simp_rw [hd1 k]
      have hcd_d : DifferentiableAt ℝ (fun r => deriv (fun u => myExp x u ξ k) r) (1 - t) :=
        contDiff_top_deriv_diff (contDiff_pi.mp hbase.1 k) (1 - t)
      have hcomp : HasDerivAt (fun s => -deriv (fun r => myExp x r ξ k) (1 - s))
          (-(deriv (fun s => deriv (fun r => myExp x r ξ k) s) (1 - t) * (-1))) t :=
        (hcd_d.hasDerivAt.comp t (hasDerivAt_one_sub t)).neg
      exact hcomp.deriv.trans (by ring)
    have h0 := hbase.2 (1 - t) k
    rw [hd2]
    simp_rw [hd1]
    simp only [mul_neg, neg_mul, neg_neg]
    exact h0
  have h0 : γ 0 = myExp x 1 ξ := by simp [γ]
  have hd0 : deriv γ 0 = -deriv (fun s => myExp x s ξ) 1 := by
    have hs : HasDerivAt (fun r : ℝ => 1 - r) (-1) 0 := hasDerivAt_one_sub 0
    have hsub : (1 : ℝ) - 0 = 1 := sub_zero 1
    have hcomp : HasDerivAt γ ((-1 : ℝ) • deriv (fun s => myExp x s ξ) (1 - 0)) 0 :=
      (hγ_diff (1 - 0)).hasDerivAt.scomp (0 : ℝ) hs
    rw [hcomp.deriv, hsub, neg_one_smul]
  intro t
  exact (myExp_unique hγ_ode h0 hd0 t).symm

private lemma unique_affine_all : OMA.S_mo_343292.UniqueAffineCurve rho myExp := by
  intro x y hx hy
  rcases lt_trichotomy (x 0) (y 0) with hlt | heq | hgt
  · exact unique_affine_pos_dx hx hy hlt
  · refine ⟨![0, y 1 - x 1], ⟨?_, ?_⟩, ?_⟩
    · ext i; fin_cases i
      · simp [myExp, heq]
      · simp [myExp]
    · have hend : myExp x 1 ![0, y 1 - x 1] = y := by
        ext i; fin_cases i <;> simp [myExp, heq]
      exact myExp_stays_in_M one_pos hx (by rw [hend]; exact hy)
    · rintro ξ ⟨hend, _⟩
      by_cases hv : ξ 0 = 0
      · have h1 := congrFun hend 1; simp [myExp, hv] at h1
        ext i; fin_cases i
        · exact hv
        · change ξ 1 = y 1 - x 1; linarith
      · exfalso
        set l : ℝ := ξ 0 / (1 + (x 1) ^ 2)
        have hl : l ≠ 0 := div_ne_zero hv (one_add_sq_ne (x 1))
        set w : ℝ := ξ 1 / l
        have h0 : expX (x 0) (x 1) l w 1 = y 0 := by
          have := congrFun hend 0; simpa [myExp, hv, l, w] using this
        have h0x : expX (x 0) (x 1) l w 0 = x 0 := by simp [expX]
        rcases lt_or_gt_of_ne hl with hlneg | hlpos
        · have hstr : StrictAnti (expX (x 0) (x 1) l w) :=
            strictAnti_of_deriv_neg fun s => by
              rw [(hasDerivAt_expX _ _ _ _ s).deriv]
              exact mul_neg_of_neg_of_pos hlneg (one_add_sq_pos _)
          have := hstr (show (0 : ℝ) < 1 by norm_num)
          linarith
        · have hstr : StrictMono (expX (x 0) (x 1) l w) :=
            strictMono_of_deriv_pos fun s => by
              rw [(hasDerivAt_expX _ _ _ _ s).deriv]
              exact mul_pos hlpos (one_add_sq_pos _)
          have := hstr (show (0 : ℝ) < 1 by norm_num)
          linarith
  · rcases unique_affine_pos_dx hy hx hgt with ⟨η, ⟨hη_end, hη_in⟩, hη_uniq⟩
    let ξ₀ : R2 := -deriv (fun s => myExp y s η) 1
    have hrev : ∀ t, myExp x t ξ₀ = myExp y (1 - t) η := fun t => by
      have := myExp_reverse y η t; rwa [hη_end] at this
    refine ⟨ξ₀, ⟨?_, ?_⟩, ?_⟩
    · rw [hrev 1, sub_self, myExp_zero]
    · intro t ht; rw [hrev t]; exact hη_in (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · rintro ξ ⟨hξ_end, hξ_in⟩
      let η' : R2 := -deriv (fun s => myExp x s ξ) 1
      have hrev' : ∀ t, myExp y t η' = myExp x (1 - t) ξ := fun t => by
        have := myExp_reverse x ξ t; rwa [hξ_end] at this
      have hη'_eq : η' = η := hη_uniq η' ⟨by rw [hrev' 1, sub_self, myExp_zero],
        fun t ht => by rw [hrev' t]; exact hξ_in (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
      have hsame : ∀ t, myExp x t ξ = myExp x t ξ₀ := fun t => by
        rw [hrev t, ← hη'_eq, hrev' (1 - t)]; congr 1; ring
      have := congrArg (fun f : ℝ → R2 => deriv f 0) (funext hsame)
      rw [myExp_deriv_zero, myExp_deriv_zero] at this
      exact this

private lemma myExp_speed_const (x ξ : R2) (t : ℝ) :
    OMA.S_mo_343292.gInner gMat (myExp x t ξ) (deriv (fun s => myExp x s ξ) t)
      (deriv (fun s => myExp x s ξ) t) =
    OMA.S_mo_343292.gInner gMat x ξ ξ := by
  have hdiff : Differentiable ℝ (fun s => myExp x s ξ) := (myExp_ode x ξ).1.differentiable (by simp)
  have hsimp : ∀ s, OMA.S_mo_343292.gInner gMat (myExp x s ξ)
      (deriv (fun r => myExp x r ξ) s) (deriv (fun r => myExp x r ξ) s) =
      (1 + (myExp x s ξ 1) ^ 2)⁻¹ * (deriv (fun r => myExp x r ξ 0) s) ^ 2 +
        (deriv (fun r => myExp x r ξ 1) s) ^ 2 := fun s => by
    unfold OMA.S_mo_343292.gInner
    simp only [Fin.sum_univ_two, gMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, add_zero, zero_add, one_mul]
    rw [deriv_pi_apply (hdiff s) 0, deriv_pi_apply (hdiff s) 1]
    ring
  rw [hsimp t]
  have h0 : OMA.S_mo_343292.gInner gMat x ξ ξ =
      (1 + (x 1) ^ 2)⁻¹ * (ξ 0) ^ 2 + (ξ 1) ^ 2 := by
    unfold OMA.S_mo_343292.gInner
    simp only [Fin.sum_univ_two, gMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, add_zero, zero_add, one_mul]
    ring
  rw [h0]
  by_cases hv : ξ 0 = 0
  · have hfn : ∀ r, myExp x r ξ = ![x 0, x 1 + ξ 1 * r] := fun r => by
      ext i; simp [myExp, hv]
    simp_rw [hfn]
    rw [hv]
    have hd0 : deriv (fun _ : ℝ => x 0) t = 0 := deriv_const t (x 0)
    have hd1 : deriv (fun r : ℝ => x 1 + ξ 1 * r) t = ξ 1 :=
      (hasDerivAt_const_add_mul (x 1) (ξ 1) t).deriv
    change (1 + (x 1 + ξ 1 * t) ^ 2)⁻¹ * deriv (fun _ : ℝ => x 0) t ^ 2 +
      deriv (fun r : ℝ => x 1 + ξ 1 * r) t ^ 2 = _
    rw [hd0, hd1]; ring
  · set l : ℝ := ξ 0 / (1 + (x 1) ^ 2)
    have hl : l ≠ 0 := div_ne_zero hv (one_add_sq_ne (x 1))
    set w : ℝ := ξ 1 / l
    have hfn : ∀ r, myExp x r ξ = ![expX (x 0) (x 1) l w r, expY (x 1) l w r] := fun r => by
      ext i; simp [myExp, hv, l, w]
    simp_rw [hfn]
    change (1 + (expY (x 1) l w t) ^ 2)⁻¹ * (deriv (expX (x 0) (x 1) l w) t) ^ 2 +
      (deriv (expY (x 1) l w) t) ^ 2 = _
    rw [(hasDerivAt_expX _ _ _ _ t).deriv, (hasDerivAt_expY _ _ _ t).deriv]
    have hd : 1 + (expY (x 1) l w t) ^ 2 ≠ 0 := one_add_sq_ne _
    have hdx : 1 + (x 1) ^ 2 ≠ 0 := one_add_sq_ne _
    have hpy := Real.sin_sq_add_cos_sq (l * t)
    have h1 : (1 + (expY (x 1) l w t) ^ 2)⁻¹ * (l * (1 + (expY (x 1) l w t) ^ 2)) ^ 2 =
        l ^ 2 * (1 + (expY (x 1) l w t) ^ 2) := by field_simp [hd]
    rw [h1]
    have h2 : l ^ 2 * (1 + (expY (x 1) l w t) ^ 2) +
        (l * (-x 1 * Real.sin (l * t) + w * Real.cos (l * t))) ^ 2 =
        l ^ 2 * (1 + (x 1) ^ 2 + w ^ 2) := by
      unfold expY
      linear_combination l ^ 2 * ((x 1) ^ 2 + w ^ 2) * hpy
    rw [h2]
    dsimp [w, l]
    field_simp [hdx, hv]

private lemma gInner_smul (x v : R2) (c : ℝ) :
    OMA.S_mo_343292.gInner gMat x (c • v) (c • v) =
      c ^ 2 * OMA.S_mo_343292.gInner gMat x v v := by
  unfold OMA.S_mo_343292.gInner
  simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
  ring

private lemma unique_unit_speed_all :
    OMA.S_mo_343292.UniqueUnitSpeedCurve rho gMat myExp := by
  intro x y hx hy hne
  rcases unique_affine_all x y hx hy with ⟨ξ, ⟨hξ_end, hξ_in⟩, hξ_uniq⟩
  have hξ_ne : ξ ≠ 0 := by
    intro h0; apply hne
    have := hξ_end; rw [h0, show (0 : R2) = (0 : ℝ) • ξ by simp, ← myExp_scale] at this
    simpa [myExp_zero] using this
  have hgn_pos : 0 < OMA.S_mo_343292.gInner gMat x ξ ξ := gMat_isSmooth.2.2 x ξ hξ_ne
  let T : ℝ := Real.sqrt (OMA.S_mo_343292.gInner gMat x ξ ξ)
  have hT_pos : 0 < T := Real.sqrt_pos.mpr hgn_pos
  let η : R2 := T⁻¹ • ξ
  have hη_unit : OMA.S_mo_343292.gInner gMat x η η = 1 := by
    dsimp [η]; rw [gInner_smul, inv_pow, Real.sq_sqrt (le_of_lt hgn_pos)]
    exact inv_mul_cancel₀ (ne_of_gt hgn_pos)
  refine ⟨(T, η), ⟨hT_pos, ?_, ?_, ?_⟩, ?_⟩
  · intro t _; rw [myExp_speed_const, hη_unit]
  · dsimp [η]
    have := myExp_scale x ξ T⁻¹ T
    rw [inv_mul_cancel₀ (ne_of_gt hT_pos)] at this
    rw [← this, hξ_end]
  · intro t ht
    have h := myExp_scale x ξ T⁻¹ t
    rw [← h]
    exact hξ_in (T⁻¹ * t) ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt hT_pos)) ht.1, by
      rw [inv_mul_eq_div, div_le_one hT_pos]; exact ht.2⟩
  · rintro ⟨T', η'⟩ ⟨hT'_pos, hunit', hend', hin'⟩
    have hξ' : T' • η' = ξ := hξ_uniq (T' • η') ⟨by
      rw [← myExp_scale, mul_one]; exact hend',
      fun t ht => by
        rw [← myExp_scale]
        exact hin' (T' * t) ⟨mul_nonneg (le_of_lt hT'_pos) ht.1, by nlinarith [ht.2]⟩⟩
    have hsp' : OMA.S_mo_343292.gInner gMat x η' η' = 1 := by
      have h0 := hunit' 0 ⟨le_rfl, le_of_lt hT'_pos⟩
      rwa [myExp_speed_const] at h0
    have hT'_sq : T' ^ 2 = T ^ 2 := by
      have h1 := congrArg (fun v => OMA.S_mo_343292.gInner gMat x v v) hξ'
      rw [gInner_smul, hsp', mul_one] at h1
      rw [h1, Real.sq_sqrt (le_of_lt hgn_pos)]
    have hT'_eq : T' = T := by nlinarith
    have hη'_eq : η' = η := by
      dsimp [η]; rw [← hT'_eq, ← hξ', smul_smul, inv_mul_cancel₀ (ne_of_gt hT'_pos), one_smul]
    exact Prod.ext hT'_eq hη'_eq

private lemma not_noConjugatePoints :
    ¬ OMA.S_mo_343292.NoConjugatePoints rho myExp := by
  intro hnc
  let x₀ : R2 := ![0, 0]
  let ξ₀ : R2 := ![1, 0]
  have hx₀ : rho x₀ ≤ 0 := by
    unfold rho cEll
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_sub, zero_pow two_ne_zero, add_zero, sub_nonpos]
    have hps : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    rw [div_mul_eq_mul_div, div_le_one hps]; ring_nf; exact le_rfl
  have hξ₀_ne : ξ₀ ≠ 0 := by
    intro h; have := congrFun h 0; simp [ξ₀] at this
  have hcurve_in : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, rho (myExp x₀ t ξ₀) ≤ 0 := by
    intro t ht
    have hval : myExp x₀ t ξ₀ = ![t, 0] := by
      ext i; fin_cases i
      · simp [myExp, x₀, ξ₀, expX]
      · simp [myExp, x₀, ξ₀, expY]
    rw [hval]; unfold rho cEll
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_pow two_ne_zero, add_zero, sub_nonpos]
    have hps : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    rw [div_mul_eq_mul_div, div_le_one hps]
    nlinarith [ht.1, ht.2, Real.pi_pos]
  let G0 : ℝ × R2 → ℝ := fun p =>
    p.2 0 * p.1 + ((p.2 1 / p.2 0) ^ 2 / 2) * (p.2 0 * p.1) -
      ((p.2 1 / p.2 0) ^ 2 / 4) * Real.sin (2 * (p.2 0 * p.1))
  let G1 : ℝ × R2 → ℝ := fun p => (p.2 1 / p.2 0) * Real.sin (p.2 0 * p.1)
  have hev : (fun p : ℝ × R2 => myExp x₀ p.1 p.2) =ᶠ[nhds (Real.pi, ξ₀)]
      fun p => ![G0 p, G1 p] := by
    have hopen : IsOpen {p : ℝ × R2 | (0 : ℝ) < p.2 0} :=
      isOpen_lt continuous_const ((continuous_apply 0).comp continuous_snd)
    have hmem : (Real.pi, ξ₀) ∈ {p : ℝ × R2 | (0 : ℝ) < p.2 0} := by simp [ξ₀]
    filter_upwards [hopen.mem_nhds hmem] with p hp
    have hne : p.2 0 ≠ 0 := ne_of_gt hp
    ext i; fin_cases i
    · change myExp x₀ p.1 p.2 0 = G0 p
      simp only [myExp, hne, ite_false, x₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_pow two_ne_zero, add_zero, div_one, expX, G0]
      ring
    · change myExp x₀ p.1 p.2 1 = G1 p
      simp only [myExp, hne, ite_false, x₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_pow two_ne_zero, add_zero, div_one, expY, G1]
      ring
  have hp1_d : DifferentiableAt ℝ (fun p : ℝ × R2 => p.1) (Real.pi, ξ₀) :=
    differentiableAt_fst
  have hp20_d : DifferentiableAt ℝ (fun p : ℝ × R2 => p.2 0) (Real.pi, ξ₀) :=
    ((ContinuousLinearMap.proj (0 : Fin 2) (R := ℝ) (φ := fun _ : Fin 2 => ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ R2)).differentiableAt
  have hp21_d : DifferentiableAt ℝ (fun p : ℝ × R2 => p.2 1) (Real.pi, ξ₀) :=
    ((ContinuousLinearMap.proj (1 : Fin 2) (R := ℝ) (φ := fun _ : Fin 2 => ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ R2)).differentiableAt
  have hp20_ne : (Real.pi, ξ₀).2 0 ≠ 0 := by simp [ξ₀]
  have hinv_d : DifferentiableAt ℝ (fun p : ℝ × R2 => (p.2 0)⁻¹) (Real.pi, ξ₀) :=
    ((hasDerivAt_inv hp20_ne).comp_hasFDerivAt (Real.pi, ξ₀) hp20_d.hasFDerivAt).differentiableAt
  have hdiv_d : DifferentiableAt ℝ (fun p : ℝ × R2 => p.2 1 / p.2 0) (Real.pi, ξ₀) := by
    have hfun : (fun p : ℝ × R2 => p.2 1 / p.2 0) = fun p => p.2 1 * (p.2 0)⁻¹ :=
      funext fun p => div_eq_mul_inv _ _
    rw [hfun]
    exact hp21_d.mul hinv_d
  have hprod_d : DifferentiableAt ℝ (fun p : ℝ × R2 => p.2 0 * p.1) (Real.pi, ξ₀) :=
    hp20_d.mul hp1_d
  have hsin_d : DifferentiableAt ℝ (fun p : ℝ × R2 => Real.sin (p.2 0 * p.1)) (Real.pi, ξ₀) :=
    Real.differentiable_sin.differentiableAt.comp _ hprod_d
  have hG0_d : DifferentiableAt ℝ G0 (Real.pi, ξ₀) := by
    dsimp only [G0]
    have hsin2 : DifferentiableAt ℝ
        (fun p : ℝ × R2 => Real.sin (2 * (p.2 0 * p.1))) (Real.pi, ξ₀) :=
      Real.differentiable_sin.differentiableAt.comp _ (hprod_d.const_mul 2)
    have hsq2 : DifferentiableAt ℝ (fun p : ℝ × R2 => (p.2 1 / p.2 0) ^ 2 / 2) (Real.pi, ξ₀) := by
      have hf : (fun p : ℝ × R2 => (p.2 1 / p.2 0) ^ 2 / 2) =
          fun p => (p.2 1 / p.2 0) ^ 2 * (2 : ℝ)⁻¹ := funext fun _ => div_eq_mul_inv _ _
      rw [hf]; exact (hdiv_d.pow 2).mul_const ((2 : ℝ)⁻¹)
    have hsq4 : DifferentiableAt ℝ (fun p : ℝ × R2 => (p.2 1 / p.2 0) ^ 2 / 4) (Real.pi, ξ₀) := by
      have hf : (fun p : ℝ × R2 => (p.2 1 / p.2 0) ^ 2 / 4) =
          fun p => (p.2 1 / p.2 0) ^ 2 * (4 : ℝ)⁻¹ := funext fun _ => div_eq_mul_inv _ _
      rw [hf]; exact (hdiv_d.pow 2).mul_const ((4 : ℝ)⁻¹)
    exact (hprod_d.add (hsq2.mul hprod_d)).sub (hsq4.mul hsin2)
  have hG1_fd : HasFDerivAt G1 (0 : ℝ × R2 →L[ℝ] ℝ) (Real.pi, ξ₀) := by
    have hm := hdiv_d.hasFDerivAt.mul hsin_d.hasFDerivAt
    refine hm.congr_fderiv ?_
    simp [ξ₀, Real.sin_pi]
  have hG_diff : DifferentiableAt ℝ (fun p : ℝ × R2 => ![G0 p, G1 p]) (Real.pi, ξ₀) := by
    rw [differentiableAt_pi]
    intro i; fin_cases i
    · exact hG0_d
    · exact hG1_fd.differentiableAt
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × R2 => myExp x₀ p.1 p.2) (Real.pi, ξ₀) :=
    hG_diff.congr_of_eventuallyEq hev
  have hsurj := hnc x₀ ξ₀ Real.pi hx₀ hξ₀_ne Real.pi_pos hcurve_in hdiff
  rcases hsurj ![0, 1] with ⟨dp, hdp⟩
  have hproj : HasFDerivAt (fun p : ℝ × R2 => myExp x₀ p.1 p.2 1)
      (0 : ℝ × R2 →L[ℝ] ℝ) (Real.pi, ξ₀) :=
    hG1_fd.congr_of_eventuallyEq (hev.mono fun p hp => congrFun hp 1)
  have hproj2 : HasFDerivAt (fun p : ℝ × R2 => myExp x₀ p.1 p.2 1)
      ((ContinuousLinearMap.proj (1 : Fin 2) (R := ℝ) (φ := fun _ : Fin 2 => ℝ)).comp
        (fderiv ℝ (fun p : ℝ × R2 => myExp x₀ p.1 p.2) (Real.pi, ξ₀))) (Real.pi, ξ₀) :=
    (ContinuousLinearMap.proj (1 : Fin 2) (R := ℝ)
      (φ := fun _ : Fin 2 => ℝ)).hasFDerivAt.comp (Real.pi, ξ₀) hdiff.hasFDerivAt
  have heq_fd := hproj2.unique hproj
  have hval := congrArg (fun L : ℝ × R2 →L[ℝ] ℝ => L dp) heq_fd
  simp at hval
  rw [hdp] at hval
  simp at hval

end Mo343292Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343292.main) := by
  intro hmain
  exact Mo343292Proof.not_noConjugatePoints
    (hmain 2 Mo343292Proof.rho Mo343292Proof.gMat Mo343292Proof.fZero Mo343292Proof.myExp
      (by norm_num) Mo343292Proof.rho_isCompactSmooth Mo343292Proof.gMat_isSmooth
      Mo343292Proof.fZero_isSmooth Mo343292Proof.myExp_isExpMap
      Mo343292Proof.unique_affine_all Mo343292Proof.unique_unit_speed_all)
