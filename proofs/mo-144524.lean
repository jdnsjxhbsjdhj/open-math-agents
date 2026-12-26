import OMAStatements.S_mo_144524
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Metrizable.Urysohn

namespace Mo144524Proof

open Set Filter Function MeasureTheory Bundle
open scoped Manifold ContDiff Topology
open Classical
open OMA.S_mo_144524

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

/-! ### Part 1: Real `2 × 2` matrices of determinant `1` and Möbius action on `ℍ²` -/

structure SL2 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  det : a * d - b * c = 1

namespace SL2

def one : SL2 := ⟨1, 0, 0, 1, by ring⟩

def mul (g h : SL2) : SL2 :=
  ⟨g.a * h.a + g.b * h.c, g.a * h.b + g.b * h.d,
   g.c * h.a + g.d * h.c, g.c * h.b + g.d * h.d,
   by calc (g.a * h.a + g.b * h.c) * (g.c * h.b + g.d * h.d) -
             (g.a * h.b + g.b * h.d) * (g.c * h.a + g.d * h.c)
           = (g.a * g.d - g.b * g.c) * (h.a * h.d - h.b * h.c) := by ring
         _ = 1 := by rw [g.det, h.det, one_mul]⟩

def inv (g : SL2) : SL2 :=
  ⟨g.d, -g.b, -g.c, g.a, by linear_combination g.det⟩

def neg (g : SL2) : SL2 :=
  ⟨-g.a, -g.b, -g.c, -g.d, by linear_combination g.det⟩

lemma ext_iff {g h : SL2} :
    g = h ↔ g.a = h.a ∧ g.b = h.b ∧ g.c = h.c ∧ g.d = h.d := by
  cases g; cases h; simp

@[local simp] lemma mul_one (g : SL2) : g.mul one = g := by
  rw [ext_iff]; simp [mul, one]

@[local simp] lemma one_mul (g : SL2) : one.mul g = g := by
  rw [ext_iff]; simp [mul, one]

lemma mul_assoc (g h k : SL2) : (g.mul h).mul k = g.mul (h.mul k) := by
  rw [ext_iff]; simp [mul]; constructor <;> [ring; constructor <;> [ring; constructor <;> ring]]

@[local simp] lemma mul_inv (g : SL2) : g.mul g.inv = one := by
  rw [ext_iff]; simp only [mul, inv, one]
  exact ⟨by linear_combination g.det, by ring, by ring, by linear_combination g.det⟩

@[local simp] lemma inv_mul (g : SL2) : g.inv.mul g = one := by
  rw [ext_iff]; simp only [mul, inv, one]
  exact ⟨by linear_combination g.det, by ring, by ring, by linear_combination g.det⟩

/-- Frobenius squared norm `a² + b² + c² + d²`. -/
def frobSq (g : SL2) : ℝ := g.a ^ 2 + g.b ^ 2 + g.c ^ 2 + g.d ^ 2

@[local simp] lemma inv_frobSq (g : SL2) : g.inv.frobSq = g.frobSq := by
  simp only [frobSq, inv]; ring

lemma mul_frobSq_le (g h : SL2) : (g.mul h).frobSq ≤ g.frobSq * h.frobSq := by
  have : g.frobSq * h.frobSq - (g.mul h).frobSq =
      (g.a * h.c - g.b * h.a) ^ 2 + (g.a * h.d - g.b * h.b) ^ 2 +
      (g.c * h.c - g.d * h.a) ^ 2 + (g.c * h.d - g.d * h.b) ^ 2 := by
    simp only [frobSq, mul]; ring
  linarith [sq_nonneg (g.a * h.c - g.b * h.a), sq_nonneg (g.a * h.d - g.b * h.b),
    sq_nonneg (g.c * h.c - g.d * h.a), sq_nonneg (g.c * h.d - g.d * h.b)]

/-- Denominator `|c z + d|² = (c x + d)² + (c y)²` for `z = (x, y) ∈ ℍ²`. -/
def denSq (g : SL2) (z : E 2) : ℝ :=
  (g.c * z 0 + g.d) ^ 2 + (g.c * z 1) ^ 2

lemma denSq_pos (g : SL2) {z : E 2} (hz : 0 < z 1) : 0 < g.denSq z := by
  by_cases hc : g.c = 0
  · have hd : g.d ≠ 0 := by intro hd; have := g.det; simp [hc, hd] at this
    have : 0 < g.d ^ 2 := sq_pos_of_ne_zero hd
    dsimp [denSq]; rw [hc]; nlinarith
  · have : 0 < (g.c * z 1) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hc hz.ne')
    dsimp [denSq]; nlinarith [sq_nonneg (g.c * z 0 + g.d)]

/-- Möbius action `(a z + b) / (c z + d)` on `E 2`. -/
noncomputable def act (g : SL2) (z : E 2) : E 2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![((g.a * z 0 + g.b) * (g.c * z 0 + g.d) + g.a * g.c * z 1 ^ 2) / g.denSq z,
      z 1 / g.denSq z]

lemma act_im (g : SL2) (z : E 2) : (g.act z) 1 = z 1 / g.denSq z := rfl

lemma act_re (g : SL2) (z : E 2) :
    (g.act z) 0 =
      ((g.a * z 0 + g.b) * (g.c * z 0 + g.d) + g.a * g.c * z 1 ^ 2) / g.denSq z := rfl

lemma act_pos (g : SL2) {z : E 2} (hz : 0 < z 1) : 0 < (g.act z) 1 :=
  div_pos hz (g.denSq_pos hz)

/-- Complex-number bridge for effortless Möbius algebra. -/
noncomputable def toC (z : E 2) : ℂ := ⟨z 0, z 1⟩

lemma act_toC (g : SL2) {z : E 2} (hz : 0 < z 1) :
    toC (g.act z) = (g.a * toC z + g.b) / (g.c * toC z + g.d) := by
  have hden : g.denSq z ≠ 0 := (g.denSq_pos hz).ne'
  have hns : Complex.normSq (g.c * toC z + g.d) = g.denSq z := by
    simp [Complex.normSq_apply, toC, denSq]; ring
  rw [div_eq_mul_inv, Complex.inv_def, hns]
  apply Complex.ext
  · simp only [toC, act_re, Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      add_zero, zero_mul, neg_mul]
    field_simp [hden]; ring
  · simp only [toC, act_im, Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      add_zero, zero_mul, neg_mul]
    field_simp [hden]
    linear_combination -z 1 * g.det

lemma toC_inj {z w : E 2} (h : toC z = toC w) : z = w := by
  ext i; fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

lemma cden_ne (g : SL2) {z : E 2} (hz : 0 < z 1) : (g.c : ℂ) * toC z + g.d ≠ 0 := by
  intro h
  have hns : Complex.normSq ((g.c : ℂ) * toC z + g.d) = g.denSq z := by
    simp [Complex.normSq_apply, toC, denSq]; ring
  rw [h, map_zero] at hns
  exact (g.denSq_pos hz).ne' hns.symm

@[local simp] lemma one_act {z : E 2} (hz : 0 < z 1) : one.act z = z := by
  apply toC_inj; rw [act_toC one hz]; simp [one]

lemma mul_act (g h : SL2) {z : E 2} (hz : 0 < z 1) :
    (g.mul h).act z = g.act (h.act z) := by
  apply toC_inj
  have hhz : 0 < (h.act z) 1 := h.act_pos hz
  have hd1 := h.cden_ne hz
  have hd2 := g.cden_ne hhz
  have hd3 := (g.mul h).cden_ne hz
  rw [act_toC _ hz, act_toC g hhz, act_toC h hz]
  simp only [mul, Complex.ofReal_add, Complex.ofReal_mul]
  field_simp [hd1, hd2, hd3]; ring

@[local simp] lemma neg_act (g : SL2) {z : E 2} (hz : 0 < z 1) : g.neg.act z = g.act z := by
  apply toC_inj
  rw [act_toC _ hz, act_toC _ hz]
  have hd1 := g.cden_ne hz
  have hd2 : -(g.c : ℂ) * toC z + -(g.d : ℂ) ≠ 0 := by simpa [neg] using g.neg.cden_ne hz
  simp only [neg, Complex.ofReal_neg]
  rw [div_eq_div_iff hd2 hd1]; ring

lemma act_contDiffOn (g : SL2) : ContDiffOn ℝ ∞ g.act {z : E 2 | 0 < z 1} := by
  have hx : ContDiff ℝ ∞ (fun z : E 2 => z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hy : ContDiff ℝ ∞ (fun z : E 2 => z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hden : ContDiff ℝ ∞ g.denSq :=
    ((contDiff_const.mul hx).add contDiff_const).pow 2 |>.add ((contDiff_const.mul hy).pow 2)
  rw [contDiffOn_piLp]
  intro i; fin_cases i
  · have hnum : ContDiff ℝ ∞ (fun z : E 2 =>
        (g.a * z 0 + g.b) * (g.c * z 0 + g.d) + g.a * g.c * z 1 ^ 2) :=
      (((contDiff_const.mul hx).add contDiff_const).mul
        ((contDiff_const.mul hx).add contDiff_const)).add
        (contDiff_const.mul (hy.pow 2))
    exact hnum.contDiffOn.div hden.contDiffOn (fun z hz => (g.denSq_pos hz).ne')
  · exact hy.contDiffOn.div hden.contDiffOn (fun z hz => (g.denSq_pos hz).ne')

/-- Explicit Fréchet derivative of `g.act` at `z ∈ ℍ²`: complex multiplication by `(c z + d)⁻²`. -/
noncomputable def dact (g : SL2) (z : E 2) : E 2 →L[ℝ] E 2 :=
  let p := g.c * z 0 + g.d
  let q := g.c * z 1
  let alpha := (p ^ 2 - q ^ 2) / (g.denSq z) ^ 2
  let beta := -(2 * p * q) / (g.denSq z) ^ 2
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![alpha * u 0 - beta * u 1, beta * u 0 + alpha * u 1]
      map_add' := fun u v => by
        ext i; fin_cases i <;>
          (simp [PiLp.add_apply]; ring)
      map_smul' := fun r u => by
        ext i; fin_cases i <;>
          (simp [PiLp.smul_apply]; ring) }

lemma hasFDerivAt_div_real {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u v : X → ℝ} {du dv : X →L[ℝ] ℝ} {z : X}
    (hu : HasFDerivAt u du z) (hv : HasFDerivAt v dv z) (hvz : v z ≠ 0) :
    HasFDerivAt (fun w => u w / v w) ((1 / v z ^ 2) • (v z • du - u z • dv)) z := by
  have hinv : HasFDerivAt (fun w => (v w)⁻¹) ((-(v z ^ 2)⁻¹) • dv) z :=
    (hasDerivAt_inv hvz).comp_hasFDerivAt z hv
  have hmul : HasFDerivAt (fun w => u w / v w)
      (u z • ((-(v z ^ 2)⁻¹) • dv) + (v z)⁻¹ • du) z := by
    simpa only [div_eq_mul_inv] using hu.fun_mul hinv
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp [hvz]; ring

lemma hasFDerivAt_act (g : SL2) {z : E 2} (hz : 0 < z 1) :
    HasFDerivAt g.act (g.dact z) z := by
  have hden : g.denSq z ≠ 0 := (g.denSq_pos hz).ne'
  have hx : HasFDerivAt (fun w : E 2 => w 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hy : HasFDerivAt (fun w : E 2 => w 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  let pF : E 2 → ℝ := fun w => g.c * w 0 + g.d
  let qF : E 2 → ℝ := fun w => g.c * w 1
  have hp : HasFDerivAt pF (g.c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z :=
    (hx.const_mul g.c).add_const g.d
  have hq : HasFDerivAt qF (g.c • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z :=
    hy.const_mul g.c
  have hD : HasFDerivAt g.denSq
      ((2 * pF z) • (g.c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
       (2 * qF z) • (g.c • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) z := by
    refine ((hp.pow 2).add (hq.pow 2)).congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
    simp only [add_apply, smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one]
    ring
  have hcoord : ∀ i : Fin 2,
      HasFDerivAt (fun w : E 2 => (g.act w) i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (g.dact z)) z := by
    intro i; fin_cases i
    · let rF : E 2 → ℝ := fun w => g.a * w 0 + g.b
      have hr : HasFDerivAt rF (g.a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z :=
        (hx.const_mul g.a).add_const g.b
      have hy2 : HasFDerivAt (fun w : E 2 => g.a * g.c * w 1 ^ 2)
          ((g.a * g.c * (2 * z 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z := by
        refine ((hy.pow 2).const_mul (g.a * g.c)).congr_fderiv
          (ContinuousLinearMap.ext fun u => ?_)
        simp only [smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one]; ring
      refine (hasFDerivAt_div_real ((hr.mul hp).add hy2) hD hden).congr_fderiv
        (ContinuousLinearMap.ext fun u => ?_)
      have hdet := g.det
      have hden' : (g.c * z 0 + g.d) ^ 2 + (g.c * z 1) ^ 2 ≠ 0 := hden
      change (1 / g.denSq z ^ 2) *
          (g.denSq z * ((rF z * (g.c * u 0) + pF z * (g.a * u 0)) +
            g.a * g.c * (2 * z 1) * u 1) -
           (rF z * pF z + g.a * g.c * z 1 ^ 2) *
            ((2 * pF z) * (g.c * u 0) + (2 * qF z) * (g.c * u 1))) =
        (((g.c * z 0 + g.d) ^ 2 - (g.c * z 1) ^ 2) / g.denSq z ^ 2) * u 0 -
          (-(2 * (g.c * z 0 + g.d) * (g.c * z 1)) / g.denSq z ^ 2) * u 1
      have hD2 : g.denSq z ^ 2 ≠ 0 := pow_ne_zero 2 hden
      rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_sub_div_same, div_eq_div_iff hD2 hD2]
      dsimp only [pF, qF, rF, denSq]
      linear_combination
        (((g.c * z 0 + g.d) ^ 2 - (g.c * z 1) ^ 2) * u 0 +
          2 * (g.c * z 0 + g.d) * (g.c * z 1) * u 1) *
          ((g.c * z 0 + g.d) ^ 2 + (g.c * z 1) ^ 2) ^ 2 * hdet
    · refine (hasFDerivAt_div_real hy hD hden).congr_fderiv
        (ContinuousLinearMap.ext fun u => ?_)
      have hden' : (g.c * z 0 + g.d) ^ 2 + (g.c * z 1) ^ 2 ≠ 0 := hden
      change (1 / g.denSq z ^ 2) *
          (g.denSq z * u 1 - z 1 * ((2 * pF z) * (g.c * u 0) + (2 * qF z) * (g.c * u 1))) =
        (-(2 * (g.c * z 0 + g.d) * (g.c * z 1)) / g.denSq z ^ 2) * u 0 +
          (((g.c * z 0 + g.d) ^ 2 - (g.c * z 1) ^ 2) / g.denSq z ^ 2) * u 1
      dsimp only [pF, qF, denSq]
      field_simp [hden']; ring
  have hpi := hasFDerivAt_pi.mpr hcoord
  have heq := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap).hasFDerivAt.comp z hpi
  exact heq

/-- Hyperbolic inner product `⟨u, v⟩_z = (u₀ v₀ + u₁ v₁) / y²` is `SL₂(ℝ)`-invariant. -/
lemma dact_isometry (g : SL2) {z : E 2} (hz : 0 < z 1) (u v : E 2) :
    ((g.dact z u) 0 * (g.dact z v) 0 + (g.dact z u) 1 * (g.dact z v) 1) / (g.act z 1) ^ 2 =
      (u 0 * v 0 + u 1 * v 1) / (z 1) ^ 2 := by
  have hden : g.denSq z ≠ 0 := (g.denSq_pos hz).ne'
  have hy : z 1 ≠ 0 := hz.ne'
  have hsq : ((g.c * z 0 + g.d) ^ 2 - (g.c * z 1) ^ 2) ^ 2 +
      (2 * (g.c * z 0 + g.d) * (g.c * z 1)) ^ 2 = (g.denSq z) ^ 2 := by
    dsimp [denSq]; ring
  simp only [dact, act_im, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hden, hy]
  linear_combination (u 0 * v 0 + u 1 * v 1) * hsq

/-- Strictly hyperbolic matrices (`|a + d| > 2`) have no fixed points in `ℍ²`. -/
lemma act_ne_self_of_abs_trace_gt_two (g : SL2) (htr : 2 < |g.a + g.d|)
    {z : E 2} (hz : 0 < z 1) : g.act z ≠ z := by
  intro hfix
  have hc0 : g.c ≠ 0 := by
    intro hc
    have hdet : g.a * g.d = 1 := by linarith [g.det, show g.b * g.c = 0 by rw [hc, mul_zero]]
    have him : (g.act z) 1 = z 1 / g.d ^ 2 := by simp [act_im, denSq, hc]
    rw [hfix] at him
    have hd2 : g.d ^ 2 = 1 := by
      have hd0 : g.d ^ 2 ≠ 0 := by intro h; simp [h] at him; linarith
      have hmul : z 1 * g.d ^ 2 = z 1 * 1 := by linarith [(eq_div_iff hd0).mp him]
      exact mul_left_cancel₀ hz.ne' hmul
    have ha2 : g.a ^ 2 = 1 := by nlinarith
    have : (g.a + g.d) ^ 2 = 4 := by
      have : (g.a + g.d) ^ 2 = g.a ^ 2 + g.d ^ 2 + 2 * (g.a * g.d) := by ring
      linarith
    have : 4 < (g.a + g.d) ^ 2 := by nlinarith [sq_abs (g.a + g.d), abs_nonneg (g.a + g.d)]
    linarith
  have hC : ((g.a : ℂ) * toC z + g.b) = toC z * ((g.c : ℂ) * toC z + g.d) := by
    have := act_toC g hz
    rw [hfix] at this
    exact ((eq_div_iff (g.cden_ne hz)).mp this).symm
  have him := congrArg Complex.im hC
  have hre := congrArg Complex.re hC
  simp only [toC, Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, add_zero] at him hre
  have hx : z 0 = (g.a - g.d) / (2 * g.c) := by
    have : g.a * z 1 = (2 * g.c * z 0 + g.d) * z 1 := by linarith
    have := mul_right_cancel₀ hz.ne' this
    field_simp [hc0]; linarith
  have hdisc : 4 * g.c ^ 2 * z 1 ^ 2 = 4 - (g.a + g.d) ^ 2 := by
    have h1 : g.c * (z 0 ^ 2 - z 1 ^ 2) + (g.d - g.a) * z 0 - g.b = 0 := by linarith
    have h2 : 4 * g.c * (g.c * (z 0 ^ 2 - z 1 ^ 2) + (g.d - g.a) * z 0 - g.b) = 0 := by
      rw [h1, mul_zero]
    rw [hx] at h2; field_simp [hc0] at h2
    have hdet := g.det; nlinarith
  have htr2 : 4 < (g.a + g.d) ^ 2 := by
    have := sq_lt_sq.mpr (show |(2 : ℝ)| < |g.a + g.d| by simpa using htr)
    linarith
  nlinarith [sq_nonneg (2 * g.c * z 1)]

/-- Every strictly hyperbolic `g ∈ SL₂(ℝ)` with `g.a + g.d > 2` is `SL₂(ℝ)`-conjugate to
`diag(e^{L/2}, e^{-L/2})` for some `L > 0`. -/
lemma exists_conj_diag_of_trace_gt_two (g : SL2) (htr : 2 < g.a + g.d) :
    ∃ (h : SL2) (L : ℝ), 0 < L ∧
      (h.mul g).mul h.inv =
        ⟨Real.exp (L / 2), 0, 0, Real.exp (-(L / 2)),
         by rw [← Real.exp_add]; simp⟩ := by
  have hdisc : 0 < (g.a + g.d) ^ 2 - 4 := by nlinarith
  let s := Real.sqrt ((g.a + g.d) ^ 2 - 4)
  have hs : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs2 : s ^ 2 = (g.a + g.d) ^ 2 - 4 := Real.sq_sqrt hdisc.le
  let lam := (g.a + g.d + s) / 2
  let mu := (g.a + g.d - s) / 2
  have hlam1 : 1 < lam := by dsimp [lam]; linarith
  have hlm : lam * mu = 1 := by dsimp [lam, mu]; nlinarith
  have hmu_pos : 0 < mu := by nlinarith
  let L := 2 * Real.log lam
  have hL : 0 < L := mul_pos two_pos (Real.log_pos hlam1)
  have hexp1 : Real.exp (L / 2) = lam := by
    have : L / 2 = Real.log lam := by dsimp [L]; ring
    rw [this, Real.exp_log (by linarith)]
  have hexp2 : Real.exp (-(L / 2)) = mu := by
    rw [Real.exp_neg, hexp1]
    exact (eq_inv_of_mul_eq_one_left (by linarith)).symm
  have hchar : ∀ x : ℝ, x = lam ∨ x = mu → (g.a - x) * (g.d - x) = g.b * g.c := by
    intro x hx
    have : x ^ 2 - (g.a + g.d) * x + 1 = 0 := by
      rcases hx with rfl | rfl <;> (dsimp [lam, mu]; nlinarith)
    linear_combination this + g.det
  by_cases hc : g.c ≠ 0
  · -- Columns `(lam - d, c)` and `(mu - d, c)` have determinant `(lam - mu) * c = s * c ≠ 0`
    let v1x := lam - g.d; let v2x := mu - g.d
    have hdet0 : v1x * g.c - v2x * g.c = s * g.c := by dsimp [v1x, v2x, lam, mu]; ring
    by_cases hcp : 0 < g.c
    · let k := Real.sqrt (s * g.c)
      have hk : 0 < k := Real.sqrt_pos.mpr (mul_pos hs hcp)
      have hk2 : k ^ 2 = s * g.c := Real.sq_sqrt (mul_pos hs hcp).le
      let p : SL2 := ⟨v1x / k, v2x / k, g.c / k, g.c / k, by
        field_simp [hk.ne']; linarith⟩
      refine ⟨p.inv, L, hL, ?_⟩
      rw [ext_iff]; simp only [mul, inv, hexp1, hexp2, p]
      have h1 := hchar lam (Or.inl rfl)
      have h2 := hchar mu (Or.inr rfl)
      have hg1 : g.a * v1x + g.b * g.c = lam * v1x := by dsimp [v1x]; linarith [h1]
      have hg2 : g.a * v2x + g.b * g.c = mu * v2x := by dsimp [v2x]; linarith [h2]
      have hne2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk.ne'
      refine ⟨mul_right_cancel₀ hne2 ?_, mul_right_cancel₀ hne2 ?_,
              mul_right_cancel₀ hne2 ?_, mul_right_cancel₀ hne2 ?_⟩
      · calc ((g.c / k * g.a + -(v2x / k) * g.c) * (v1x / k) +
              (g.c / k * g.b + -(v2x / k) * g.d) * - -(g.c / k)) * k ^ 2
            = g.c * (g.a * v1x + g.b * g.c) - v2x * g.c * (v1x + g.d) := by
              field_simp [hk.ne']; ring
          _ = lam * k ^ 2 := by rw [hg1, hk2]; dsimp [v1x]; linear_combination -lam * hdet0
      · calc ((g.c / k * g.a + -(v2x / k) * g.c) * - -(v2x / k) +
              (g.c / k * g.b + -(v2x / k) * g.d) * (g.c / k)) * k ^ 2
            = g.c * (g.a * v2x + g.b * g.c - v2x * (v2x + g.d)) := by
              field_simp [hk.ne']; ring
          _ = 0 * k ^ 2 := by rw [hg2]; dsimp [v2x]; ring
      · calc ((-(g.c / k) * g.a + v1x / k * g.c) * (v1x / k) +
              (-(g.c / k) * g.b + v1x / k * g.d) * - -(g.c / k)) * k ^ 2
            = g.c * (-(g.a * v1x + g.b * g.c) + v1x * (v1x + g.d)) := by
              field_simp [hk.ne']; ring
          _ = 0 * k ^ 2 := by rw [hg1]; dsimp [v1x]; ring
      · calc ((-(g.c / k) * g.a + v1x / k * g.c) * - -(v2x / k) +
              (-(g.c / k) * g.b + v1x / k * g.d) * (g.c / k)) * k ^ 2
            = -(g.c * (g.a * v2x + g.b * g.c)) + v1x * g.c * (v2x + g.d) := by
              field_simp [hk.ne']; ring
          _ = mu * k ^ 2 := by rw [hg2, hk2]; dsimp [v2x]; linear_combination -mu * hdet0
    · have hcn : g.c < 0 := lt_of_le_of_ne (le_of_not_gt hcp) hc
      let k := Real.sqrt (s * (-g.c))
      have hk : 0 < k := Real.sqrt_pos.mpr (mul_pos hs (neg_pos.mpr hcn))
      have hk2 : k ^ 2 = -(s * g.c) := by
        rw [Real.sq_sqrt (mul_pos hs (neg_pos.mpr hcn)).le]; ring
      let p : SL2 := ⟨v1x / k, -v2x / k, g.c / k, -g.c / k, by
        field_simp [hk.ne']; linarith⟩
      refine ⟨p.inv, L, hL, ?_⟩
      rw [ext_iff]; simp only [mul, inv, hexp1, hexp2, p]
      have h1 := hchar lam (Or.inl rfl)
      have h2 := hchar mu (Or.inr rfl)
      have hg1 : g.a * v1x + g.b * g.c = lam * v1x := by dsimp [v1x]; linarith [h1]
      have hg2 : g.a * v2x + g.b * g.c = mu * v2x := by dsimp [v2x]; linarith [h2]
      have hne2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk.ne'
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine mul_right_cancel₀ hne2 ?_
        calc ((-g.c / k * g.a + -(-v2x / k) * g.c) * (v1x / k) +
              (-g.c / k * g.b + -(-v2x / k) * g.d) * - -(g.c / k)) * k ^ 2
            = -(g.c * (g.a * v1x + g.b * g.c)) + v2x * g.c * (v1x + g.d) := by
              field_simp [hk.ne']; ring
          _ = lam * k ^ 2 := by rw [hg1, hk2]; dsimp [v1x]; linear_combination lam * hdet0
      · refine mul_right_cancel₀ hne2 ?_
        calc ((-g.c / k * g.a + -(-v2x / k) * g.c) * - -(-v2x / k) +
              (-g.c / k * g.b + -(-v2x / k) * g.d) * (-g.c / k)) * k ^ 2
            = g.c * (g.a * v2x + g.b * g.c - v2x * (v2x + g.d)) := by
              field_simp [hk.ne']; ring
          _ = 0 * k ^ 2 := by rw [hg2]; dsimp [v2x]; ring
      · refine mul_right_cancel₀ hne2 ?_
        calc ((-(g.c / k) * g.a + v1x / k * g.c) * (v1x / k) +
              (-(g.c / k) * g.b + v1x / k * g.d) * - -(g.c / k)) * k ^ 2
            = g.c * (-(g.a * v1x + g.b * g.c) + v1x * (v1x + g.d)) := by
              field_simp [hk.ne']; ring
          _ = 0 * k ^ 2 := by rw [hg1]; dsimp [v1x]; ring
      · refine mul_right_cancel₀ hne2 ?_
        calc ((-(g.c / k) * g.a + v1x / k * g.c) * - -(-v2x / k) +
              (-(g.c / k) * g.b + v1x / k * g.d) * (-g.c / k)) * k ^ 2
            = g.c * (g.a * v2x + g.b * g.c) - v1x * g.c * (v2x + g.d) := by
              field_simp [hk.ne']; ring
          _ = mu * k ^ 2 := by rw [hg2, hk2]; dsimp [v2x]; linear_combination mu * hdet0
  · push Not at hc
    have had : g.a * g.d = 1 := by have := g.det; rw [hc] at this; linarith
    have hcases : (g.a = lam ∧ g.d = mu) ∨ (g.a = mu ∧ g.d = lam) := by
      have : (g.a - lam) * (g.a - mu) = 0 := by
        have hsum : lam + mu = g.a + g.d := by dsimp [lam, mu]; ring
        calc (g.a - lam) * (g.a - mu) = g.a ^ 2 - (lam + mu) * g.a + lam * mu := by ring
          _ = g.a ^ 2 - (g.a + g.d) * g.a + 1 := by rw [hsum, hlm]
          _ = 1 - g.a * g.d := by ring
          _ = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · left; exact ⟨by linarith, by nlinarith⟩
      · right; exact ⟨by linarith, by nlinarith⟩
    have hne : lam - mu ≠ 0 := by dsimp [lam, mu]; linarith
    rcases hcases with ⟨ha, hd⟩ | ⟨ha, hd⟩
    · let h : SL2 := ⟨1, g.b / (lam - mu), 0, 1, by ring⟩
      refine ⟨h, L, hL, ?_⟩
      rw [ext_iff]; simp only [mul, inv, h, hc, ha, hd, hexp1, hexp2]
      refine ⟨by ring, ?_, by ring, by ring⟩
      field_simp [hne]; ring
    · let h : SL2 := ⟨0, 1, -1, 0, by ring⟩
      let h1 : SL2 := ⟨1, g.b / (mu - lam), 0, 1, by ring⟩
      have hne' : mu - lam ≠ 0 := sub_ne_zero.mpr (fun h => hne (by linarith))
      refine ⟨h.mul h1, L, hL, ?_⟩
      rw [ext_iff]; simp only [mul, inv, h, h1, hc, ha, hd, hexp1, hexp2]
      refine ⟨by ring, by ring, ?_, by ring⟩
      field_simp [hne']; ring

/-- Standard transitive lift `g_z ∈ SL₂(ℝ)` sending `(0, 1)` to `z = (x, y) ∈ ℍ²`. -/
noncomputable def liftPt (z : E 2) (hz : 0 < z 1) : SL2 :=
  let r := Real.sqrt (z 1)
  ⟨r, z 0 / r, 0, 1 / r, by
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
    field_simp [hr]; ring⟩

lemma liftPt_act_I (z : E 2) (hz : 0 < z 1) :
    (liftPt z hz).act ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]) = z := by
  have hr : 0 < Real.sqrt (z 1) := Real.sqrt_pos.mpr hz
  have hr2 : Real.sqrt (z 1) ^ 2 = z 1 := Real.sq_sqrt hz.le
  have hden : (liftPt z hz).denSq ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]) = 1 / z 1 := by
    change (0 * (0 : ℝ) + 1 / Real.sqrt (z 1)) ^ 2 + (0 * (1 : ℝ)) ^ 2 = 1 / z 1
    simp [hr2]
  ext i; fin_cases i
  · change ((liftPt z hz).act _) 0 = z 0
    rw [act_re, hden]
    change ((Real.sqrt (z 1) * 0 + z 0 / Real.sqrt (z 1)) * (0 * 0 + 1 / Real.sqrt (z 1)) +
        Real.sqrt (z 1) * 0 * 1 ^ 2) / (1 / z 1) = z 0
    field_simp [hr.ne', hz.ne']; rw [hr2]; ring
  · change ((liftPt z hz).act _) 1 = z 1
    rw [act_im, hden]
    change (1 : ℝ) / (1 / z 1) = z 1
    field_simp [hz.ne']

/-- Stabilizer of `(0, 1)` in `SL₂(ℝ)` is `SO(2)`, which has `frobSq = 2`. -/
lemma frobSq_eq_two_of_fix_I (k : SL2)
    (hk : k.act ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]) =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]) : k.frobSq = 2 := by
  have him : (k.act ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1])) 1 = 1 := by rw [hk]; rfl
  have hre : (k.act ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1])) 0 = 0 := by rw [hk]; rfl
  change (1 : ℝ) / ((k.c * 0 + k.d) ^ 2 + (k.c * 1) ^ 2) = 1 at him
  change ((k.a * 0 + k.b) * (k.c * 0 + k.d) + k.a * k.c * 1 ^ 2) /
      ((k.c * 0 + k.d) ^ 2 + (k.c * 1) ^ 2) = 0 at hre
  simp only [mul_zero, zero_add, _root_.mul_one, one_pow] at him hre
  have hcd : k.d ^ 2 + k.c ^ 2 = 1 := by
    have hne : k.d ^ 2 + k.c ^ 2 ≠ 0 := by intro h; rw [h, div_zero] at him; norm_num at him
    exact (div_eq_one_iff_eq hne).mp him |>.symm
  have hbd : k.b * k.d + k.a * k.c = 0 := by
    rw [hcd, div_one] at hre; exact hre
  have hab : k.a ^ 2 + k.b ^ 2 = 1 := by
    have : (k.a ^ 2 + k.b ^ 2) * (k.d ^ 2 + k.c ^ 2) =
        (k.a * k.d - k.b * k.c) ^ 2 + (k.b * k.d + k.a * k.c) ^ 2 := by ring
    rw [hcd, _root_.mul_one, k.det, hbd] at this; linarith
  dsimp [frobSq]; linarith

end SL2

/-! ### Part 2: Arithmetic cocompact Fuchsian group `Γ(3) ⊂ (2, 3 / ℚ)¹` -/

abbrev QuatZ := Fin 4 → ℤ

def qNorm (q : QuatZ) : ℤ :=
  q 0 ^ 2 - 2 * q 1 ^ 2 - 3 * q 2 ^ 2 + 6 * q 3 ^ 2

def qOne : QuatZ := ![1, 0, 0, 0]

def qConj (q : QuatZ) : QuatZ := ![q 0, -q 1, -q 2, -q 3]

def qMul (p q : QuatZ) : QuatZ :=
  ![p 0 * q 0 + 2 * p 1 * q 1 + 3 * p 2 * q 2 - 6 * p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 - 3 * p 2 * q 3 + 3 * p 3 * q 2,
    p 0 * q 2 + p 2 * q 0 + 2 * p 1 * q 3 - 2 * p 3 * q 1,
    p 0 * q 3 + p 3 * q 0 + p 1 * q 2 - p 2 * q 1]

lemma qNorm_mul (p q : QuatZ) : qNorm (qMul p q) = qNorm p * qNorm q := by
  simp only [qNorm, qMul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma qMul_conj (q : QuatZ) : qMul q (qConj q) = ![qNorm q, 0, 0, 0] := by
  ext i; fin_cases i <;> (simp only [qMul, qConj, qNorm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

/-- `(2, 3 / ℚ)` is a division algebra: `a² - 2b² - 3c² + 6d² = 0 → a = b = c = d = 0`. -/
lemma qNorm_eq_zero_iff (q : QuatZ) : qNorm q = 0 ↔ q = 0 := by
  refine ⟨?_, fun h => by subst h; simp [qNorm]⟩
  have hmod3 : ∀ x y : ℤ, (x ^ 2 - 2 * y ^ 2) % 3 = 0 → 3 ∣ x ∧ 3 ∣ y := by
    intro x y h
    have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
    have h2 : ((x % 3) * (x % 3) - 2 * ((y % 3) * (y % 3))) % 3 = 0 := by
      have : (x ^ 2 - 2 * y ^ 2) % 3 =
          ((x % 3) * (x % 3) - 2 * ((y % 3) * (y % 3))) % 3 := by
        simp [sq, Int.sub_emod, Int.mul_emod]
      omega
    have h00 : x % 3 = 0 ∧ y % 3 = 0 := by
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
        (rw [hx, hy] at h2; omega)
    exact ⟨Int.dvd_of_emod_eq_zero h00.1, Int.dvd_of_emod_eq_zero h00.2⟩
  suffices ∀ N : ℕ, ∀ q : QuatZ,
      (q 0).natAbs + (q 1).natAbs + (q 2).natAbs + (q 3).natAbs ≤ N →
      qNorm q = 0 → q = 0 from fun h => this _ q le_rfl h
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro q hN hq
    by_cases h0 : (q 0).natAbs + (q 1).natAbs + (q 2).natAbs + (q 3).natAbs = 0
    · have e0 : q 0 = 0 := by omega
      have e1 : q 1 = 0 := by omega
      have e2 : q 2 = 0 := by omega
      have e3 : q 3 = 0 := by omega
      ext i; fin_cases i <;> assumption
    · dsimp [qNorm] at hq
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hmod3 (q 0) (q 1) (by omega)
      have hcd : q 2 ^ 2 - 2 * q 3 ^ 2 = 3 * (a ^ 2 - 2 * b ^ 2) := by
        rw [ha, hb] at hq; linarith
      obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hmod3 (q 2) (q 3) (by omega)
      let q' : QuatZ := ![a, b, c, d]
      have hq' : qNorm q' = 0 := by
        dsimp [qNorm, q']; rw [hc, hd] at hcd; linarith
      have hlt : (q' 0).natAbs + (q' 1).natAbs + (q' 2).natAbs + (q' 3).natAbs < N := by
        dsimp [q']; omega
      have hz := ih _ hlt q' le_rfl hq'
      have ha0 : a = 0 := congrFun hz 0
      have hb0 : b = 0 := congrFun hz 1
      have hc0 : c = 0 := congrFun hz 2
      have hd0 : d = 0 := congrFun hz 3
      ext i; fin_cases i <;> simp [ha, hb, hc, hd, ha0, hb0, hc0, hd0]

/-- Principal congruence subgroup `Γ(3)` of norm-`1` units in `ℤ[i, j, k]`. -/
def inGamma (q : QuatZ) : Prop :=
  qNorm q = 1 ∧ 3 ∣ (q 0 - 1) ∧ 3 ∣ q 1 ∧ 3 ∣ q 2 ∧ 3 ∣ q 3

lemma inGamma_one : inGamma qOne := by
  refine ⟨by simp [qNorm, qOne], ?_, ?_, ?_, ?_⟩ <;> simp [qOne]

lemma inGamma_conj {q : QuatZ} (hq : inGamma q) : inGamma (qConj q) := by
  rcases hq with ⟨hn, h0, h1, h2, h3⟩
  refine ⟨by simpa [qNorm, qConj] using hn, h0, dvd_neg.mpr h1, dvd_neg.mpr h2, dvd_neg.mpr h3⟩

lemma inGamma_mul {p q : QuatZ} (hp : inGamma p) (hq : inGamma q) : inGamma (qMul p q) := by
  rcases hp with ⟨hpn, ⟨a1, ha1⟩, ⟨b1, hb1⟩, ⟨c1, hc1⟩, ⟨d1, hd1⟩⟩
  rcases hq with ⟨hqn, ⟨a2, ha2⟩, ⟨b2, hb2⟩, ⟨c2, hc2⟩, ⟨d2, hd2⟩⟩
  have hp0 : p 0 = 3 * a1 + 1 := by linarith
  have hq0 : q 0 = 3 * a2 + 1 := by linarith
  refine ⟨by rw [qNorm_mul, hpn, hqn, one_mul], ?_, ?_, ?_, ?_⟩ <;>
    (simp only [qMul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hp0, hq0, hb1, hc1, hd1, hb2, hc2, hd2])
  · exact ⟨3 * a1 * a2 + a1 + a2 + 6 * b1 * b2 + 9 * c1 * c2 - 18 * d1 * d2, by ring⟩
  · exact ⟨(3 * a1 + 1) * b2 + b1 * (3 * a2 + 1) - 9 * c1 * d2 + 9 * d1 * c2, by ring⟩
  · exact ⟨(3 * a1 + 1) * c2 + c1 * (3 * a2 + 1) + 6 * b1 * d2 - 6 * d1 * b2, by ring⟩
  · exact ⟨(3 * a1 + 1) * d2 + d1 * (3 * a2 + 1) + 3 * b1 * c2 - 3 * c1 * b2, by ring⟩

/-- Embedding `ρ : Γ(3) → SL₂(ℝ)`. -/
noncomputable def qToSL2 (q : QuatZ) (hq : qNorm q = 1) : SL2 :=
  let s2 := Real.sqrt 2
  let s3 := Real.sqrt 3
  let s6 := s2 * s3
  ⟨q 0 + q 1 * s2, q 2 * s3 + q 3 * s6,
   q 2 * s3 - q 3 * s6, q 0 - q 1 * s2,
   by
     have h2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
     have h3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
     have hn : (q 0 : ℝ) ^ 2 - 2 * (q 1 : ℝ) ^ 2 - 3 * (q 2 : ℝ) ^ 2 + 6 * (q 3 : ℝ) ^ 2 = 1 := by
       exact_mod_cast hq
     calc ((q 0 : ℝ) + q 1 * s2) * (q 0 - q 1 * s2) -
             (q 2 * s3 + q 3 * s6) * (q 2 * s3 - q 3 * s6)
           = (q 0 : ℝ) ^ 2 - s2 ^ 2 * (q 1 : ℝ) ^ 2 - s3 ^ 2 * (q 2 : ℝ) ^ 2 +
             s2 ^ 2 * s3 ^ 2 * (q 3 : ℝ) ^ 2 := by dsimp [s6]; ring
         _ = 1 := by rw [h2, h3]; linarith⟩

lemma qToSL2_one : qToSL2 qOne inGamma_one.1 = SL2.one := by
  rw [SL2.ext_iff]; simp [qToSL2, qOne, SL2.one]

lemma qToSL2_mul {p q : QuatZ} (hp : qNorm p = 1) (hq : qNorm q = 1) :
    qToSL2 (qMul p q) (by rw [qNorm_mul, hp, hq, one_mul]) =
      (qToSL2 p hp).mul (qToSL2 q hq) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [SL2.ext_iff]
  simp only [qToSL2, SL2.mul, qMul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ring_nf; simp only [h2, h3]; first | done | ring)

lemma qToSL2_conj {q : QuatZ} (hq : qNorm q = 1) :
    qToSL2 (qConj q) (by simpa [qNorm, qConj] using hq) = (qToSL2 q hq).inv := by
  rw [SL2.ext_iff]; simp [qToSL2, qConj, SL2.inv]; ring_nf; simp

/-- Every `q ∈ Γ(3) \ {1}` is strictly hyperbolic with `|tr ρ(q)| ≥ 4 > 2`. -/
lemma inGamma_abs_trace_ge_four {q : QuatZ} (hq : inGamma q) (hne : q ≠ qOne) :
    4 ≤ |(qToSL2 q hq.1).a + (qToSL2 q hq.1).d| := by
  have ha_ne : q 0 ≠ 1 := by
    intro ha
    have hn := hq.1; dsimp [qNorm] at hn; rw [ha] at hn
    let q' : QuatZ := ![0, q 1, q 2, q 3]
    have hq' : qNorm q' = 0 := by dsimp [qNorm, q']; linarith
    have hz := (qNorm_eq_zero_iff q').mp hq'
    apply hne; ext i; fin_cases i
    · exact ha
    · exact congrFun hz 1
    · exact congrFun hz 2
    · exact congrFun hz 3
  rcases hq.2.1 with ⟨k, hk⟩
  have ha2 : 2 ≤ |q 0| := by
    have : k ≠ 0 := by omega
    rcases lt_or_gt_of_ne this with h | h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  have htr : (qToSL2 q hq.1).a + (qToSL2 q hq.1).d = 2 * (q 0 : ℝ) := by
    simp [qToSL2]; ring
  rw [htr, abs_mul, abs_of_pos two_pos]
  have ha2' : (2 : ℝ) ≤ |(q 0 : ℝ)| := by exact_mod_cast ha2
  linarith

/-- Explicit nontrivial diagonal element `q₀ = (577, 408, 0, 0) ∈ Γ(3)`. -/
def q0 : QuatZ := ![577, 408, 0, 0]

lemma inGamma_q0 : inGamma q0 := by
  refine ⟨?_, ⟨192, ?_⟩, ⟨136, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩ <;> simp [qNorm, q0]

/-- Finiteness of `q ∈ Γ(3)` with bounded Frobenius norm. -/
lemma finite_inGamma_frobSq_le (C : ℝ) :
    {q : QuatZ | ∃ hq : inGamma q, (qToSL2 q hq.1).frobSq ≤ C}.Finite := by
  let M : ℕ := Nat.ceil (max C 0) + 1
  let box : Set QuatZ := Set.pi univ (fun _ => Icc (-(M : ℤ)) (M : ℤ))
  have hfin : box.Finite := Finite.pi (fun _ => finite_Icc _ _)
  refine hfin.subset fun q ⟨hq, hle⟩ => ?_
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hf : (qToSL2 q hq.1).frobSq =
      2 * (q 0 : ℝ) ^ 2 + 4 * (q 1 : ℝ) ^ 2 + 6 * (q 2 : ℝ) ^ 2 + 12 * (q 3 : ℝ) ^ 2 := by
    dsimp [SL2.frobSq, qToSL2]
    calc ((q 0 : ℝ) + q 1 * Real.sqrt 2) ^ 2 +
          (q 2 * Real.sqrt 3 + q 3 * (Real.sqrt 2 * Real.sqrt 3)) ^ 2 +
          (q 2 * Real.sqrt 3 - q 3 * (Real.sqrt 2 * Real.sqrt 3)) ^ 2 +
          (q 0 - q 1 * Real.sqrt 2) ^ 2
        = 2 * (q 0 : ℝ) ^ 2 + 2 * (q 1 : ℝ) ^ 2 * Real.sqrt 2 ^ 2 +
          2 * (q 2 : ℝ) ^ 2 * Real.sqrt 3 ^ 2 +
          2 * (q 3 : ℝ) ^ 2 * Real.sqrt 2 ^ 2 * Real.sqrt 3 ^ 2 := by ring
      _ = _ := by rw [h2, h3]; ring
  have hM : C ≤ (M : ℝ) := by
    dsimp [M]; push_cast
    linarith [Nat.le_ceil (max C 0), le_max_left C 0]
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by dsimp [M]; push_cast; linarith
  have hbd : ∀ i : Fin 4, (q i : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
    have hM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    have h0s := sq_nonneg (q 0 : ℝ); have h1s := sq_nonneg (q 1 : ℝ)
    have h2s := sq_nonneg (q 2 : ℝ); have h3s := sq_nonneg (q 3 : ℝ)
    intro i; fin_cases i
    · change (q 0 : ℝ) ^ 2 ≤ _; linarith
    · change (q 1 : ℝ) ^ 2 ≤ _; linarith
    · change (q 2 : ℝ) ^ 2 ≤ _; linarith
    · change (q 3 : ℝ) ^ 2 ≤ _; linarith
  intro i _
  have habs : |(q i : ℝ)| ≤ (M : ℝ) := by
    have := Real.sqrt_le_sqrt (hbd i)
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by linarith)] at this
  have habsZ : |q i| ≤ (M : ℤ) := by exact_mod_cast habs
  exact abs_le.mp habsZ

/-- Explicit `4 × 4` determinant formula. -/
lemma det4_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.det_fin_three, Matrix.submatrix_apply]
  have e : (Fin.succ (0 : Fin 3) : Fin 4) = 1 ∧ (Fin.succ (1 : Fin 3) : Fin 4) = 2 ∧
      (Fin.succ (2 : Fin 3) : Fin 4) = 3 ∧
      (0 : Fin 4).succAbove 0 = 1 ∧ (0 : Fin 4).succAbove 1 = 2 ∧ (0 : Fin 4).succAbove 2 = 3 ∧
      (1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧ (1 : Fin 4).succAbove 2 = 3 ∧
      (2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧ (2 : Fin 4).succAbove 2 = 3 ∧
      (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧ (3 : Fin 4).succAbove 2 = 2 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [e, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl]
  ring

/-- Left `Γ(3)`-congruence lemma on `{q ∈ ℤ⁴ | 1 ≤ |qNorm q| ≤ 12}` (mod `83160 = 3 · lcm(1..12)`). -/
lemma same_gamma_class_of_mod {q₁ q₂ : QuatZ}
    (hq₂ : 1 ≤ |qNorm q₂| ∧ |qNorm q₂| ≤ 12) (hm_eq : qNorm q₁ = qNorm q₂)
    (hmod : ∀ i : Fin 4, q₁ i % 83160 = q₂ i % 83160) :
    ∃ γ : QuatZ, inGamma γ ∧ q₁ = qMul γ q₂ := by
  set m := qNorm q₂
  have hm0 : m ≠ 0 := fun h => by have := hq₂.1; change 1 ≤ |m| at this; simp [h] at this
  have h83160 : (3 * m) ∣ (83160 : ℤ) := by
    have hle := abs_le.mp hq₂.2
    have : m = -12 ∨ m = -11 ∨ m = -10 ∨ m = -9 ∨ m = -8 ∨ m = -7 ∨ m = -6 ∨ m = -5 ∨
        m = -4 ∨ m = -3 ∨ m = -2 ∨ m = -1 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨
        m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h]; norm_num)
  have hdvd : ∀ i : Fin 4, (3 * m) ∣ (q₁ i - q₂ i) := fun i => by
    have hi := hmod i
    exact dvd_trans h83160 (Int.dvd_of_emod_eq_zero (by omega))
  obtain ⟨k0, hk0⟩ := hdvd 0; obtain ⟨k1, hk1⟩ := hdvd 1
  obtain ⟨k2, hk2⟩ := hdvd 2; obtain ⟨k3, hk3⟩ := hdvd 3
  have hq1_0 : q₁ 0 = q₂ 0 + 3 * m * k0 := by linarith
  have hq1_1 : q₁ 1 = q₂ 1 + 3 * m * k1 := by linarith
  have hq1_2 : q₁ 2 = q₂ 2 + 3 * m * k2 := by linarith
  have hq1_3 : q₁ 3 = q₂ 3 + 3 * m * k3 := by linarith
  let prod := qMul q₁ (qConj q₂)
  have hdiv : ∃ a b c d : ℤ,
      prod 0 = m * (1 + 3 * a) ∧ prod 1 = m * (3 * b) ∧
      prod 2 = m * (3 * c) ∧ prod 3 = m * (3 * d) := by
    have hmc : qMul q₂ (qConj q₂) = ![m, 0, 0, 0] := qMul_conj q₂
    have hc0 := congrFun hmc 0; have hc1 := congrFun hmc 1
    have hc2 := congrFun hmc 2; have hc3 := congrFun hmc 3
    simp only [qMul, qConj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at hc0 hc1 hc2 hc3
    refine ⟨k0 * q₂ 0 - 2 * k1 * q₂ 1 - 3 * k2 * q₂ 2 + 6 * k3 * q₂ 3,
            -k0 * q₂ 1 + k1 * q₂ 0 + 3 * k2 * q₂ 3 - 3 * k3 * q₂ 2,
            -k0 * q₂ 2 + k2 * q₂ 0 - 2 * k1 * q₂ 3 + 2 * k3 * q₂ 1,
            -k0 * q₂ 3 + k3 * q₂ 0 - k1 * q₂ 2 + k2 * q₂ 1, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [prod, qMul, qConj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hq1_0, hq1_1, hq1_2, hq1_3]; linarith)
  rcases hdiv with ⟨a, b, c, d, hd0, hd1, hd2, hd3⟩
  let γ : QuatZ := ![1 + 3 * a, 3 * b, 3 * c, 3 * d]
  have hprod_eq : prod = fun i => m * γ i := by ext i; fin_cases i <;> assumption
  have hγ_norm : qNorm γ = 1 := by
    have h1 : qNorm prod = m ^ 2 := by
      dsimp [prod]; rw [qNorm_mul, hm_eq]
      have : qNorm (qConj q₂) = m := by dsimp [qNorm, qConj, m]; ring
      rw [this, sq]
    have h2 : qNorm prod = m ^ 2 * qNorm γ := by rw [hprod_eq]; dsimp [qNorm]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hm0) (by linarith)
  refine ⟨γ, ⟨hγ_norm, ⟨a, by simp [γ]⟩, ⟨b, by simp [γ]⟩, ⟨c, by simp [γ]⟩, ⟨d, by simp [γ]⟩⟩, ?_⟩
  have hassoc : qMul prod q₂ = fun i => m * q₁ i := by
    ext i; fin_cases i <;> (dsimp [prod, qMul, qConj, m, qNorm]; ring)
  have hassoc2 : qMul prod q₂ = fun i => m * (qMul γ q₂) i := by
    rw [hprod_eq]; ext i; fin_cases i <;> (dsimp [qMul]; ring)
  ext i; exact mul_left_cancel₀ hm0 (congrFun (hassoc.symm.trans hassoc2) i)

/-- Cocompactness of `Γ(3) \ SL₂(ℝ)` via Minkowski's convex body theorem on `ℤ⁴`. -/
lemma exists_gamma_minkowski (rhoL : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hdet_rho : LinearMap.det rhoL = 24) : ∀ g : SL2, ∃ q : QuatZ, q ≠ 0 ∧
      let u : Fin 4 → ℝ := rhoL (fun i => (q i : ℝ))
      |g.d * u 0 - g.b * u 2| < 5 / 2 ∧ |g.d * u 1 - g.b * u 3| < 5 / 2 ∧
      |-g.c * u 0 + g.a * u 2| < 5 / 2 ∧ |-g.c * u 1 + g.a * u 3| < 5 / 2 := by
  intro g
  let gL : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun u =>
        ![g.d * u 0 - g.b * u 2, g.d * u 1 - g.b * u 3,
          -g.c * u 0 + g.a * u 2, -g.c * u 1 + g.a * u 3]
      map_add' := fun u v => by ext i; fin_cases i <;> (simp; ring)
      map_smul' := fun r u => by ext i; fin_cases i <;> (simp; ring) }
  have hdet_gL : LinearMap.det gL = 1 := by
    rw [← LinearMap.det_toMatrix', det4_eq]
    have hg00 : LinearMap.toMatrix' gL 0 0 = g.d := by simp [gL, LinearMap.toMatrix'_apply]
    have hg01 : LinearMap.toMatrix' gL 0 1 = 0 := by simp [gL, LinearMap.toMatrix'_apply]
    have hg02 : LinearMap.toMatrix' gL 0 2 = -g.b := by simp [gL, LinearMap.toMatrix'_apply]
    have hg03 : LinearMap.toMatrix' gL 0 3 = 0 := by simp [gL, LinearMap.toMatrix'_apply]
    have hg10 : LinearMap.toMatrix' gL 1 0 = 0 := by simp [gL, LinearMap.toMatrix'_apply]
    have hg11 : LinearMap.toMatrix' gL 1 1 = g.d := by simp [gL, LinearMap.toMatrix'_apply]
    have hg12 : LinearMap.toMatrix' gL 1 2 = 0 := by simp [gL, LinearMap.toMatrix'_apply]
    have hg13 : LinearMap.toMatrix' gL 1 3 = -g.b := by simp [gL, LinearMap.toMatrix'_apply]
    have hg20 : LinearMap.toMatrix' gL 2 0 = -g.c := by simp [gL, LinearMap.toMatrix'_apply]
    have hg21 : LinearMap.toMatrix' gL 2 1 = 0 := by simp [gL, LinearMap.toMatrix'_apply]
    have hg22 : LinearMap.toMatrix' gL 2 2 = g.a := by simp [gL, LinearMap.toMatrix'_apply]
    have hg23 : LinearMap.toMatrix' gL 2 3 = 0 := by simp [gL, LinearMap.toMatrix'_apply]
    have hg30 : LinearMap.toMatrix' gL 3 0 = 0 := by simp [gL, LinearMap.toMatrix'_apply]
    have hg31 : LinearMap.toMatrix' gL 3 1 = -g.c := by simp [gL, LinearMap.toMatrix'_apply]
    have hg32 : LinearMap.toMatrix' gL 3 2 = 0 := by simp [gL, LinearMap.toMatrix'_apply]
    have hg33 : LinearMap.toMatrix' gL 3 3 = g.a := by simp [gL, LinearMap.toMatrix'_apply]
    rw [hg00, hg01, hg02, hg03, hg10, hg11, hg12, hg13,
        hg20, hg21, hg22, hg23, hg30, hg31, hg32, hg33]
    linear_combination (g.a * g.d - g.b * g.c + 1) * g.det
  let T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := gL.comp rhoL
  have hdet_T : LinearMap.det T = 24 := by
    rw [LinearMap.det_comp, hdet_gL, one_mul, hdet_rho]
  have hdet_ne : LinearMap.det T ≠ 0 := by rw [hdet_T]; norm_num
  let cube : Set (Fin 4 → ℝ) := Set.pi univ (fun _ => Ioo (-5 / 2 : ℝ) (5 / 2))
  let K : Set (Fin 4 → ℝ) := T ⁻¹' cube
  have hK_symm : ∀ x ∈ K, -x ∈ K := fun x hx i _ => by
    have hi : -5 / 2 < (T x) i ∧ (T x) i < 5 / 2 := hx i trivial
    rw [map_neg, Pi.neg_apply]; exact ⟨by linarith, by linarith⟩
  have hK_conv : Convex ℝ K :=
    (convex_pi fun _ _ => convex_Ioo (-5 / 2) (5 / 2)).linear_preimage T
  have hvol_cube : volume cube = ENNReal.ofReal 625 := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by norm_num)]; norm_num
  have hvol_K : volume K = ENNReal.ofReal (625 / 24) := by
    rw [Measure.addHaar_preimage_linearMap volume hdet_ne, hdet_T, hvol_cube,
      abs_of_pos (by norm_num : (0 : ℝ) < 24⁻¹), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  let B := Pi.basisFun ℝ (Fin 4)
  have hfund := ZSpan.isAddFundamentalDomain B volume
  have hvol_F : volume (ZSpan.fundamentalDomain B) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have hmat : Matrix.of B = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j; by_cases h : i = j <;> simp [B, Matrix.one_apply, h, eq_comm]
    rw [hmat, Matrix.det_one]; simp
  have hlt_vol : volume (ZSpan.fundamentalDomain B) * 2 ^ Module.finrank ℝ (Fin 4 → ℝ) <
      volume K := by
    rw [hvol_F, one_mul, Module.finrank_fin_fun, hvol_K]
    have h16 : ((2 : ENNReal) ^ 4) = ENNReal.ofReal 16 := by norm_num
    rw [h16]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  let fZ : QuatZ → (Fin 4 → ℝ) := fun q i => (q i : ℝ)
  have hrange : Set.range fZ = (Submodule.span ℤ (Set.range B) : Set (Fin 4 → ℝ)) := by
    ext x; constructor
    · rintro ⟨q, rfl⟩
      have hsum : fZ q = ∑ i : Fin 4, q i • B i := funext fun j => by
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp [fZ, B]
        · intro i _ hij; simp [B, hij.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro hx
      refine Submodule.span_induction ?_ ⟨0, by ext i; simp [fZ]⟩
        (fun a b _ _ ⟨qa, ha⟩ ⟨qb, hb⟩ => ⟨qa + qb, by ext i; simp [fZ, ← ha, ← hb]⟩)
        (fun k a _ ⟨qa, ha⟩ => ⟨k • qa, by ext i; simp [fZ, ← ha]⟩) hx
      rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j 1, funext fun i => by
        by_cases h : i = j <;> simp [fZ, B, h]⟩
  let _ : Countable (Submodule.span ℤ (Set.range B)) := by
    rw [← SetLike.coe_sort_coe, ← hrange]
    exact Set.countable_coe_iff.mpr (Set.countable_range fZ)
  obtain ⟨⟨x, hxL⟩, hxne, hxK⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L := (Submodule.span ℤ (Set.range B)).toAddSubgroup) hfund hK_symm hK_conv hlt_vol
  obtain ⟨q, hxq⟩ : ∃ q : QuatZ, fZ q = x := by rw [← Set.mem_range, hrange]; exact hxL
  refine ⟨q, fun h0 => hxne (Subtype.ext (funext fun i => by
    show x i = 0; rw [← congrFun hxq i, h0]; simp [fZ])), ?_⟩
  have hxq' : (fun i => (q i : ℝ)) = x := hxq
  rw [hxq']
  have hlt52 : ∀ i : Fin 4, |(T x) i| < 5 / 2 := fun i =>
    abs_lt.mpr ⟨by linarith [(hxK i trivial).1], (hxK i trivial).2⟩
  exact ⟨hlt52 0, hlt52 1, hlt52 2, hlt52 3⟩

lemma exists_gamma_frobSq_bound :
    ∃ R : ℝ, 0 < R ∧ ∀ g : SL2, ∃ (q : QuatZ) (hq : inGamma q),
      (g.inv.mul (qToSL2 q hq.1)).frobSq ≤ R := by
  let s2 := Real.sqrt 2
  let s3 := Real.sqrt 3
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let rhoL : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun u =>
        ![u 0 + s2 * u 1, s3 * u 2 + s2 * s3 * u 3,
          s3 * u 2 - s2 * s3 * u 3, u 0 - s2 * u 1]
      map_add' := fun u v => by ext i; fin_cases i <;> (simp; ring)
      map_smul' := fun r u => by ext i; fin_cases i <;> (simp; ring) }
  have hdet_rho : LinearMap.det rhoL = 24 := by
    rw [← LinearMap.det_toMatrix', det4_eq]
    have e : ∀ i j : Fin 4, LinearMap.toMatrix' rhoL i j = rhoL (Pi.single j 1) i :=
      fun _ _ => rfl
    simp only [e]
    have r0 : rhoL (Pi.single 0 1) = ![1, 0, 0, 1] := by ext i; fin_cases i <;> simp [rhoL]
    have r1 : rhoL (Pi.single 1 1) = ![s2, 0, 0, -s2] := by ext i; fin_cases i <;> simp [rhoL]
    have r2 : rhoL (Pi.single 2 1) = ![0, s3, s3, 0] := by ext i; fin_cases i <;> simp [rhoL]
    have r3 : rhoL (Pi.single 3 1) = ![0, s2 * s3, -(s2 * s3), 0] := by
      ext i; fin_cases i <;> simp [rhoL]
    rw [r0, r1, r2, r3]
    change (1 : ℝ) * (0 * (s3 * 0 - -(s2 * s3) * 0) - s3 * (0 * 0 - -(s2 * s3) * -s2) +
            s2 * s3 * (0 * 0 - s3 * -s2)) -
           s2 * (0 * (s3 * 0 - -(s2 * s3) * 0) - s3 * (0 * 0 - -(s2 * s3) * 1) +
            s2 * s3 * (0 * 0 - s3 * 1)) +
           0 * _ - 0 * _ = 24
    linear_combination 4 * s3 ^ 2 * hs2_sq + 8 * hs3_sq
  have hmink := exists_gamma_minkowski rhoL hdet_rho
  let S : Set QuatZ := {q | 1 ≤ |qNorm q| ∧ |qNorm q| ≤ 12}
  let sig : QuatZ → ℤ × (Fin 4 → ℤ) := fun q => (qNorm q, fun i => q i % 83160)
  have hfin_img : (sig '' S).Finite := by
    let Tset : Set (ℤ × (Fin 4 → ℤ)) :=
      Icc (-12 : ℤ) 12 ×ˢ Set.pi univ (fun _ => Ico (0 : ℤ) 83160)
    refine ((finite_Icc (-12 : ℤ) 12).prod (Finite.pi fun _ : Fin 4 => finite_Ico (0 : ℤ) 83160)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨abs_le.mp hq.2, fun i _ =>
      ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩⟩
  let invFrob : QuatZ → ℝ := fun r =>
    let u := rhoL (fun i => (r i : ℝ))
    (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) / (qNorm r : ℝ) ^ 2
  have hex_rep : ∀ p : hfin_img.toFinset, ∃ r ∈ S, sig r = p.1 := fun p => by
    simpa using hfin_img.mem_toFinset.mp p.2
  choose rep hrep_S hrep_sig using hex_rep
  let Mrep : ℝ := 1 + ∑ p : hfin_img.toFinset, invFrob (rep p)
  have hinv_nn_all : ∀ x : QuatZ, 0 ≤ invFrob x := fun x =>
    div_nonneg (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (sq_nonneg _)) (sq_nonneg _)
  have hMrep_pos : 0 < Mrep :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun p _ => hinv_nn_all (rep p))
  refine ⟨25 * Mrep, mul_pos (by norm_num) hMrep_pos, fun g => ?_⟩
  obtain ⟨q, hq_ne, hb0, hb1, hb2, hb3⟩ := hmink g
  set u : Fin 4 → ℝ := rhoL (fun i => (q i : ℝ))
  set w0 := g.d * u 0 - g.b * u 2
  set w1 := g.d * u 1 - g.b * u 3
  set w2 := -g.c * u 0 + g.a * u 2
  set w3 := -g.c * u 1 + g.a * u 3
  have hdet_w : w0 * w3 - w1 * w2 = (qNorm q : ℝ) := by
    have hu_det : u 0 * u 3 - u 1 * u 2 = (qNorm q : ℝ) := by
      simp only [u, rhoL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, qNorm]
      push_cast
      calc ((q 0 : ℝ) + s2 * q 1) * (q 0 - s2 * q 1) -
            (s3 * q 2 + s2 * s3 * q 3) * (s3 * q 2 - s2 * s3 * q 3)
          = (q 0 : ℝ) ^ 2 - s2 ^ 2 * (q 1 : ℝ) ^ 2 - s3 ^ 2 * (q 2 : ℝ) ^ 2 +
            s2 ^ 2 * s3 ^ 2 * (q 3 : ℝ) ^ 2 := by ring
        _ = _ := by rw [hs2_sq, hs3_sq]; ring
    calc w0 * w3 - w1 * w2
        = (g.a * g.d - g.b * g.c) * (u 0 * u 3 - u 1 * u 2) := by
          dsimp [w0, w1, w2, w3]; ring
      _ = (qNorm q : ℝ) := by rw [g.det, one_mul, hu_det]
  have hq_norm_ne : qNorm q ≠ 0 := mt (qNorm_eq_zero_iff q).mp hq_ne
  have hq_abs_lt : |(qNorm q : ℝ)| < 13 := by
    rw [← hdet_w]
    have h1 : |w0 * w3| < 25 / 4 := by
      rw [abs_mul]; nlinarith [abs_nonneg w0, abs_nonneg w3]
    have h2 : |w1 * w2| < 25 / 4 := by
      rw [abs_mul]; nlinarith [abs_nonneg w1, abs_nonneg w2]
    linarith [abs_sub (w0 * w3) (w1 * w2)]
  have hq_ltZ : |qNorm q| ≤ 12 := by
    by_contra hgt; push Not at hgt
    have h13 : (13 : ℝ) ≤ |(qNorm q : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast (show (13 : ℤ) ≤ |qNorm q| by omega)
    linarith
  have hqS : q ∈ S := ⟨Int.one_le_abs hq_norm_ne, hq_ltZ⟩
  let p : hfin_img.toFinset := ⟨sig q, hfin_img.mem_toFinset.mpr ⟨q, hqS, rfl⟩⟩
  obtain ⟨γ, hγ, hq_eq⟩ := same_gamma_class_of_mod (hrep_S p)
    (congrArg Prod.fst (hrep_sig p).symm) (fun i => congrFun (congrArg Prod.snd (hrep_sig p).symm) i)
  refine ⟨γ, hγ, ?_⟩
  set r := rep p
  set v : Fin 4 → ℝ := rhoL (fun i => (r i : ℝ))
  set mR : ℝ := (qNorm r : ℝ)
  have hmR_ne : mR ≠ 0 := by
    have hr1 : 1 ≤ |qNorm r| := (hrep_S p).1
    have hne : qNorm r ≠ 0 := fun h => by simp [h] at hr1
    exact Int.cast_ne_zero.mpr hne
  let hγM := g.inv.mul (qToSL2 γ hγ.1)
  have hmul_id :
      hγM.a = (w0 * v 3 - w1 * v 2) / mR ∧
      hγM.b = (-w0 * v 1 + w1 * v 0) / mR ∧
      hγM.c = (w2 * v 3 - w3 * v 2) / mR ∧
      hγM.d = (-w2 * v 1 + w3 * v 0) / mR := by
    have hv_det : v 0 * v 3 - v 1 * v 2 = mR := by
      simp only [v, rhoL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mR, qNorm]
      push_cast
      calc ((r 0 : ℝ) + s2 * r 1) * (r 0 - s2 * r 1) -
            (s3 * r 2 + s2 * s3 * r 3) * (s3 * r 2 - s2 * s3 * r 3)
          = (r 0 : ℝ) ^ 2 - s2 ^ 2 * (r 1 : ℝ) ^ 2 - s3 ^ 2 * (r 2 : ℝ) ^ 2 +
            s2 ^ 2 * s3 ^ 2 * (r 3 : ℝ) ^ 2 := by ring
        _ = _ := by rw [hs2_sq, hs3_sq]; ring
    set t := qToSL2 γ hγ.1
    have hu_tv : u 0 = t.a * v 0 + t.b * v 2 ∧ u 1 = t.a * v 1 + t.b * v 3 ∧
        u 2 = t.c * v 0 + t.d * v 2 ∧ u 3 = t.c * v 1 + t.d * v 3 := by
      have hqr : ∀ i, q i = (qMul γ r) i := fun i => congrFun hq_eq i
      have calc_entry : ∀ i : Fin 4, u i = (rhoL (fun j => ((qMul γ r) j : ℝ))) i :=
        fun i => by dsimp only [u]; rw [hq_eq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (
        try rw [calc_entry 0]
        try rw [calc_entry 1]
        try rw [calc_entry 2]
        try rw [calc_entry 3]
        dsimp only [v, t, qToSL2, rhoL, qMul, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, s2, s3]
        push_cast; ring_nf
        simp only [show Real.sqrt 2 ^ 2 = 2 from hs2_sq, show Real.sqrt 3 ^ 2 = 3 from hs3_sq]
        first | done | ring)
    have hw_hv : w0 = hγM.a * v 0 + hγM.b * v 2 ∧ w1 = hγM.a * v 1 + hγM.b * v 3 ∧
        w2 = hγM.c * v 0 + hγM.d * v 2 ∧ w3 = hγM.c * v 1 + hγM.d * v 3 := by
      rcases hu_tv with ⟨e0, e1, e2, e3⟩
      dsimp only [w0, w1, w2, w3, hγM, SL2.mul, SL2.inv]
      exact ⟨by rw [e0, e2]; ring, by rw [e1, e3]; ring,
             by rw [e0, e2]; ring, by rw [e1, e3]; ring⟩
    rcases hw_hv with ⟨f0, f1, f2, f3⟩
    refine ⟨(eq_div_iff hmR_ne).mpr (by rw [f0, f1]; linear_combination -hγM.a * hv_det),
            (eq_div_iff hmR_ne).mpr (by rw [f0, f1]; linear_combination -hγM.b * hv_det),
            (eq_div_iff hmR_ne).mpr (by rw [f2, f3]; linear_combination -hγM.c * hv_det),
            (eq_div_iff hmR_ne).mpr (by rw [f2, f3]; linear_combination -hγM.d * hv_det)⟩
  have hfrob : hγM.frobSq ≤ (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * invFrob r := by
    rcases hmul_id with ⟨e0, e1, e2, e3⟩
    have hdiff : (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
        ((w0 * v 3 - w1 * v 2) ^ 2 + (-w0 * v 1 + w1 * v 0) ^ 2 +
         (w2 * v 3 - w3 * v 2) ^ 2 + (-w2 * v 1 + w3 * v 0) ^ 2) =
        (w0 * v 2 + w1 * v 3) ^ 2 + (w0 * v 0 + w1 * v 1) ^ 2 +
        (w2 * v 2 + w3 * v 3) ^ 2 + (w2 * v 0 + w3 * v 1) ^ 2 := by ring
    have hle_num : (w0 * v 3 - w1 * v 2) ^ 2 + (-w0 * v 1 + w1 * v 0) ^ 2 +
        (w2 * v 3 - w3 * v 2) ^ 2 + (-w2 * v 1 + w3 * v 0) ^ 2 ≤
        (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
      have hnn : 0 ≤ (w0 * v 2 + w1 * v 3) ^ 2 + (w0 * v 0 + w1 * v 1) ^ 2 +
          (w2 * v 2 + w3 * v 3) ^ 2 + (w2 * v 0 + w3 * v 1) ^ 2 := by positivity
      linarith
    have hfr : hγM.frobSq =
        ((w0 * v 3 - w1 * v 2) ^ 2 + (-w0 * v 1 + w1 * v 0) ^ 2 +
         (w2 * v 3 - w3 * v 2) ^ 2 + (-w2 * v 1 + w3 * v 0) ^ 2) / mR ^ 2 := by
      dsimp [SL2.frobSq]; rw [e0, e1, e2, e3]; ring
    have hir : (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * invFrob r =
        (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2) *
          (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / mR ^ 2 := by
      change _ * ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / mR ^ 2) = _
      rw [mul_div_assoc]
    rw [hfr, hir]
    exact div_le_div_of_nonneg_right hle_num (sq_nonneg mR)
  have hw_le : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2 ≤ 25 := by
    have : ∀ x : ℝ, |x| < 5 / 2 → x ^ 2 ≤ 25 / 4 := fun x hx => by
      rw [abs_lt] at hx; nlinarith
    linarith [this w0 hb0, this w1 hb1, this w2 hb2, this w3 hb3]
  have hinv_le : invFrob r ≤ Mrep := by
    have hmem : invFrob r ≤ ∑ x : hfin_img.toFinset, invFrob (rep x) :=
      Finset.single_le_sum (fun x _ => hinv_nn_all (rep x)) (Finset.mem_univ p)
    change invFrob r ≤ 1 + ∑ x : hfin_img.toFinset, invFrob (rep x); linarith
  have hinv_nn : 0 ≤ invFrob r := hinv_nn_all r
  calc hγM.frobSq ≤ (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * invFrob r := hfrob
    _ ≤ 25 * invFrob r := mul_le_mul_of_nonneg_right hw_le hinv_nn
    _ ≤ 25 * Mrep := mul_le_mul_of_nonneg_left hinv_le (by norm_num)
/-! ### Part 3: Compact connected smooth hyperbolic surface `HypSurf = Γ(3) \ ℍ²` -/

def H2Set : Set (E 2) := {z : E 2 | 0 < z 1}

lemma isOpen_H2Set : IsOpen H2Set :=
  isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous

abbrev H2 := {z : E 2 // z ∈ H2Set}

def gammaRel (z w : H2) : Prop :=
  ∃ (q : QuatZ) (hq : inGamma q), (qToSL2 q hq.1).act z.1 = w.1

def gammaSetoid : Setoid H2 where
  r := gammaRel
  iseqv :=
    { refl := fun z => ⟨qOne, inGamma_one, by rw [qToSL2_one, SL2.one_act z.2]⟩
      symm := by
        rintro z w ⟨q, hq, h⟩
        refine ⟨qConj q, inGamma_conj hq, ?_⟩
        rw [qToSL2_conj hq.1, ← h, ← SL2.mul_act _ _ z.2, SL2.inv_mul, SL2.one_act z.2]
      trans := by
        rintro u v w ⟨q₁, hq₁, h₁⟩ ⟨q₂, hq₂, h₂⟩
        refine ⟨qMul q₂ q₁, inGamma_mul hq₂ hq₁, ?_⟩
        rw [qToSL2_mul hq₂.1 hq₁.1, SL2.mul_act _ _ u.2, h₁, h₂] }

abbrev HypSurf := Quotient gammaSetoid

def qmk (z : H2) : HypSurf := Quotient.mk gammaSetoid z

noncomputable def gActH2 (q : QuatZ) (hq : inGamma q) (z : H2) : H2 :=
  ⟨(qToSL2 q hq.1).act z.1, (qToSL2 q hq.1).act_pos z.2⟩

lemma qmk_gActH2 (q : QuatZ) (hq : inGamma q) (z : H2) :
    qmk (gActH2 q hq z) = qmk z :=
  Quotient.sound (gammaSetoid.symm ⟨q, hq, rfl⟩)

lemma isOpenMap_qmk : IsOpenMap qmk := by
  intro U hU
  rw [isOpen_coinduced]
  have hpre : qmk ⁻¹' (qmk '' U) =
      ⋃ q : {q : QuatZ // inGamma q}, gActH2 q.1 q.2 ⁻¹' U := by
    ext z; simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨w, hw, heq⟩
      rcases Quotient.exact heq with ⟨q, hq, hqw⟩
      refine ⟨⟨qConj q, inGamma_conj hq⟩, ?_⟩
      have : gActH2 (qConj q) (inGamma_conj hq) z = w := by
        apply Subtype.ext
        change (qToSL2 (qConj q) (by simpa [qNorm, qConj] using hq.1)).act z.1 = w.1
        rw [qToSL2_conj hq.1, ← hqw, ← SL2.mul_act _ _ w.2, SL2.inv_mul, SL2.one_act w.2]
      rwa [this]
    · rintro ⟨⟨q, hq⟩, hz⟩
      exact ⟨gActH2 q hq z, hz, qmk_gActH2 q hq z⟩
  change IsOpen (qmk ⁻¹' (qmk '' U)); rw [hpre]
  refine isOpen_iUnion fun ⟨q, hq⟩ => hU.preimage ?_
  exact Continuous.subtype_mk
    (((qToSL2 q hq.1).act_contDiffOn.continuousOn).comp_continuous
      continuous_subtype_val (fun z => z.2)) _

/-- Proper discontinuity of `Γ(3)` on closed balls inside `ℍ²`. -/
lemma finite_gamma_ball_inter (z₁ z₂ : H2) (r : ℝ) (hr : 0 < r)
    (hr₁ : 2 * r ≤ z₁.1 1) (hr₂ : 2 * r ≤ z₂.1 1) :
    {q : QuatZ | ∃ hq : inGamma q,
      ∃ w ∈ Metric.closedBall z₁.1 r,
        (qToSL2 q hq.1).act w ∈ Metric.closedBall z₂.1 r}.Finite := by
  let bd : H2 → ℝ := fun z =>
    (z.1 1 + r) + ((|z.1 0| + r) ^ 2 + 1) / (z.1 1 / 2)
  have hlift_le : ∀ (z : H2), 2 * r ≤ z.1 1 → ∀ w ∈ Metric.closedBall z.1 r,
      ∃ hw : 0 < w 1, (SL2.liftPt w hw).frobSq ≤ bd z := by
    intro z hrz w hw
    have hd0 : |w 0 - z.1 0| ≤ r := by
      have := dist_le_pi_dist w z.1 0
      rw [Metric.mem_closedBall] at hw
      have h1 : ‖w 0 - z.1 0‖ ≤ ‖w - z.1‖ := PiLp.norm_apply_le (w - z.1) 0
      simpa [Real.norm_eq_abs, dist_eq_norm] using h1.trans hw
    have hd1 : |w 1 - z.1 1| ≤ r := by
      rw [Metric.mem_closedBall] at hw
      have h1 : ‖w 1 - z.1 1‖ ≤ ‖w - z.1‖ := PiLp.norm_apply_le (w - z.1) 1
      simpa [Real.norm_eq_abs, dist_eq_norm] using h1.trans hw
    have hw1_lo : z.1 1 / 2 ≤ w 1 := by linarith [(abs_le.mp hd1).1]
    have hw1_hi : w 1 ≤ z.1 1 + r := by linarith [(abs_le.mp hd1).2]
    have hw1_pos : 0 < w 1 := by linarith [z.2]
    have hw0 : |w 0| ≤ |z.1 0| + r := by
      have := abs_add_le (w 0 - z.1 0) (z.1 0)
      rw [sub_add_cancel] at this; linarith
    refine ⟨hw1_pos, ?_⟩
    have hsq : Real.sqrt (w 1) ^ 2 = w 1 := Real.sq_sqrt hw1_pos.le
    have hf : (SL2.liftPt w hw1_pos).frobSq = w 1 + (w 0 ^ 2 + 1) / w 1 := by
      dsimp [SL2.frobSq, SL2.liftPt]
      rw [div_pow, div_pow, hsq]; ring
    rw [hf]; dsimp [bd]
    have hnum : w 0 ^ 2 + 1 ≤ (|z.1 0| + r) ^ 2 + 1 := by
      nlinarith [sq_abs (w 0), abs_nonneg (w 0)]
    have hdiv : (w 0 ^ 2 + 1) / w 1 ≤ ((|z.1 0| + r) ^ 2 + 1) / (z.1 1 / 2) := by
      calc (w 0 ^ 2 + 1) / w 1 ≤ ((|z.1 0| + r) ^ 2 + 1) / w 1 :=
            div_le_div_of_nonneg_right hnum hw1_pos.le
        _ ≤ ((|z.1 0| + r) ^ 2 + 1) / (z.1 1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (half_pos z.2) hw1_lo
    linarith
  refine (finite_inGamma_frobSq_le (bd z₂ * (2 * bd z₁))).subset ?_
  rintro q ⟨hq, w, hw1, hw2⟩
  obtain ⟨hw_pos, hb1⟩ := hlift_le z₁ hr₁ w hw1
  obtain ⟨hgw_pos, hb2⟩ := hlift_le z₂ hr₂ ((qToSL2 q hq.1).act w) hw2
  let g1 := SL2.liftPt w hw_pos
  let g2 := SL2.liftPt ((qToSL2 q hq.1).act w) hgw_pos
  let γ := qToSL2 q hq.1
  let k := (g2.inv.mul γ).mul g1
  let ptI : E 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  have hI_pos : (0 : ℝ) < ptI 1 := by change (0 : ℝ) < 1; norm_num
  have hk_fix : k.act ptI = ptI := by
    dsimp [k]
    rw [SL2.mul_act _ _ hI_pos, SL2.mul_act _ _ (g1.act_pos hI_pos),
      SL2.liftPt_act_I w hw_pos]
    have : g2.act ptI = γ.act w := SL2.liftPt_act_I _ hgw_pos
    rw [← this, ← SL2.mul_act _ _ hI_pos, SL2.inv_mul, SL2.one_act hI_pos]
  have hk_frob : k.frobSq = 2 := SL2.frobSq_eq_two_of_fix_I k hk_fix
  have hγ_eq : γ = g2.mul (k.mul g1.inv) := by
    change γ = g2.mul (((g2.inv.mul γ).mul g1).mul g1.inv)
    rw [SL2.mul_assoc (g2.inv.mul γ) g1 g1.inv, SL2.mul_inv, SL2.mul_one,
      ← SL2.mul_assoc, SL2.mul_inv, SL2.one_mul]
  refine ⟨hq, ?_⟩
  have hbd2_nn : 0 ≤ bd z₂ := (show 0 ≤ g2.frobSq by dsimp [SL2.frobSq]; positivity).trans hb2
  have hk1 : (k.mul g1.inv).frobSq ≤ 2 * bd z₁ := by
    calc (k.mul g1.inv).frobSq ≤ k.frobSq * g1.inv.frobSq := SL2.mul_frobSq_le _ _
      _ = 2 * g1.frobSq := by rw [hk_frob, SL2.inv_frobSq]
      _ ≤ 2 * bd z₁ := mul_le_mul_of_nonneg_left hb1 (by norm_num)
  calc γ.frobSq = (g2.mul (k.mul g1.inv)).frobSq := by rw [← hγ_eq]
    _ ≤ g2.frobSq * (k.mul g1.inv).frobSq := SL2.mul_frobSq_le _ _
    _ ≤ bd z₂ * (2 * bd z₁) :=
        mul_le_mul hb2 hk1 (by dsimp [SL2.frobSq]; positivity) hbd2_nn

/-- An admissible radius `r > 0` at `z ∈ ℍ²` makes `ball z r` an evenly covered chart domain. -/
def IsGoodBall (z : E 2) (r : ℝ) : Prop :=
  0 < r ∧ Metric.ball z r ⊆ H2Set ∧
  ∀ (q : QuatZ) (hq : inGamma q), q ≠ qOne →
    ∀ w ∈ Metric.ball z r, (qToSL2 q hq.1).act w ∉ Metric.ball z r

lemma exists_goodBall (z : H2) : ∃ r : ℝ, IsGoodBall z.1 r := by
  let r₀ := z.1 1 / 2
  have hr₀ : 0 < r₀ := half_pos z.2
  have h2r₀ : 2 * r₀ ≤ z.1 1 := by dsimp [r₀]; linarith
  have hfin := finite_gamma_ball_inter z z r₀ hr₀ h2r₀ h2r₀
  have hsep : ∀ q : hfin.toFinset, ∃ rq : ℝ, 0 < rq ∧
      (q.1 ≠ qOne → ∀ (hq : inGamma q.1), ∀ w ∈ Metric.ball z.1 rq,
        (qToSL2 q.1 hq.1).act w ∉ Metric.ball z.1 rq) := by
    intro q
    by_cases hne : q.1 = qOne
    · exact ⟨1, zero_lt_one, fun h => absurd hne h⟩
    · obtain ⟨hq, _⟩ := hfin.mem_toFinset.mp q.2
      have htr : 2 < |(qToSL2 q.1 hq.1).a + (qToSL2 q.1 hq.1).d| :=
        lt_of_lt_of_le (by norm_num) (inGamma_abs_trace_ge_four hq hne)
      have hne_z : (qToSL2 q.1 hq.1).act z.1 ≠ z.1 :=
        (qToSL2 q.1 hq.1).act_ne_self_of_abs_trace_gt_two htr z.2
      let d := dist ((qToSL2 q.1 hq.1).act z.1) z.1
      have hd : 0 < d := dist_pos.mpr hne_z
      have hcont : ContinuousAt (qToSL2 q.1 hq.1).act z.1 :=
        ((qToSL2 q.1 hq.1).act_contDiffOn.continuousOn z.1 z.2).continuousAt
          (isOpen_H2Set.mem_nhds z.2)
      obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hcont (d / 2) (half_pos hd)
      let rq := min δ (d / 2)
      refine ⟨rq, lt_min hδ0 (half_pos hd), fun _ hq' w hw hgw => ?_⟩
      have h1 : dist ((qToSL2 q.1 hq.1).act w) ((qToSL2 q.1 hq.1).act z.1) < d / 2 :=
        hδ (lt_of_lt_of_le hw (min_le_left _ _))
      have h2 : dist ((qToSL2 q.1 hq.1).act w) z.1 < d / 2 :=
        lt_of_lt_of_le hgw (min_le_right _ _)
      have h3 : d ≤ dist ((qToSL2 q.1 hq.1).act z.1) ((qToSL2 q.1 hq.1).act w) +
          dist ((qToSL2 q.1 hq.1).act w) z.1 := dist_triangle _ _ _
      rw [dist_comm] at h1; linarith
  choose rq hrq_pos hrq using hsep
  have hex_r : ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ ∀ q : hfin.toFinset, r ≤ rq q := by
    refine ⟨Finset.univ.inf' ?_ (fun q : Option hfin.toFinset => Option.elim q r₀ rq),
      ?_, ?_, ?_⟩
    · exact ⟨none, Finset.mem_univ _⟩
    · refine (Finset.lt_inf'_iff _).mpr ?_; rintro (_ | q) _
      · exact hr₀
      · exact hrq_pos q
    · exact Finset.inf'_le _ (Finset.mem_univ none)
    · intro q; exact Finset.inf'_le _ (Finset.mem_univ (some q))
  rcases hex_r with ⟨r, hr0, hr_le, hr_all⟩
  refine ⟨r, hr0, ?_, ?_⟩
  · intro w hw
    have hd1 : |w 1 - z.1 1| < r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - z.1) 1) hw
    show 0 < w 1
    linarith [(abs_lt.mp hd1).1, z.2]
  · intro q hq hne w hw hgw
    have hmem : q ∈ hfin.toFinset := hfin.mem_toFinset.mpr
      ⟨hq, w, (lt_of_lt_of_le hw hr_le).le, (lt_of_lt_of_le hgw hr_le).le⟩
    exact hrq ⟨q, hmem⟩ hne hq w (lt_of_lt_of_le hw (hr_all ⟨q, hmem⟩))
      (lt_of_lt_of_le hgw (hr_all ⟨q, hmem⟩))

instance instT2HypSurf : T2Space HypSurf := by
  refine ⟨fun p₁ p₂ hne => ?_⟩
  induction p₁ using Quotient.inductionOn with | h z₁ =>
  induction p₂ using Quotient.inductionOn with | h z₂ =>
  let r₀ : ℝ := min (z₁.1 1 / 2) (z₂.1 1 / 2)
  have hr₀ : 0 < r₀ := lt_min (half_pos z₁.2) (half_pos z₂.2)
  have hfin := finite_gamma_ball_inter z₁ z₂ r₀ hr₀
    (by linarith [min_le_left (z₁.1 1 / 2) (z₂.1 1 / 2)])
    (by linarith [min_le_right (z₁.1 1 / 2) (z₂.1 1 / 2)])
  have hsep : ∀ q : hfin.toFinset, ∃ rq : ℝ, 0 < rq ∧
      ∀ (hq : inGamma q.1), ∀ w ∈ Metric.ball z₁.1 rq,
        (qToSL2 q.1 hq.1).act w ∉ Metric.ball z₂.1 rq := by
    intro q
    obtain ⟨hq, _⟩ := hfin.mem_toFinset.mp q.2
    have hnez : (qToSL2 q.1 hq.1).act z₁.1 ≠ z₂.1 := fun heq =>
      hne (Quotient.sound ⟨q.1, hq, heq⟩)
    let d := dist ((qToSL2 q.1 hq.1).act z₁.1) z₂.1
    have hd : 0 < d := dist_pos.mpr hnez
    have hcont : ContinuousAt (qToSL2 q.1 hq.1).act z₁.1 :=
      ((qToSL2 q.1 hq.1).act_contDiffOn.continuousOn z₁.1 z₁.2).continuousAt
        (isOpen_H2Set.mem_nhds z₁.2)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hcont (d / 2) (half_pos hd)
    refine ⟨min δ (d / 2), lt_min hδ0 (half_pos hd), fun _ w hw hgw => ?_⟩
    have h1 := hδ (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _))
    have h2 := lt_of_lt_of_le (Metric.mem_ball.mp hgw) (min_le_right _ _)
    have h3 := dist_triangle ((qToSL2 q.1 hq.1).act z₁.1) ((qToSL2 q.1 hq.1).act w) z₂.1
    rw [dist_comm] at h1; linarith
  choose rq hrq_pos hrq using hsep
  have hne_opt : (Finset.univ : Finset (Option hfin.toFinset)).Nonempty :=
    ⟨none, Finset.mem_univ _⟩
  let fOpt : Option hfin.toFinset → ℝ := fun q => Option.elim q r₀ rq
  let r : ℝ := Finset.univ.inf' hne_opt fOpt
  have hr0 : 0 < r :=
    (Finset.lt_inf'_iff hne_opt).mpr fun q _ => by
      cases q with | none => exact hr₀ | some q => exact hrq_pos q
  have hr_le : r ≤ r₀ := Finset.inf'_le fOpt (Finset.mem_univ none)
  let U₁ : Set H2 := Subtype.val ⁻¹' Metric.ball z₁.1 r
  let U₂ : Set H2 := Subtype.val ⁻¹' Metric.ball z₂.1 r
  refine ⟨qmk '' U₁, qmk '' U₂,
    isOpenMap_qmk U₁ (Metric.isOpen_ball.preimage continuous_subtype_val),
    isOpenMap_qmk U₂ (Metric.isOpen_ball.preimage continuous_subtype_val),
    ⟨z₁, Metric.mem_ball_self hr0, rfl⟩, ⟨z₂, Metric.mem_ball_self hr0, rfl⟩,
    Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
  rcases Quotient.exact heq.symm with ⟨q, hq, hqw⟩
  have hmem : q ∈ hfin.toFinset := hfin.mem_toFinset.mpr
    ⟨hq, w₁.1, (lt_of_lt_of_le (Metric.mem_ball.mp hw₁) hr_le).le,
     by rw [hqw]; exact (lt_of_lt_of_le (Metric.mem_ball.mp hw₂) hr_le).le⟩
  have hle : r ≤ rq ⟨q, hmem⟩ :=
    show Finset.univ.inf' hne_opt fOpt ≤ fOpt (some ⟨q, hmem⟩) from
      Finset.inf'_le fOpt (Finset.mem_univ (some ⟨q, hmem⟩))
  exact hrq ⟨q, hmem⟩ hq w₁.1 (lt_of_lt_of_le (Metric.mem_ball.mp hw₁) hle)
    (by rw [hqw]; exact lt_of_lt_of_le (Metric.mem_ball.mp hw₂) hle)

instance instSecondCountableHypSurf : SecondCountableTopology HypSurf := by
  rcases TopologicalSpace.exists_countable_basis H2 with ⟨B, hBc, _, hBb⟩
  refine ⟨⟨(fun u : Set H2 => qmk '' u) '' B, hBc.image _,
    (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom⟩⟩
  · rintro _ ⟨u, hu, rfl⟩; exact isOpenMap_qmk u (hBb.isOpen hu)
  · intro p V hpV hV
    induction p using Quotient.inductionOn with | h z =>
    obtain ⟨u, huB, hzu, huV⟩ :=
      hBb.mem_nhds_iff.mp ((hV.preimage continuous_quotient_mk').mem_nhds hpV)
    exact ⟨qmk '' u, ⟨u, huB, rfl⟩, ⟨z, hzu, rfl⟩, image_subset_iff.mpr huV⟩

instance instConnectedHypSurf : ConnectedSpace HypSurf := by
  have hconv : Convex ℝ H2Set := fun z₁ hz₁ z₂ hz₂ a b ha hb hab => by
    show 0 < a * z₁ 1 + b * z₂ 1
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; subst hab; simp; exact hz₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hz₁) (mul_nonneg hb (show 0 < z₂ 1 from hz₂).le)
  have hne : H2Set.Nonempty :=
    ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1], show (0 : ℝ) < 1 by norm_num⟩
  have _ : ConnectedSpace H2 := isConnected_iff_connectedSpace.mp (hconv.isConnected hne)
  have himg : qmk '' (univ : Set H2) = univ :=
    eq_univ_of_forall fun p => Quotient.inductionOn p fun z => ⟨z, trivial, rfl⟩
  have hc : IsConnected (univ : Set HypSurf) :=
    himg ▸ isConnected_univ.image qmk continuous_quotient_mk'.continuousOn
  have hneH : Nonempty HypSurf :=
    ⟨qmk ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1], show (0 : ℝ) < 1 by norm_num⟩⟩
  exact @ConnectedSpace.mk HypSurf _ ⟨hc.isPreconnected⟩ hneH

instance instCompactHypSurf : CompactSpace HypSurf := by
  obtain ⟨R, hR0, hR⟩ := exists_gamma_frobSq_bound
  let K0 : Set (E 2) :=
    {w : E 2 | w 0 ∈ Icc (-R) R ∧ w 1 ∈ Icc (1 / R) R}
  have hK0_sub : K0 ⊆ H2Set := fun w hw => lt_of_lt_of_le (by positivity) hw.2.1
  have hK0_comp : IsCompact K0 := by
    let box : Set (Fin 2 → ℝ) :=
      Set.pi univ (Fin.cases (Icc (-R) R) (fun _ => Icc (1 / R) R))
    have hbc : IsCompact box := isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
    have himg : (WithLp.equiv 2 (Fin 2 → ℝ)).symm '' box = K0 := by
      ext w; constructor
      · rintro ⟨f, hf, rfl⟩
        exact ⟨hf 0 trivial, hf 1 trivial⟩
      · intro ⟨h0, h1⟩
        refine ⟨WithLp.equiv 2 (Fin 2 → ℝ) w, fun i _ => ?_, by simp⟩
        fin_cases i; exact h0; exact h1
    rw [← himg]
    exact hbc.image (PiLp.continuous_toLp 2 _)
  let KH : Set H2 := Subtype.val ⁻¹' K0
  have hKH_comp : IsCompact KH := by
    have : KH = (fun w : K0 => (⟨w.1, hK0_sub w.2⟩ : H2)) '' univ := by
      ext z; constructor
      · intro hz; exact ⟨⟨z.1, hz⟩, trivial, rfl⟩
      · rintro ⟨⟨w, hw⟩, _, rfl⟩; exact hw
    rw [this]
    have _ : CompactSpace K0 := isCompact_iff_compactSpace.mp hK0_comp
    exact isCompact_univ.image (Continuous.subtype_mk continuous_subtype_val _)
  refine ⟨?_⟩
  have hcov : (univ : Set HypSurf) = qmk '' KH := by
    ext p; refine ⟨fun _ => ?_, fun _ => trivial⟩
    induction p using Quotient.inductionOn with | h z =>
    let g := SL2.liftPt z.1 z.2
    obtain ⟨γ, hγ, hfrob⟩ := hR g
    let h := (qToSL2 (qConj γ) (inGamma_conj hγ).1).mul g
    have hh_eq : h = (g.inv.mul (qToSL2 γ hγ.1)).inv := by
      have hc : qToSL2 (qConj γ) (inGamma_conj hγ).1 = (qToSL2 γ hγ.1).inv := qToSL2_conj hγ.1
      dsimp [h]; rw [hc, SL2.ext_iff]; simp only [SL2.mul, SL2.inv]
      exact ⟨by ring, by ring, by ring, by ring⟩
    have hhf : h.frobSq ≤ R := by rw [hh_eq, SL2.inv_frobSq]; exact hfrob
    let ptI : E 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
    have hI_pos : (0 : ℝ) < ptI 1 := by change (0 : ℝ) < 1; norm_num
    let w : H2 := gActH2 (qConj γ) (inGamma_conj hγ) z
    have hw_eq : w.1 = h.act ptI := by
      dsimp [w, gActH2, h]
      rw [SL2.mul_act _ _ hI_pos, SL2.liftPt_act_I z.1 z.2]
    refine ⟨w, ?_, qmk_gActH2 _ _ z⟩
    show w.1 ∈ K0; rw [hw_eq]
    have hcd_pos : 0 < h.c ^ 2 + h.d ^ 2 := by
      simpa [SL2.denSq, ptI, add_comm] using h.denSq_pos hI_pos
    have hcd_le : h.c ^ 2 + h.d ^ 2 ≤ R := by
      dsimp [SL2.frobSq] at hhf; nlinarith [sq_nonneg h.a, sq_nonneg h.b]
    have hdet_cs : 1 ≤ (h.a ^ 2 + h.b ^ 2) * (h.c ^ 2 + h.d ^ 2) := by
      have : (h.a ^ 2 + h.b ^ 2) * (h.c ^ 2 + h.d ^ 2) - (h.a * h.d - h.b * h.c) ^ 2 =
          (h.a * h.c + h.b * h.d) ^ 2 := by ring
      rw [h.det] at this; nlinarith [sq_nonneg (h.a * h.c + h.b * h.d)]
    have hab_le : h.a ^ 2 + h.b ^ 2 ≤ R := by
      dsimp [SL2.frobSq] at hhf; nlinarith [sq_nonneg h.c, sq_nonneg h.d]
    have hcd_ge : 1 / R ≤ h.c ^ 2 + h.d ^ 2 := by
      rw [div_le_iff₀ hR0]
      calc (1 : ℝ) ≤ (h.a ^ 2 + h.b ^ 2) * (h.c ^ 2 + h.d ^ 2) := hdet_cs
        _ ≤ R * (h.c ^ 2 + h.d ^ 2) := mul_le_mul_of_nonneg_right hab_le hcd_pos.le
        _ = (h.c ^ 2 + h.d ^ 2) * R := mul_comm _ _
    have him : (h.act ptI) 1 = 1 / (h.c ^ 2 + h.d ^ 2) := by
      simp [SL2.act_im, SL2.denSq, ptI, add_comm]
    have hre : (h.act ptI) 0 = (h.a * h.c + h.b * h.d) / (h.c ^ 2 + h.d ^ 2) := by
      simp [SL2.act_re, SL2.denSq, ptI]; ring
    refine ⟨abs_le.mp ?_, ?_⟩
    · rw [hre, abs_div, abs_of_pos hcd_pos, div_le_iff₀ hcd_pos]
      have hcs : (h.a * h.c + h.b * h.d) ^ 2 ≤
          (h.a ^ 2 + h.b ^ 2) * (h.c ^ 2 + h.d ^ 2) := by
        nlinarith [sq_nonneg (h.a * h.d - h.b * h.c)]
      have h2 : (h.a * h.c + h.b * h.d) ^ 2 ≤ (R * (h.c ^ 2 + h.d ^ 2)) ^ 2 := by
        calc (h.a * h.c + h.b * h.d) ^ 2
            ≤ (h.a ^ 2 + h.b ^ 2) * (h.c ^ 2 + h.d ^ 2) := hcs
          _ = (h.a ^ 2 + h.b ^ 2) * (h.c ^ 2 + h.d ^ 2) - 1 + 1 := by ring
          _ ≤ (R * (h.c ^ 2 + h.d ^ 2)) ^ 2 := by
              have h1 : 1 ≤ R * (h.c ^ 2 + h.d ^ 2) := by
                rw [div_le_iff₀ hR0, mul_comm] at hcd_ge; exact hcd_ge
              have hle : (h.a ^ 2 + h.b ^ 2) * (h.c ^ 2 + h.d ^ 2) ≤
                  R * (h.c ^ 2 + h.d ^ 2) := mul_le_mul_of_nonneg_right hab_le hcd_pos.le
              nlinarith
      have := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this
    · rw [him]
      exact ⟨one_div_le_one_div_of_le hcd_pos hcd_le,
             by simpa using one_div_le_one_div_of_le (by positivity : 0 < 1 / R) hcd_ge⟩
  rw [hcov]
  exact hKH_comp.image continuous_quotient_mk'

/-- Local chart on `HypSurf` from an admissible open ball `B(z, r) ⊂ ℍ²`. -/
noncomputable def surfChart (z : E 2) (r : ℝ) (h : IsGoodBall z r) :
    OpenPartialHomeomorph HypSurf (E 2) :=
  let B : Set (E 2) := Metric.ball z r
  let inv : E 2 → HypSurf := fun w =>
    if hw : w ∈ H2Set then qmk ⟨w, hw⟩ else qmk ⟨z, h.2.1 (Metric.mem_ball_self h.1)⟩
  let toF : HypSurf → E 2 := Function.invFunOn inv B
  have hinj : InjOn inv B := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 : w₁ ∈ H2Set := h.2.1 hw₁; have h2 : w₂ ∈ H2Set := h.2.1 hw₂
    simp only [inv, dif_pos h1, dif_pos h2] at heq
    rcases Quotient.exact heq with ⟨q, hq, hqw⟩
    by_cases hq1 : q = qOne
    · subst hq1; rw [qToSL2_one, SL2.one_act h1] at hqw; exact hqw
    · exact False.elim (h.2.2 q hq hq1 w₁ hw₁ (hqw.symm ▸ hw₂))
  have hopen_img : ∀ V ⊆ B, IsOpen V → IsOpen (inv '' V) := by
    intro V hVB hVo
    have : inv '' V = qmk '' (Subtype.val ⁻¹' V) := by
      ext p; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, h.2.1 (hVB hw)⟩, hw, by simp [inv, dif_pos (h.2.1 (hVB hw))]⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨w.1, hw, by simp [inv, dif_pos w.2]⟩
    rw [this]
    exact isOpenMap_qmk _ (hVo.preimage continuous_subtype_val)
  { toFun := toF
    invFun := inv
    source := inv '' B
    target := B
    map_source' := by rintro _ ⟨w, hw, rfl⟩; exact Function.invFunOn_mem ⟨w, hw, rfl⟩
    map_target' := fun w hw => ⟨w, hw, rfl⟩
    left_inv' := by rintro _ ⟨w, hw, rfl⟩; exact Function.invFunOn_eq ⟨w, hw, rfl⟩
    right_inv' := fun w hw => hinj (Function.invFunOn_mem ⟨w, hw, rfl⟩) hw
      (Function.invFunOn_eq ⟨w, hw, rfl⟩)
    open_source := hopen_img B Subset.rfl Metric.isOpen_ball
    open_target := Metric.isOpen_ball
    continuousOn_toFun := by
      rw [continuousOn_open_iff (hopen_img B Subset.rfl Metric.isOpen_ball)]
      intro V hV
      have heq : inv '' B ∩ toF ⁻¹' V = inv '' (B ∩ V) := by
        ext p; constructor
        · rintro ⟨⟨w, hw, rfl⟩, hpV⟩
          have htw : toF (inv w) = w := hinj (Function.invFunOn_mem ⟨w, hw, rfl⟩) hw
            (Function.invFunOn_eq ⟨w, hw, rfl⟩)
          exact ⟨w, ⟨hw, htw ▸ hpV⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hwV⟩, rfl⟩
          have htw : toF (inv w) = w := hinj (Function.invFunOn_mem ⟨w, hw, rfl⟩) hw
            (Function.invFunOn_eq ⟨w, hw, rfl⟩)
          exact ⟨⟨w, hw, rfl⟩, show toF (inv w) ∈ V by rwa [htw]⟩
      rw [heq]; exact hopen_img (B ∩ V) inter_subset_left (Metric.isOpen_ball.inter hV)
    continuousOn_invFun := by
      have hcont : ContinuousOn (fun w : E 2 =>
          if hw : w ∈ H2Set then qmk ⟨w, hw⟩ else qmk ⟨z, h.2.1 (Metric.mem_ball_self h.1)⟩)
          H2Set := by
        rw [continuousOn_open_iff isOpen_H2Set]
        intro V hV
        have hpre : H2Set ∩ (fun w => if hw : w ∈ H2Set then qmk ⟨w, hw⟩
            else qmk ⟨z, h.2.1 (Metric.mem_ball_self h.1)⟩) ⁻¹' V =
            Subtype.val '' ((qmk ⁻¹' V) : Set H2) := by
          ext w; constructor
          · rintro ⟨hw, hwV⟩; simp only [mem_preimage, dif_pos hw] at hwV
            exact ⟨⟨w, hw⟩, hwV, rfl⟩
          · rintro ⟨⟨w, hw⟩, hwV, rfl⟩
            exact ⟨hw, by simp only [mem_preimage, dif_pos hw]; exact hwV⟩
        rw [hpre]
        exact isOpen_H2Set.isOpenMap_subtype_val _ (hV.preimage continuous_quotient_mk')
      exact hcont.mono h.2.1 }

lemma surfChart_inv (z : E 2) (r : ℝ) (h : IsGoodBall z r) {w : E 2}
    (hw : w ∈ Metric.ball z r) :
    (surfChart z r h).symm w = qmk ⟨w, h.2.1 hw⟩ := by
  change (if hw' : w ∈ H2Set then qmk ⟨w, hw'⟩ else _) = _
  exact dif_pos (h.2.1 hw)

lemma surfChart_mem (z : E 2) (r : ℝ) (h : IsGoodBall z r) {w : E 2}
    (hw : w ∈ Metric.ball z r) :
    qmk ⟨w, h.2.1 hw⟩ ∈ (surfChart z r h).source := by
  rw [← surfChart_inv z r h hw]; exact (surfChart z r h).map_target hw

lemma surfChart_apply (z : E 2) (r : ℝ) (h : IsGoodBall z r) {w : E 2}
    (hw : w ∈ Metric.ball z r) :
    surfChart z r h (qmk ⟨w, h.2.1 hw⟩) = w := by
  rw [← surfChart_inv z r h hw]; exact (surfChart z r h).right_inv hw

lemma surfChart_transition_contDiffOn (z₁ : E 2) (r₁ : ℝ) (h₁ : IsGoodBall z₁ r₁)
    (z₂ : E 2) (r₂ : ℝ) (h₂ : IsGoodBall z₂ r₂) :
    ContDiffOn ℝ ∞ ((surfChart z₂ r₂ h₂) ∘ (surfChart z₁ r₁ h₁).symm)
      ((surfChart z₁ r₁ h₁).target ∩
        (surfChart z₁ r₁ h₁).symm ⁻¹' (surfChart z₂ r₂ h₂).source) := by
  intro w ⟨hw₁, hw₂⟩
  have hwH : w ∈ H2Set := h₁.2.1 hw₁
  change (surfChart z₁ r₁ h₁).symm w ∈ (surfChart z₂ r₂ h₂).source at hw₂
  rw [surfChart_inv z₁ r₁ h₁ hw₁] at hw₂
  rcases hw₂ with ⟨u, hu₂, hu_eq⟩
  change (surfChart z₂ r₂ h₂).symm u = qmk ⟨w, hwH⟩ at hu_eq
  rw [surfChart_inv z₂ r₂ h₂ hu₂] at hu_eq
  rcases Quotient.exact hu_eq.symm with ⟨q, hq, hqw⟩
  let g := qToSL2 q hq.1
  have hgw : g.act w ∈ Metric.ball z₂ r₂ := hqw.symm ▸ hu₂
  have hcont : ContinuousAt g.act w :=
    (g.act_contDiffOn.continuousOn w hwH).continuousAt (isOpen_H2Set.mem_nhds hwH)
  have hnhds : Metric.ball z₁ r₁ ∩ g.act ⁻¹' Metric.ball z₂ r₂ ∈ 𝓝 w :=
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds hw₁)
      (hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hgw))
  have hcd : ContDiffAt ℝ ∞ g.act w :=
    (g.act_contDiffOn w hwH).contDiffAt (isOpen_H2Set.mem_nhds hwH)
  refine (hcd.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hnhds] with v ⟨hv₁, hv₂⟩
  have hvH : v ∈ H2Set := h₁.2.1 hv₁
  show surfChart z₂ r₂ h₂ ((surfChart z₁ r₁ h₁).symm v) = g.act v
  rw [surfChart_inv z₁ r₁ h₁ hv₁]
  have hqeq : qmk ⟨v, hvH⟩ = qmk ⟨g.act v, g.act_pos hvH⟩ :=
    (qmk_gActH2 q hq ⟨v, hvH⟩).symm
  rw [hqeq, surfChart_apply z₂ r₂ h₂ hv₂]

noncomputable def defaultRad (p : HypSurf) : ℝ :=
  (exists_goodBall (Quotient.out p)).choose

lemma defaultRad_spec (p : HypSurf) : IsGoodBall (Quotient.out p).1 (defaultRad p) :=
  (exists_goodBall (Quotient.out p)).choose_spec

noncomputable instance instChartedHypSurf : ChartedSpace (E 2) HypSurf where
  atlas := {e | ∃ (z : E 2) (r : ℝ) (h : IsGoodBall z r), e = surfChart z r h}
  chartAt p := surfChart (Quotient.out p).1 (defaultRad p) (defaultRad_spec p)
  mem_chart_source p := by
    have hp : qmk (Quotient.out p) = p := Quotient.out_eq p
    have hm := surfChart_mem (Quotient.out p).1 (defaultRad p) (defaultRad_spec p)
      (Metric.mem_ball_self (defaultRad_spec p).1)
    convert hm using 1; exact hp.symm
  chart_mem_atlas p := ⟨_, _, _, rfl⟩

instance instIsManifoldHypSurf : IsManifold (𝓡 2) ∞ HypSurf where
  compatible := by
    rintro _ _ ⟨z₁, r₁, h₁, rfl⟩ ⟨z₂, r₂, h₂, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    exact ⟨by simpa [contDiffPregroupoid, Function.comp_def] using
                surfChart_transition_contDiffOn z₁ r₁ h₁ z₂ r₂ h₂,
           by simpa [contDiffPregroupoid, Function.comp_def] using
                surfChart_transition_contDiffOn z₂ r₂ h₂ z₁ r₁ h₁⟩

lemma surfChart_mem_maximalAtlas (z : E 2) (r : ℝ) (h : IsGoodBall z r) :
    surfChart z r h ∈ IsManifold.maximalAtlas (𝓡 2) ∞ HypSurf :=
  IsManifold.subset_maximalAtlas ⟨z, r, h, rfl⟩

/-- Extension of `qmk` to `E 2` (smooth on `H2Set`). -/
noncomputable def qmkE (z : E 2) : HypSurf :=
  if hz : z ∈ H2Set then qmk ⟨z, hz⟩
  else qmk ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1], show (0 : ℝ) < 1 by norm_num⟩

lemma qmkE_of_mem {z : E 2} (hz : z ∈ H2Set) : qmkE z = qmk ⟨z, hz⟩ := dif_pos hz

lemma qmkE_contMDiffAt {z : E 2} (hz : z ∈ H2Set) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ qmkE z := by
  obtain ⟨r, hr⟩ := exists_goodBall ⟨z, hz⟩
  let e := surfChart z r hr
  have hsymm : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e.symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (surfChart_mem_maximalAtlas z r hr)
      (Metric.mem_ball_self hr.1)
  refine hsymm.congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr.1)] with w hw
  rw [qmkE_of_mem (hr.2.1 hw), surfChart_inv z r hr hw]

lemma qmkE_act (q : QuatZ) (hq : inGamma q) {z : E 2} (hz : z ∈ H2Set) :
    qmkE ((qToSL2 q hq.1).act z) = qmkE z := by
  rw [qmkE_of_mem ((qToSL2 q hq.1).act_pos hz), qmkE_of_mem hz]
  exact qmk_gActH2 q hq ⟨z, hz⟩
/-! ### Part 4: Hyperbolic metric, Levi-Civita connection, and bumpiness of `HypSurf` -/

/-- Differential of the covering projection `qmkE : ℍ² → HypSurf`. -/
noncomputable def dproj (z : E 2) : E 2 →L[ℝ] TangentSpace (𝓡 2) (qmkE z) :=
  mfderiv (𝓡 2) (𝓡 2) qmkE z

/-- Inverse of `dproj z` for `z ∈ H2Set`, via any admissible chart centered at `z`. -/
noncomputable def dprojInv (z : E 2) : TangentSpace (𝓡 2) (qmkE z) →L[ℝ] E 2 :=
  if hz : z ∈ H2Set then
    let r := (exists_goodBall ⟨z, hz⟩).choose
    let hr := (exists_goodBall ⟨z, hz⟩).choose_spec
    mfderiv (𝓡 2) (𝓡 2) (surfChart z r hr) (qmkE z)
  else 0

lemma dprojInv_comp_dproj {z : E 2} (hz : z ∈ H2Set) :
    (dprojInv z).comp (dproj z) = ContinuousLinearMap.id ℝ (E 2) := by
  have hd : dprojInv z = mfderiv (𝓡 2) (𝓡 2)
      (surfChart z (exists_goodBall ⟨z, hz⟩).choose (exists_goodBall ⟨z, hz⟩).choose_spec)
      (qmkE z) := dif_pos hz
  have hmem : qmkE z ∈ (surfChart z (exists_goodBall ⟨z, hz⟩).choose
      (exists_goodBall ⟨z, hz⟩).choose_spec).source := by
    rw [qmkE_of_mem hz]
    exact surfChart_mem z _ (exists_goodBall ⟨z, hz⟩).choose_spec
      (Metric.mem_ball_self (exists_goodBall ⟨z, hz⟩).choose_spec.1)
  have hch := contMDiffAt_of_mem_maximalAtlas
    (surfChart_mem_maximalAtlas z _ (exists_goodBall ⟨z, hz⟩).choose_spec) hmem
  have hcomp := mfderiv_comp z (hch.mdifferentiableAt (by simp))
    ((qmkE_contMDiffAt hz).mdifferentiableAt (by simp))
  have hev : (surfChart z (exists_goodBall ⟨z, hz⟩).choose
      (exists_goodBall ⟨z, hz⟩).choose_spec) ∘ qmkE =ᶠ[𝓝 z] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (exists_goodBall ⟨z, hz⟩).choose_spec.1)] with w hw
    show surfChart z _ _ (qmkE w) = w
    rw [qmkE_of_mem ((exists_goodBall ⟨z, hz⟩).choose_spec.2.1 hw), surfChart_apply z _ _ hw]
  rw [hev.mfderiv_eq, mfderiv_id] at hcomp
  rw [hd]; exact hcomp.symm

lemma dproj_comp_dprojInv {z : E 2} (hz : z ∈ H2Set) :
    (dproj z).comp (dprojInv z) = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) (qmkE z)) := by
  have hd : dprojInv z = mfderiv (𝓡 2) (𝓡 2)
      (surfChart z (exists_goodBall ⟨z, hz⟩).choose (exists_goodBall ⟨z, hz⟩).choose_spec)
      (qmkE z) := dif_pos hz
  rw [hd, dproj]
  set r := (exists_goodBall ⟨z, hz⟩).choose
  set hr := (exists_goodBall ⟨z, hz⟩).choose_spec
  let e := surfChart z r hr
  have hmem : qmkE z ∈ e.source := by
    rw [qmkE_of_mem hz]; exact surfChart_mem z r hr (Metric.mem_ball_self hr.1)
  have hch : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e (qmkE z) :=
    contMDiffAt_of_mem_maximalAtlas (surfChart_mem_maximalAtlas z r hr) hmem
  have hez : e (qmkE z) = z := by
    rw [qmkE_of_mem hz]; exact surfChart_apply z r hr (Metric.mem_ball_self hr.1)
  have hq' : MDifferentiableAt (𝓡 2) (𝓡 2) qmkE (e (qmkE z)) :=
    hez.symm ▸ (qmkE_contMDiffAt hz).mdifferentiableAt (by simp)
  have hev : qmkE ∘ e =ᶠ[𝓝 (qmkE z)] id := by
    filter_upwards [e.open_source.mem_nhds hmem] with p hp
    show qmkE (e p) = p
    have hpt : e p ∈ Metric.ball z r := e.map_source hp
    rw [qmkE_of_mem (hr.2.1 hpt), ← surfChart_inv z r hr hpt, e.left_inv hp]
  have hcomp := mfderiv_comp (qmkE z) hq' (hch.mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq, mfderiv_id] at hcomp
  ext u
  change mfderiv (𝓡 2) (𝓡 2) qmkE z (mfderiv (𝓡 2) (𝓡 2) e (qmkE z) u) = u
  have := DFunLike.congr_fun hcomp.symm u
  rw [hez] at this; exact this

@[local simp] lemma dprojInv_dproj {z : E 2} (hz : z ∈ H2Set) (u : E 2) :
    dprojInv z (dproj z u) = u :=
  DFunLike.congr_fun (dprojInv_comp_dproj hz) u

@[local simp] lemma dproj_dprojInv {z : E 2} (hz : z ∈ H2Set)
    (v : TangentSpace (𝓡 2) (qmkE z)) :
    dproj z (dprojInv z v) = v :=
  DFunLike.congr_fun (dproj_comp_dprojInv hz) v

/-- At `z = (Quotient.out p).1`, in the default chart `chartAt (E 2) p`, `dproj z` is the identity
on `E 2`. -/
lemma dproj_out_eq (p : HypSurf) (u : E 2) :
    (dproj (Quotient.out p).1 u : E 2) = u := by
  let z := Quotient.out p
  have hp : qmkE z.1 = p := by rw [qmkE_of_mem z.2]; exact Quotient.out_eq p
  have hmd : MDifferentiableAt (𝓡 2) (𝓡 2) qmkE z.1 :=
    (qmkE_contMDiffAt z.2).mdifferentiableAt (by simp)
  have hev : (extChartAt (𝓡 2) (qmkE z.1) ∘ qmkE) =ᶠ[𝓝 z.1] id := by
    rw [hp]
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (defaultRad_spec p).1)] with w hw
    show surfChart z.1 (defaultRad p) (defaultRad_spec p) (qmkE w) = w
    rw [qmkE_of_mem ((defaultRad_spec p).2.1 hw), surfChart_apply _ _ _ hw]
  have hf : fderivWithin ℝ (writtenInExtChartAt (𝓡 2) (𝓡 2) z.1 qmkE)
      (range (𝓡 2)) (extChartAt (𝓡 2) z.1 z.1) = ContinuousLinearMap.id ℝ (E 2) := by
    simp only [writtenInExtChartAt, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      Function.comp_id, id_eq]
    rw [hev.fderiv_eq, fderiv_id]
  have hmf : mfderiv (𝓡 2) (𝓡 2) qmkE z.1 = ContinuousLinearMap.id ℝ (E 2) := by
    simp only [mfderiv, hmd, ↓reduceIte]; exact hf
  exact DFunLike.congr_fun hmf u

lemma cast_tangent_E2 {p₁ p₂ : HypSurf} (h : p₁ = p₂)
    (v : TangentSpace (𝓡 2) p₁) (w : TangentSpace (𝓡 2) p₂)
    (heq : (v : E 2) = (w : E 2)) : h ▸ v = w := by
  cases h; exact heq

lemma cast_tangent_E2_val {p₁ p₂ : HypSurf} (h : p₁ = p₂)
    (v : TangentSpace (𝓡 2) p₁) : ((h ▸ v : TangentSpace (𝓡 2) p₂) : E 2) = (v : E 2) := by
  cases h; rfl

/-- Change of tangent coordinates under deck transformations `q ∈ Γ(3)`. -/
lemma dproj_act_eq (q : QuatZ) (hq : inGamma q) {z : E 2} (hz : z ∈ H2Set) (u : E 2) :
    (qmkE_act q hq hz) ▸ dproj ((qToSL2 q hq.1).act z) ((qToSL2 q hq.1).dact z u) =
      dproj z u := by
  let g := qToSL2 q hq.1
  have hgz : g.act z ∈ H2Set := g.act_pos hz
  have hev : qmkE ∘ g.act =ᶠ[𝓝 z] qmkE := by
    filter_upwards [isOpen_H2Set.mem_nhds hz] with w hw
    exact qmkE_act q hq hw
  have hact_md : MDifferentiableAt (𝓡 2) (𝓡 2) g.act z :=
    (g.hasFDerivAt_act hz).hasMFDerivAt.mdifferentiableAt
  have hact_mf : mfderiv (𝓡 2) (𝓡 2) g.act z = g.dact z :=
    (g.hasFDerivAt_act hz).hasMFDerivAt.mfderiv
  have hcomp : mfderiv (𝓡 2) (𝓡 2) (qmkE ∘ g.act) z =
      (mfderiv (𝓡 2) (𝓡 2) qmkE (g.act z)).comp (mfderiv (𝓡 2) (𝓡 2) g.act z) :=
    mfderiv_comp z ((qmkE_contMDiffAt hgz).mdifferentiableAt (by simp)) hact_md
  have h1 : mfderiv (𝓡 2) (𝓡 2) qmkE (g.act z) (mfderiv (𝓡 2) (𝓡 2) g.act z u) =
      mfderiv (𝓡 2) (𝓡 2) qmkE z u := DFunLike.congr_fun (hcomp.symm.trans hev.mfderiv_eq) u
  rw [hact_mf] at h1
  exact cast_tangent_E2 (qmkE_act q hq hz) _ _ h1

/-- In any chart `e = surfChart z₀ r₀ hr₀`, `dproj w u` has underlying `E 2` coordinate
`(q.dact w) u` where `q ∈ Γ(3)` maps `w` to `Quotient.out (qmkE w)`. -/
lemma dprojInv_act (q : QuatZ) (hq : inGamma q) {z : E 2} (hz : z ∈ H2Set)
    (v : TangentSpace (𝓡 2) (qmkE z)) :
    dprojInv ((qToSL2 q hq.1).act z) ((qmkE_act q hq hz).symm ▸ v) =
      (qToSL2 q hq.1).dact z (dprojInv z v) := by
  set u := dprojInv z v
  have hv : v = dproj z u := (dproj_dprojInv hz v).symm
  have hgz : (qToSL2 q hq.1).act z ∈ H2Set := (qToSL2 q hq.1).act_pos hz
  have h2 : (qmkE_act q hq hz).symm ▸ v =
      dproj ((qToSL2 q hq.1).act z) ((qToSL2 q hq.1).dact z u) := by
    apply cast_tangent_E2
    have h1 := congrArg (fun x : TangentSpace (𝓡 2) (qmkE z) => (x : E 2)) (dproj_act_eq q hq hz u)
    rw [cast_tangent_E2_val] at h1
    exact (hv ▸ h1).symm
  rw [h2, dprojInv_dproj hgz]

/-- Smooth characterization of vector fields on `HypSurf` via their `ℍ²`-lifts. -/
noncomputable def liftVF (V : (p : HypSurf) → TangentSpace (𝓡 2) p) (z : E 2) : E 2 :=
  dprojInv z (V (qmkE z))

lemma isSmoothVectorField_HypSurf_iff (V : (p : HypSurf) → TangentSpace (𝓡 2) p) :
    IsSmoothVectorField (𝓡 2) V ↔ ContDiffOn ℝ ∞ (liftVF V) H2Set := by
  have hlocal : ∀ z ∈ H2Set, ∀ᶠ w in 𝓝 z,
      let p₀ := qmkE z
      let z₀ := (Quotient.out p₀).1
      let r₀ := defaultRad p₀
      let hr₀ := defaultRad_spec p₀
      ∃ (q : QuatZ) (hq : inGamma q),
        (qToSL2 q hq.1).act z ∈ Metric.ball z₀ r₀ ∧
        ∀ w', w' ∈ H2Set → (qToSL2 q hq.1).act w' ∈ Metric.ball z₀ r₀ →
          liftVF V w' = ((qToSL2 (qConj q) (inGamma_conj hq).1).dact ((qToSL2 q hq.1).act w'))
            (fderivWithin ℝ (surfChart z₀ r₀ hr₀ ∘ (chartAt (E 2) (qmkE w')).symm)
              univ (chartAt (E 2) (qmkE w') (qmkE w')) (V (qmkE w'))) := by
    intro z hz
    let p₀ := qmkE z
    let z₀ := Quotient.out p₀
    let r₀ := defaultRad p₀
    let hr₀ := defaultRad_spec p₀
    have heq0 : qmk ⟨z, hz⟩ = qmk z₀ := by
      have : qmkE z = p₀ := rfl
      rw [qmkE_of_mem hz] at this
      exact this.trans (Quotient.out_eq p₀).symm
    rcases Quotient.exact heq0 with ⟨q, hq, hqz⟩
    have hgz_ball : (qToSL2 q hq.1).act z ∈ Metric.ball z₀.1 r₀ := by
      rw [hqz]; exact Metric.mem_ball_self hr₀.1
    refine Filter.Eventually.of_forall fun _ => ⟨q, hq, hgz_ball, ?_⟩
    intro w' hw' hgw'
    let g := qToSL2 q hq.1
    let ginv := qToSL2 (qConj q) (inGamma_conj hq).1
    have hginv_eq : ginv = g.inv := qToSL2_conj hq.1
    let u := g.act w'
    have huH : u ∈ H2Set := g.act_pos hw'
    have hginv_u : ginv.act u = w' := by
      dsimp [u]; rw [hginv_eq, ← SL2.mul_act _ _ hw', SL2.inv_mul, SL2.one_act hw']
    have hstep1 : liftVF V w' = ginv.dact u (liftVF V u) := by
      have hda := dprojInv_act (qConj q) (inGamma_conj hq) huH (V (qmkE u))
      have heq_p : qmkE (ginv.act u) = qmkE u := qmkE_act (qConj q) (inGamma_conj hq) huH
      have hcast_V : heq_p.symm ▸ V (qmkE u) = V (qmkE (ginv.act u)) := by
        have hgen : ∀ (a b : HypSurf) (hab : a = b), hab ▸ V a = V b := by rintro _ _ rfl; rfl
        exact hgen _ _ heq_p.symm
      rw [hcast_V] at hda
      change dprojInv w' (V (qmkE w')) = ginv.dact u (dprojInv u (V (qmkE u)))
      rw [← hginv_u]; exact hda
    rw [hstep1]; congr 1
    let e₀ := surfChart z₀.1 r₀ hr₀
    have hmem0 : qmkE u ∈ e₀.source := by
      rw [qmkE_of_mem huH]; exact surfChart_mem z₀.1 r₀ hr₀ hgw'
    have he0_md : MDifferentiableAt (𝓡 2) (𝓡 2) e₀ (qmkE u) :=
      (contMDiffAt_of_mem_maximalAtlas (surfChart_mem_maximalAtlas z₀.1 r₀ hr₀)
        hmem0).mdifferentiableAt (by simp)
    have he₀_id : mfderiv (𝓡 2) (𝓡 2) e₀ (qmkE u) = dprojInv u := by
      have hev : e₀ ∘ qmkE =ᶠ[𝓝 u] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hgw'] with v hv
        show e₀ (qmkE v) = v
        rw [qmkE_of_mem (hr₀.2.1 hv), surfChart_apply z₀.1 r₀ hr₀ hv]
      have hc : (mfderiv (𝓡 2) (𝓡 2) e₀ (qmkE u)).comp (dproj u) =
          ContinuousLinearMap.id ℝ (E 2) := by
        have hcomp := mfderiv_comp u he0_md ((qmkE_contMDiffAt huH).mdifferentiableAt (by simp))
        rw [hev.mfderiv_eq, mfderiv_id] at hcomp
        exact hcomp.symm
      refine ContinuousLinearMap.ext fun x => ?_
      have h1 : dproj u (dprojInv u x) = x := dproj_dprojInv huH x
      have h2 := DFunLike.congr_fun hc (dprojInv u x)
      change mfderiv (𝓡 2) (𝓡 2) e₀ (qmkE u) (dproj u (dprojInv u x)) = dprojInv u x at h2
      rwa [h1] at h2
    have hpeq : qmkE u = qmkE w' := qmkE_act q hq hw'
    change dprojInv u (V (qmkE u)) = _
    rw [← he₀_id]
    have hmf : (mfderiv (𝓡 2) (𝓡 2) e₀ (qmkE u) : E 2 →L[ℝ] E 2) =
        fderivWithin ℝ (e₀ ∘ (chartAt (E 2) (qmkE u)).symm) univ
          (chartAt (E 2) (qmkE u) (qmkE u)) := by
      simp only [mfderiv, he0_md, ↓reduceIte]
      change fderivWithin ℝ _ (range (id : E 2 → E 2)) _ = _
      rw [Set.range_id]; rfl
    change (mfderiv (𝓡 2) (𝓡 2) e₀ (qmkE u) : E 2 →L[ℝ] E 2) (V (qmkE u)) = _
    rw [hmf]
    generalize qmkE u = a at hpeq; cases hpeq; rfl
  constructor
  · intro hV z hz
    obtain ⟨q, hq, hgz, hform⟩ := (hlocal z hz).self_of_nhds
    let p₀ := qmkE z
    let z₀ := (Quotient.out p₀).1
    let r₀ := defaultRad p₀
    let hr₀ := defaultRad_spec p₀
    let g := qToSL2 q hq.1
    let ginv := qToSL2 (qConj q) (inGamma_conj hq).1
    have hg_cd : ContDiffAt ℝ ∞ g.act z :=
      (g.act_contDiffOn z hz).contDiffAt (isOpen_H2Set.mem_nhds hz)
    have hsymm_z : (chartAt (E 2) p₀).symm (g.act z) = p₀ := by
      show (surfChart z₀ r₀ hr₀).symm (g.act z) = qmkE z
      rw [surfChart_inv z₀ r₀ hr₀ hgz, ← qmkE_of_mem (g.act_pos hz), qmkE_act q hq hz]
    let trivF : HypSurf → E 2 := fun p =>
      (trivializationAt (E 2) (TangentSpace (𝓡 2)) p₀ (Bundle.TotalSpace.mk' (E 2) p (V p))).2
    have hsec_md : ContMDiffAt (𝓡 2) 𝓘(ℝ, E 2) ∞ trivF ((chartAt (E 2) p₀).symm (g.act z)) := by
      rw [hsymm_z]; exact (contMDiffAt_section p₀).mp (hV p₀)
    have hsymm_md : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt (E 2) p₀).symm (g.act z) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p₀) hgz
    have hcd_sec : ContDiffAt ℝ ∞ (trivF ∘ (chartAt (E 2) p₀).symm) (g.act z) :=
      (hsec_md.comp (g.act z) hsymm_md).contDiffAt
    have hsec_comp : ContDiffAt ℝ ∞
        (fun w : E 2 =>
          fderivWithin ℝ (surfChart z₀ r₀ hr₀ ∘ (chartAt (E 2) (qmkE w)).symm)
            univ (chartAt (E 2) (qmkE w) (qmkE w)) (V (qmkE w))) z := by
      refine (hcd_sec.comp z hg_cd).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_H2Set.mem_nhds hz,
        hg_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hgz)] with w hwH hgw
      have hsymm : (chartAt (E 2) p₀).symm (g.act w) = qmkE w := by
        show (surfChart z₀ r₀ hr₀).symm (g.act w) = qmkE w
        rw [surfChart_inv z₀ r₀ hr₀ hgw, ← qmkE_of_mem (g.act_pos hwH), qmkE_act q hq hwH]
      have hmemw : qmkE w ∈ (chartAt (E 2) p₀).source := by
        rw [← hsymm]; exact (chartAt (E 2) p₀).map_target hgw
      show _ = trivF ((chartAt (E 2) p₀).symm (g.act w))
      rw [hsymm]
      change _ = tangentCoordChange (𝓡 2) (qmkE w) p₀ (qmkE w) (V (qmkE w))
      simp [tangentCoordChange, modelWithCornersSelf_coe, Set.range_id, Function.comp_def]; rfl
    have hdact_cd : ∀ (m : SL2) (f s : E 2 → E 2),
        ContDiffAt ℝ ∞ f z → f z ∈ H2Set → ContDiffAt ℝ ∞ s z →
        ContDiffAt ℝ ∞ (fun w => m.dact (f w) (s w)) z := by
      intro m f s hf hfz hs
      have hf0 : ContDiffAt ℝ ∞ (fun w => f w 0) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp z hf
      have hf1 : ContDiffAt ℝ ∞ (fun w => f w 1) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z hf
      have hs0 : ContDiffAt ℝ ∞ (fun w => s w 0) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp z hs
      have hs1 : ContDiffAt ℝ ∞ (fun w => s w 1) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z hs
      have hp : ContDiffAt ℝ ∞ (fun w => m.c * f w 0 + m.d) z :=
        (contDiffAt_const.mul hf0).add contDiffAt_const
      have hq' : ContDiffAt ℝ ∞ (fun w => m.c * f w 1) z := contDiffAt_const.mul hf1
      have hD : ContDiffAt ℝ ∞ (fun w => (m.denSq (f w)) ^ 2) z :=
        ((hp.pow 2).add (hq'.pow 2)).pow 2
      have hDne : (m.denSq (f z)) ^ 2 ≠ 0 := pow_ne_zero 2 (m.denSq_pos hfz).ne'
      have hal := ((hp.pow 2).sub (hq'.pow 2)).div hD hDne
      have hbe := ((contDiffAt_const (c := (2 : ℝ)).mul hp).mul hq').neg.div hD hDne
      rw [contDiffAt_piLp]
      intro i; fin_cases i
      · exact (hal.mul hs0).sub (hbe.mul hs1)
      · exact (hbe.mul hs0).add (hal.mul hs1)
    have htot := hdact_cd ginv g.act _ hg_cd (g.act_pos hz) hsec_comp
    refine (htot.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [isOpen_H2Set.mem_nhds hz,
      hg_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hgz)] with w hwH hgw
    exact hform w hwH hgw
  · intro hcd p
    let z₀ := (Quotient.out p).1
    let r₀ := defaultRad p
    let hr₀ := defaultRad_spec p
    have hz₀ : z₀ ∈ H2Set := (Quotient.out p).2
    let e₀ := surfChart z₀ r₀ hr₀
    rw [contMDiffAt_section]
    have hcd0 : ContDiffAt ℝ ∞ (liftVF V) z₀ :=
      (hcd z₀ hz₀).contDiffAt (isOpen_H2Set.mem_nhds hz₀)
    have he0_md : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e₀ p :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ p)
    have hep : e₀ p = z₀ := by
      have hp : p = qmk ⟨z₀, hz₀⟩ := (Quotient.out_eq p).symm
      conv_lhs => rw [hp]
      exact surfChart_apply z₀ r₀ hr₀ (Metric.mem_ball_self hr₀.1)
    have hcomp : ContMDiffAt (𝓡 2) 𝓘(ℝ, E 2) ∞ (liftVF V ∘ e₀) p :=
      (show ContDiffAt ℝ ∞ (liftVF V) (e₀ p) from hep.symm ▸ hcd0).contMDiffAt.comp p he0_md
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [e₀.open_source.mem_nhds (mem_chart_source _ p)] with p' hp'
    have hw : e₀ p' ∈ Metric.ball z₀ r₀ := e₀.map_source hp'
    have hwH : e₀ p' ∈ H2Set := hr₀.2.1 hw
    have hp'_eq : qmkE (e₀ p') = p' := by
      rw [qmkE_of_mem hwH, ← surfChart_inv z₀ r₀ hr₀ hw, e₀.left_inv hp']
    have he0_at : MDifferentiableAt (𝓡 2) (𝓡 2) e₀ (qmkE (e₀ p')) := by
      rw [hp'_eq]
      exact (contMDiffAt_of_mem_maximalAtlas (I := 𝓡 2) (n := ∞)
        (IsManifold.chart_mem_maximalAtlas p) hp').mdifferentiableAt (by simp)
    have hev : e₀ ∘ qmkE =ᶠ[𝓝 (e₀ p')] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with v hv
      show e₀ (qmkE v) = v
      rw [qmkE_of_mem (hr₀.2.1 hv), surfChart_apply z₀ r₀ hr₀ hv]
    have hdinv : dprojInv (e₀ p') = mfderiv (𝓡 2) (𝓡 2) e₀ (qmkE (e₀ p')) := by
      have hc := mfderiv_comp (e₀ p') he0_at ((qmkE_contMDiffAt hwH).mdifferentiableAt (by simp))
      rw [hev.mfderiv_eq, mfderiv_id] at hc
      refine ContinuousLinearMap.ext fun x => ?_
      have h1 := DFunLike.congr_fun hc.symm (dprojInv (e₀ p') x)
      change mfderiv (𝓡 2) (𝓡 2) e₀ (qmkE (e₀ p')) (dproj (e₀ p') (dprojInv (e₀ p') x)) =
        dprojInv (e₀ p') x at h1
      rw [dproj_dprojInv hwH] at h1; exact h1.symm
    have hmf : (mfderiv (𝓡 2) (𝓡 2) e₀ (qmkE (e₀ p')) : E 2 →L[ℝ] E 2) =
        fderivWithin ℝ (e₀ ∘ (chartAt (E 2) (qmkE (e₀ p'))).symm) univ
          (chartAt (E 2) (qmkE (e₀ p')) (qmkE (e₀ p'))) := by
      simp only [mfderiv, he0_at, ↓reduceIte]
      change fderivWithin ℝ _ (range (id : E 2 → E 2)) _ = _
      rw [Set.range_id]; rfl
    show _ = dprojInv (e₀ p') (V (qmkE (e₀ p')))
    rw [hdinv]
    change tangentCoordChange (𝓡 2) p' p p' (V p') =
      (mfderiv (𝓡 2) (𝓡 2) e₀ (qmkE (e₀ p')) : E 2 →L[ℝ] E 2) (V (qmkE (e₀ p')))
    have hmf' : (mfderiv (𝓡 2) (𝓡 2) e₀ (qmkE (e₀ p')) : E 2 →L[ℝ] E 2) (V (qmkE (e₀ p'))) =
        fderivWithin ℝ (e₀ ∘ (chartAt (E 2) p').symm) univ (chartAt (E 2) p' p') (V p') := by
      rw [hmf]
      have hsub : ∀ (a : HypSurf), a = p' →
          fderivWithin ℝ (e₀ ∘ (chartAt (E 2) a).symm) univ (chartAt (E 2) a a) (V a : E 2) =
          fderivWithin ℝ (e₀ ∘ (chartAt (E 2) p').symm) univ (chartAt (E 2) p' p') (V p' : E 2) := by
        rintro _ rfl; rfl
      exact hsub _ hp'_eq
    rw [hmf']
    simp [tangentCoordChange, modelWithCornersSelf_coe, Set.range_id, Function.comp_def]; rfl

lemma liftVF_act (V : (p : HypSurf) → TangentSpace (𝓡 2) p) (q : QuatZ) (hq : inGamma q)
    {z : E 2} (hz : z ∈ H2Set) :
    liftVF V ((qToSL2 q hq.1).act z) = (qToSL2 q hq.1).dact z (liftVF V z) := by
  have hda := dprojInv_act q hq hz (V (qmkE z))
  have heq := qmkE_act q hq hz
  have hcast : heq.symm ▸ V (qmkE z) = V (qmkE ((qToSL2 q hq.1).act z)) :=
    cast_tangent_E2 heq.symm _ _ (by generalize qmkE ((qToSL2 q hq.1).act z) = a at heq; cases heq; rfl)
  rw [hcast] at hda; exact hda

@[local simp] lemma liftVF_out (V : (p : HypSurf) → TangentSpace (𝓡 2) p) (p : HypSurf) :
    liftVF V (Quotient.out p).1 = (V p : E 2) := by
  let z := Quotient.out p
  have hp : qmkE z.1 = p := by rw [qmkE_of_mem z.2]; exact Quotient.out_eq p
  have h1 : (dproj z.1 (liftVF V z.1) : E 2) = (V (qmkE z.1) : E 2) :=
    congrArg (fun x : TangentSpace (𝓡 2) (qmkE z.1) => (x : E 2)) (dproj_dprojInv z.2 (V (qmkE z.1)))
  rw [dproj_out_eq p] at h1
  rw [h1]; generalize qmkE z.1 = a at hp; cases hp; rfl

/-- Poincaré upper-half-plane inner product `(u₀ v₀ + u₁ v₁) / y²`. -/
noncomputable def h2Inner (z u v : E 2) : ℝ :=
  (u 0 * v 0 + u 1 * v 1) / (z 1) ^ 2

noncomputable def h2InnerCLM (z : E 2) : E 2 →L[ℝ] E 2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => LinearMap.toContinuousLinearMap
        { toFun := fun v => h2Inner z u v
          map_add' := fun v₁ v₂ => by simp [h2Inner]; ring
          map_smul' := fun r v => by simp [h2Inner]; ring }
      map_add' := fun u₁ u₂ => by ext v; simp [h2Inner]; ring
      map_smul' := fun r u => by ext v; simp [h2Inner]; ring }

@[local simp] lemma h2InnerCLM_apply (z u v : E 2) : h2InnerCLM z u v = h2Inner z u v := rfl

lemma h2Inner_dact (g : SL2) {z : E 2} (hz : z ∈ H2Set) (u v : E 2) :
    h2Inner (g.act z) (g.dact z u) (g.dact z v) = h2Inner z u v :=
  g.dact_isometry hz u v

/-- Hyperbolic Riemannian metric on `HypSurf = Γ(3) \ ℍ²`. -/
noncomputable def hypMetric : RiemannianMetric (𝓡 2) HypSurf where
  inner p := h2InnerCLM (Quotient.out p).1
  symm p u v := by change h2Inner _ u v = h2Inner _ v u; simp [h2Inner, mul_comm]
  pos p u hu := by
    have hy : 0 < (Quotient.out p).1 1 := (Quotient.out p).2
    let uE : E 2 := u
    have hne : uE 0 ≠ 0 ∨ uE 1 ≠ 0 := by
      by_contra h; push Not at h
      apply hu; show (uE : E 2) = 0; ext i; fin_cases i; exact h.1; exact h.2
    have hnum : 0 < uE 0 * uE 0 + uE 1 * uE 1 := by
      rcases hne with h | h
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)
    exact div_pos hnum (sq_pos_of_pos hy)
  smooth V W hV hW := by
    have hVc := (isSmoothVectorField_HypSurf_iff V).mp hV
    have hWc := (isSmoothVectorField_HypSurf_iff W).mp hW
    have hfn_eq : ∀ z ∈ H2Set,
        h2InnerCLM (Quotient.out (qmkE z)).1 (V (qmkE z)) (W (qmkE z)) =
          h2Inner z (liftVF V z) (liftVF W z) := by
      intro z hz
      set p := qmkE z
      have heq : qmk ⟨z, hz⟩ = qmk (Quotient.out p) := by
        have : qmkE z = p := rfl
        rw [qmkE_of_mem hz] at this
        exact this.trans (Quotient.out_eq p).symm
      rcases Quotient.exact heq with ⟨q, hq, hqz⟩
      have h1 := liftVF_act V q hq hz
      have h2 := liftVF_act W q hq hz
      rw [hqz, liftVF_out V p] at h1
      rw [hqz, liftVF_out W p] at h2
      change h2Inner (Quotient.out p).1 (V p : E 2) (W p : E 2) = _
      rw [h1, h2, ← hqz, h2Inner_dact _ hz]
    intro p
    let z₀ := (Quotient.out p).1
    have hz₀ : z₀ ∈ H2Set := (Quotient.out p).2
    let e₀ := chartAt (E 2) p
    have hep : e₀ p = z₀ := by
      have hp : p = qmk ⟨z₀, hz₀⟩ := (Quotient.out_eq p).symm
      conv_lhs => rw [hp]
      exact surfChart_apply z₀ (defaultRad p) (defaultRad_spec p)
        (Metric.mem_ball_self (defaultRad_spec p).1)
    have hcd : ContDiffAt ℝ ∞ (fun z : E 2 => h2Inner z (liftVF V z) (liftVF W z)) z₀ := by
      have hv := (hVc z₀ hz₀).contDiffAt (isOpen_H2Set.mem_nhds hz₀)
      have hw := (hWc z₀ hz₀).contDiffAt (isOpen_H2Set.mem_nhds hz₀)
      have pr0 : ContDiff ℝ ∞ (fun x : E 2 => x 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      have pr1 : ContDiff ℝ ∞ (fun x : E 2 => x 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      exact (((pr0.contDiffAt.comp z₀ hv).mul (pr0.contDiffAt.comp z₀ hw)).add
        ((pr1.contDiffAt.comp z₀ hv).mul (pr1.contDiffAt.comp z₀ hw))).div
        (pr1.contDiffAt.pow 2) (pow_ne_zero 2 hz₀.ne')
    have he0_md : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e₀ p :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ p)
    refine ((show ContDiffAt ℝ ∞ _ (e₀ p) from hep.symm ▸ hcd).contMDiffAt.comp p
      he0_md).congr_of_eventuallyEq ?_
    filter_upwards [e₀.open_source.mem_nhds (mem_chart_source _ p)] with p' hp'
    have hw : e₀ p' ∈ Metric.ball z₀ (defaultRad p) := e₀.map_source hp'
    have hwH : e₀ p' ∈ H2Set := (defaultRad_spec p).2.1 hw
    have hp'_eq : qmkE (e₀ p') = p' := by
      rw [qmkE_of_mem hwH, ← surfChart_inv z₀ (defaultRad p) (defaultRad_spec p) hw]; exact e₀.left_inv hp'
    dsimp only [Function.comp_def]
    show h2InnerCLM (Quotient.out p').1 (V p') (W p') =
      h2Inner (e₀ p') (liftVF V (e₀ p')) (liftVF W (e₀ p'))
    have hfe := hfn_eq (e₀ p') hwH
    rw [hp'_eq] at hfe; exact hfe

lemma hypMetric_qmkE {z : E 2} (hz : z ∈ H2Set)
    (u₀ v₀ : TangentSpace (𝓡 2) (qmkE z)) :
    hypMetric.inner (qmkE z) u₀ v₀ = h2Inner z (dprojInv z u₀) (dprojInv z v₀) := by
  set p := qmkE z
  have heq : qmk ⟨z, hz⟩ = qmk (Quotient.out p) := by
    have : qmkE z = p := rfl
    rw [qmkE_of_mem hz] at this
    exact this.trans (Quotient.out_eq p).symm
  rcases Quotient.exact heq with ⟨q, hq, hqz⟩
  have hout : ∀ w : TangentSpace (𝓡 2) (qmkE (Quotient.out p).1),
      dprojInv (Quotient.out p).1 w = (w : E 2) := fun w => by
    have hw := congrArg (fun x : TangentSpace (𝓡 2) (qmkE (Quotient.out p).1) => (x : E 2))
      (dproj_dprojInv (Quotient.out p).2 w)
    rw [dproj_out_eq p] at hw; exact hw
  have hvec : ∀ w : TangentSpace (𝓡 2) (qmkE z),
      (qToSL2 q hq.1).dact z (dprojInv z w) = (w : E 2) := fun w => by
    rw [← dprojInv_act q hq hz w]
    have hsub : ∀ (a : E 2) (ha : a = (Quotient.out p).1)
        (w' : TangentSpace (𝓡 2) (qmkE a)), dprojInv a w' = (w' : E 2) := by
      rintro _ rfl w'; exact hout w'
    rw [hsub _ hqz, cast_tangent_E2_val]
  have hstep : ∀ (u' v' : TangentSpace (𝓡 2) (qmkE z)),
      hypMetric.inner p u' v' = h2Inner z (dprojInv z u') (dprojInv z v') := fun u' v' => by
    change h2Inner (Quotient.out p).1 (u' : E 2) (v' : E 2) = _
    conv_lhs => rw [← hqz, ← hvec u', ← hvec v']
    exact h2Inner_dact (qToSL2 q hq.1) hz _ _
  exact hstep _ _

@[local simp] lemma hypMetric_dproj {z : E 2} (hz : z ∈ H2Set) (u v : E 2) :
    hypMetric.inner (qmkE z) (dproj z u) (dproj z v) = h2Inner z u v := by
  rw [hypMetric_qmkE hz, dprojInv_dproj hz, dprojInv_dproj hz]

/-- Levi-Civita connection of `ℍ²`: Christoffel term and covariant derivative. -/
noncomputable def h2Chris (z u v : E 2) : E 2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![-(u 0 * v 1 + u 1 * v 0) / z 1, (u 0 * v 0 - u 1 * v 1) / z 1]

lemma h2Chris_symm (z u v : E 2) : h2Chris z u v = h2Chris z v u := by
  ext i; fin_cases i
  · show -(u 0 * v 1 + u 1 * v 0) / z 1 = -(v 0 * u 1 + v 1 * u 0) / z 1; ring
  · show (u 0 * v 0 - u 1 * v 1) / z 1 = (v 0 * u 0 - v 1 * u 1) / z 1; ring

lemma h2Chris_metric {z : E 2} (hz : z ∈ H2Set) (u v w : E 2) :
    h2Inner z (h2Chris z u v) w + h2Inner z v (h2Chris z u w) =
      -(2 * u 1) * (v 0 * w 0 + v 1 * w 1) / (z 1) ^ 3 := by
  have hy : z 1 ≠ 0 := hz.ne'
  simp only [h2Inner, h2Chris, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hy]; ring

noncomputable def h2Nabla (uF vF : E 2 → E 2) (z : E 2) : E 2 :=
  fderiv ℝ vF z (uF z) + h2Chris z (uF z) (vF z)

lemma h2Nabla_metric {uF vF wF : E 2 → E 2} {z : E 2} (hz : z ∈ H2Set)
    (hv : DifferentiableAt ℝ vF z) (hw : DifferentiableAt ℝ wF z) :
    fderiv ℝ (fun x => h2Inner x (vF x) (wF x)) z (uF z) =
      h2Inner z (h2Nabla uF vF z) (wF z) + h2Inner z (vF z) (h2Nabla uF wF z) := by
  have hy : z 1 ≠ 0 := hz.ne'
  have hv0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp z hv.hasFDerivAt
  have hv1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp z hv.hasFDerivAt
  have hw0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp z hw.hasFDerivAt
  have hw1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp z hw.hasFDerivAt
  have hnum := (hv0.fun_mul hw0).fun_add (hv1.fun_mul hw1)
  have pr1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z)
  have hden : HasFDerivAt (fun x : E 2 => x 1 ^ 2)
      ((2 * z 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z := by
    refine (pr1.pow 2).congr_fderiv (ContinuousLinearMap.ext fun x => ?_); simp [smul_eq_mul]
  have htot := (SL2.hasFDerivAt_div_real hnum hden (pow_ne_zero 2 hy)).fderiv
  have htot' : fderiv ℝ (fun x : E 2 => (vF x 0 * wF x 0 + vF x 1 * wF x 1) / x 1 ^ 2) z = _ := htot
  show (fderiv ℝ (fun x : E 2 => (vF x 0 * wF x 0 + vF x 1 * wF x 1) / x 1 ^ 2) z) (uF z) = _
  rw [htot']
  have hlin : h2Inner z (h2Nabla uF vF z) (wF z) + h2Inner z (vF z) (h2Nabla uF wF z) =
      h2Inner z (fderiv ℝ vF z (uF z)) (wF z) + h2Inner z (vF z) (fderiv ℝ wF z (uF z)) +
      (h2Inner z (h2Chris z (uF z) (vF z)) (wF z) +
       h2Inner z (vF z) (h2Chris z (uF z) (wF z))) := by
    simp only [h2Nabla, h2Inner, PiLp.add_apply]; ring
  rw [hlin, h2Chris_metric hz]
  change (1 / (z 1 ^ 2) ^ 2) *
      (z 1 ^ 2 * ((vF z 0 * (fderiv ℝ wF z (uF z)) 0 + wF z 0 * (fderiv ℝ vF z (uF z)) 0) +
                  (vF z 1 * (fderiv ℝ wF z (uF z)) 1 + wF z 1 * (fderiv ℝ vF z (uF z)) 1)) -
       (vF z 0 * wF z 0 + vF z 1 * wF z 1) * ((2 * z 1) * (uF z) 1)) = _
  dsimp only [h2Inner]
  field_simp [hy]; ring

lemma h2Nabla_torsion_free {uF vF : E 2 → E 2} (z : E 2) :
    h2Nabla uF vF z - h2Nabla vF uF z = fderiv ℝ vF z (uF z) - fderiv ℝ uF z (vF z) := by
  simp only [h2Nabla, h2Chris_symm z (vF z) (uF z)]; abel

/-- Lie bracket on `ℍ²` is `SL₂(ℝ)`-equivariant, and by Koszul uniqueness so is `h2Nabla`! -/
lemma h2Nabla_equivariant (g : SL2) {uF vF uG vG : E 2 → E 2}
    (huF : ContDiffOn ℝ ∞ uF H2Set) (hvF : ContDiffOn ℝ ∞ vF H2Set)
    (huG : ContDiffOn ℝ ∞ uG H2Set) (hvG : ContDiffOn ℝ ∞ vG H2Set)
    (hu_eq : ∀ z ∈ H2Set, uG (g.act z) = g.dact z (uF z))
    (hv_eq : ∀ z ∈ H2Set, vG (g.act z) = g.dact z (vF z))
    {z : E 2} (hz : z ∈ H2Set) :
    h2Nabla uG vG (g.act z) = g.dact z (h2Nabla uF vF z) := by
  have hgz : g.act z ∈ H2Set := g.act_pos hz
  have hpair : ∀ w₀ : E 2,
      h2Inner (g.act z) (h2Nabla uG vG (g.act z)) (g.dact z w₀) =
        h2Inner (g.act z) (g.dact z (h2Nabla uF vF z)) (g.dact z w₀) := by
    intro w₀
    let wF : E 2 → E 2 := fun _ => w₀
    let wG : E 2 → E 2 := fun y => g.dact (g.inv.act y) w₀
    have hwF : ContDiffOn ℝ ∞ wF H2Set := contDiffOn_const
    have hwG : ContDiffOn ℝ ∞ wG H2Set := by
      intro y hy
      have hinv : ContDiffAt ℝ ∞ g.inv.act y :=
        (g.inv.act_contDiffOn y hy).contDiffAt (isOpen_H2Set.mem_nhds hy)
      have hiy : g.inv.act y ∈ H2Set := g.inv.act_pos hy
      have hf0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp y hinv
      have hf1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hinv
      have hp := (contDiffAt_const (c := g.c).mul hf0).add (contDiffAt_const (c := g.d))
      have hq := contDiffAt_const (c := g.c).mul hf1
      have hD := ((hp.pow 2).add (hq.pow 2)).pow 2
      have hDne : (g.denSq (g.inv.act y)) ^ 2 ≠ 0 := pow_ne_zero 2 (g.denSq_pos hiy).ne'
      have hal := ((hp.pow 2).sub (hq.pow 2)).div hD hDne
      have hbe := ((contDiffAt_const (c := (2 : ℝ)).mul hp).mul hq).neg.div hD hDne
      refine ContDiffAt.contDiffWithinAt ?_
      rw [contDiffAt_piLp]; intro i; fin_cases i
      · exact (hal.mul contDiffAt_const).sub (hbe.mul contDiffAt_const)
      · exact (hbe.mul contDiffAt_const).add (hal.mul contDiffAt_const)
    have hw_eq : ∀ x ∈ H2Set, wG (g.act x) = g.dact x (wF x) := fun x hx => by
      dsimp [wG, wF]; rw [← SL2.mul_act _ _ hx, SL2.inv_mul, SL2.one_act hx]
    have hdir : ∀ {aF aG : E 2 → E 2} {φF φG : E 2 → ℝ},
        (∀ x ∈ H2Set, aG (g.act x) = g.dact x (aF x)) →
        (∀ x ∈ H2Set, φG (g.act x) = φF x) →
        DifferentiableAt ℝ φG (g.act z) →
        fderiv ℝ φG (g.act z) (aG (g.act z)) = fderiv ℝ φF z (aF z) := by
      intro aF aG φF φG ha hφ hdφ
      have hev : φG ∘ g.act =ᶠ[𝓝 z] φF := by
        filter_upwards [isOpen_H2Set.mem_nhds hz] with x hx; exact hφ x hx
      rw [← hev.fderiv_eq,
        (hdφ.hasFDerivAt.comp z (g.hasFDerivAt_act hz)).fderiv,
        ContinuousLinearMap.comp_apply, ← ha z hz]
    have hbr : ∀ {aF bF aG bG : E 2 → E 2},
        ContDiffOn ℝ ∞ aF H2Set → ContDiffOn ℝ ∞ bF H2Set →
        ContDiffOn ℝ ∞ aG H2Set → ContDiffOn ℝ ∞ bG H2Set →
        (∀ x ∈ H2Set, aG (g.act x) = g.dact x (aF x)) →
        (∀ x ∈ H2Set, bG (g.act x) = g.dact x (bF x)) →
        fderiv ℝ bG (g.act z) (aG (g.act z)) - fderiv ℝ aG (g.act z) (bG (g.act z)) =
          g.dact z (fderiv ℝ bF z (aF z) - fderiv ℝ aF z (bF z)) := by
      intro aF bF aG bG haF hbF haG hbG ha hb
      have htest : ∀ ψ : E 2 → ℝ, ContDiffOn ℝ ∞ ψ H2Set →
          fderiv ℝ ψ (g.act z)
              (fderiv ℝ bG (g.act z) (aG (g.act z)) - fderiv ℝ aG (g.act z) (bG (g.act z))) =
            fderiv ℝ ψ (g.act z)
              (g.dact z (fderiv ℝ bF z (aF z) - fderiv ℝ aF z (bF z))) := by
        intro ψ hψ
        have hschwarz : ∀ {x : E 2} (hx : x ∈ H2Set) {X Y : E 2 → E 2} {φ : E 2 → ℝ},
            ContDiffOn ℝ ∞ X H2Set → ContDiffOn ℝ ∞ Y H2Set → ContDiffOn ℝ ∞ φ H2Set →
            fderiv ℝ (fun y => fderiv ℝ φ y (Y y)) x (X x) -
              fderiv ℝ (fun y => fderiv ℝ φ y (X y)) x (Y x) =
              fderiv ℝ φ x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) := by
          intro x hx X Y φ hX hY hφ
          have hXa := (hX x hx).contDiffAt (isOpen_H2Set.mem_nhds hx)
          have hYa := (hY x hx).contDiffAt (isOpen_H2Set.mem_nhds hx)
          have hφa := (hφ x hx).contDiffAt (isOpen_H2Set.mem_nhds hx)
          have hφ' : ContDiffAt ℝ ∞ (fderiv ℝ φ) x := hφa.fderiv_right (by simp)
          have hd1 := (hφ'.differentiableAt (by simp)).hasFDerivAt.clm_apply
            (hYa.differentiableAt (by simp)).hasFDerivAt
          have hd2 := (hφ'.differentiableAt (by simp)).hasFDerivAt.clm_apply
            (hXa.differentiableAt (by simp)).hasFDerivAt
          rw [hd1.fderiv, hd2.fderiv]
          have hsym : fderiv ℝ (fderiv ℝ φ) x (X x) (Y x) =
              fderiv ℝ (fderiv ℝ φ) x (Y x) (X x) :=
            hφa.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) (X x) (Y x)
          simp only [add_apply, ContinuousLinearMap.flip_apply,
            ContinuousLinearMap.comp_apply, map_sub]
          linarith
        have hψF : ContDiffOn ℝ ∞ (ψ ∘ g.act) H2Set :=
          hψ.comp g.act_contDiffOn (fun x hx => g.act_pos hx)
        rw [← hschwarz hgz haG hbG hψ]
        have hd_b : ∀ x ∈ H2Set,
            fderiv ℝ ψ (g.act x) (bG (g.act x)) = fderiv ℝ (ψ ∘ g.act) x (bF x) := fun x hx => by
          rw [(show DifferentiableAt ℝ ψ (g.act x) from
                ((hψ _ (g.act_pos hx)).contDiffAt
                  (isOpen_H2Set.mem_nhds (g.act_pos hx))).differentiableAt
                  (by simp)).hasFDerivAt.comp x (g.hasFDerivAt_act hx) |>.fderiv,
            ContinuousLinearMap.comp_apply, ← hb x hx]
        have hd_a : ∀ x ∈ H2Set,
            fderiv ℝ ψ (g.act x) (aG (g.act x)) = fderiv ℝ (ψ ∘ g.act) x (aF x) := fun x hx => by
          rw [(show DifferentiableAt ℝ ψ (g.act x) from
                ((hψ _ (g.act_pos hx)).contDiffAt
                  (isOpen_H2Set.mem_nhds (g.act_pos hx))).differentiableAt
                  (by simp)).hasFDerivAt.comp x (g.hasFDerivAt_act hx) |>.fderiv,
            ContinuousLinearMap.comp_apply, ← ha x hx]
        have hdiff_d : ∀ {Y : E 2 → E 2}, ContDiffOn ℝ ∞ Y H2Set →
            DifferentiableAt ℝ (fun y => fderiv ℝ ψ y (Y y)) (g.act z) := fun hY => by
          have hφ' := ((hψ _ hgz).contDiffAt (isOpen_H2Set.mem_nhds hgz)).fderiv_right
            (m := ∞) (by simp)
          exact ((hφ'.differentiableAt (by simp)).hasFDerivAt.clm_apply
            (((hY _ hgz).contDiffAt (isOpen_H2Set.mem_nhds hgz)).differentiableAt
              (by simp)).hasFDerivAt).differentiableAt
        rw [hdir ha hd_b (hdiff_d hbG), hdir hb hd_a (hdiff_d haG),
          hschwarz hz haF hbF hψF,
          (((hψ _ hgz).contDiffAt (isOpen_H2Set.mem_nhds hgz)).differentiableAt
            (by simp)).hasFDerivAt.comp z (g.hasFDerivAt_act hz) |>.fderiv,
          ContinuousLinearMap.comp_apply]
      ext i
      have hti := htest (EuclideanSpace.proj (𝕜 := ℝ) i)
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn
      rw [(EuclideanSpace.proj (𝕜 := ℝ) i).fderiv] at hti
      exact hti
    have hkoszul : ∀ {x : E 2} (hx : x ∈ H2Set) {X Y Z : E 2 → E 2},
        ContDiffOn ℝ ∞ X H2Set → ContDiffOn ℝ ∞ Y H2Set → ContDiffOn ℝ ∞ Z H2Set →
        2 * h2Inner x (h2Nabla X Y x) (Z x) =
          fderiv ℝ (fun y => h2Inner y (Y y) (Z y)) x (X x) +
          fderiv ℝ (fun y => h2Inner y (Z y) (X y)) x (Y x) -
          fderiv ℝ (fun y => h2Inner y (X y) (Y y)) x (Z x) +
          h2Inner x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) (Z x) -
          h2Inner x (fderiv ℝ Z x (Y x) - fderiv ℝ Y x (Z x)) (X x) +
          h2Inner x (fderiv ℝ X x (Z x) - fderiv ℝ Z x (X x)) (Y x) := by
      intro x hx X Y Z hX hY hZ
      have dX := ((hX x hx).contDiffAt (isOpen_H2Set.mem_nhds hx)).differentiableAt (by simp)
      have dY := ((hY x hx).contDiffAt (isOpen_H2Set.mem_nhds hx)).differentiableAt (by simp)
      have dZ := ((hZ x hx).contDiffAt (isOpen_H2Set.mem_nhds hx)).differentiableAt (by simp)
      rw [h2Nabla_metric hx dY dZ, h2Nabla_metric hx dZ dX, h2Nabla_metric hx dX dY,
        ← h2Nabla_torsion_free x (uF := X) (vF := Y),
        ← h2Nabla_torsion_free x (uF := Y) (vF := Z),
        ← h2Nabla_torsion_free x (uF := Z) (vF := X)]
      simp only [h2Inner, PiLp.sub_apply]; ring
    have hdiff_in : ∀ {A B : E 2 → E 2}, ContDiffOn ℝ ∞ A H2Set → ContDiffOn ℝ ∞ B H2Set →
        DifferentiableAt ℝ (fun y => h2Inner y (A y) (B y)) (g.act z) := by
      intro A B hA hB
      have dA := ((hA _ hgz).contDiffAt (isOpen_H2Set.mem_nhds hgz)).differentiableAt (by simp)
      have dB := ((hB _ hgz).contDiffAt (isOpen_H2Set.mem_nhds hgz)).differentiableAt (by simp)
      have p0 : Differentiable ℝ (fun y : E 2 => y 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiable
      have p1 : Differentiable ℝ (fun y : E 2 => y 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiable
      have t0 : DifferentiableAt ℝ (fun y => A y 0 * B y 0) (g.act z) :=
        (p0.differentiableAt.comp _ dA).mul (p0.differentiableAt.comp _ dB)
      have t1 : DifferentiableAt ℝ (fun y => A y 1 * B y 1) (g.act z) :=
        (p1.differentiableAt.comp _ dA).mul (p1.differentiableAt.comp _ dB)
      have td : DifferentiableAt ℝ (fun y : E 2 => ((y 1) ^ 2)⁻¹) (g.act z) :=
        (p1.differentiableAt.pow 2).inv (pow_ne_zero 2 (show (0 : ℝ) < g.act z 1 from hgz).ne')
      have hmul : DifferentiableAt ℝ
          (fun y : E 2 => (A y 0 * B y 0 + A y 1 * B y 1) * ((y 1) ^ 2)⁻¹) (g.act z) :=
        (t0.add t1).mul td
      simpa only [h2Inner, ← div_eq_mul_inv] using hmul
    have hin_eq : ∀ {aF bF aG bG : E 2 → E 2},
        (∀ x ∈ H2Set, aG (g.act x) = g.dact x (aF x)) →
        (∀ x ∈ H2Set, bG (g.act x) = g.dact x (bF x)) →
        ∀ x ∈ H2Set, h2Inner (g.act x) (aG (g.act x)) (bG (g.act x)) = h2Inner x (aF x) (bF x) :=
      fun ha hb x hx => by rw [ha x hx, hb x hx, h2Inner_dact g hx]
    have hkG := hkoszul hgz huG hvG hwG
    have hkF := hkoszul hz huF hvF hwF
    rw [hdir hu_eq (hin_eq hv_eq hw_eq) (hdiff_in hvG hwG),
        hdir hv_eq (hin_eq hw_eq hu_eq) (hdiff_in hwG huG),
        hdir hw_eq (hin_eq hu_eq hv_eq) (hdiff_in huG hvG),
        hbr huG hvG huF hvF |> fun _ => hbr huF hvF huG hvG hu_eq hv_eq,
        hbr hvF hwF hvG hwG hv_eq hw_eq,
        hbr hwF huF hwG huG hw_eq hu_eq,
        hu_eq z hz, hv_eq z hz, hw_eq z hz,
        h2Inner_dact g hz, h2Inner_dact g hz, h2Inner_dact g hz] at hkG
    rw [h2Inner_dact g hz]
    have hwF0 : wF z = w₀ := rfl
    rw [hwF0] at hkG hkF
    linarith
  set diff := h2Nabla uG vG (g.act z) - g.dact z (h2Nabla uF vF z)
  have hinv_d : g.dact z (g.inv.dact (g.act z) diff) = diff := by
    have hev : g.act ∘ g.inv.act =ᶠ[𝓝 (g.act z)] id := by
      filter_upwards [isOpen_H2Set.mem_nhds hgz] with y hy
      show g.act (g.inv.act y) = y
      rw [← SL2.mul_act _ _ hy, SL2.mul_inv, SL2.one_act hy]
    have hiz : g.inv.act (g.act z) = z := by
      rw [← SL2.mul_act _ _ hz, SL2.inv_mul, SL2.one_act hz]
    have h1 : HasFDerivAt g.act (g.dact z) (g.inv.act (g.act z)) :=
      hiz.symm ▸ g.hasFDerivAt_act hz
    have hc := (h1.comp (g.act z) (g.inv.hasFDerivAt_act hgz)).fderiv
    rw [hev.fderiv_eq, fderiv_id] at hc
    exact DFunLike.congr_fun hc.symm diff
  have h0 : h2Inner (g.act z) diff diff = 0 := by
    have h0' := hpair (g.inv.dact (g.act z) diff)
    rw [hinv_d] at h0'
    have hlin : h2Inner (g.act z) diff diff =
        h2Inner (g.act z) (h2Nabla uG vG (g.act z)) diff -
        h2Inner (g.act z) (g.dact z (h2Nabla uF vF z)) diff := by
      simp only [diff, h2Inner, PiLp.sub_apply]; ring
    rw [hlin, h0', sub_self]
  have hy2 : 0 < (g.act z 1) ^ 2 := sq_pos_of_pos hgz
  dsimp [h2Inner] at h0
  rw [div_eq_zero_iff] at h0
  have hsq0 : diff 0 * diff 0 + diff 1 * diff 1 = 0 := h0.resolve_right hy2.ne'
  have hd0 : diff 0 = 0 := by nlinarith [mul_self_nonneg (diff 0), mul_self_nonneg (diff 1)]
  have hd1 : diff 1 = 0 := by nlinarith [mul_self_nonneg (diff 0), mul_self_nonneg (diff 1)]
  have hdiff0 : diff = 0 := by ext i; fin_cases i; exact hd0; exact hd1
  exact sub_eq_zero.mp hdiff0

/-- Levi-Civita connection `hypConn` on `HypSurf`. -/
noncomputable def hypConn : VectorFieldConn (𝓡 2) HypSurf :=
  fun X Y p => h2Nabla (liftVF X) (liftVF Y) (Quotient.out p).1

lemma liftVF_hypConn {X Y : (p : HypSurf) → TangentSpace (𝓡 2) p}
    (hX : IsSmoothVectorField (𝓡 2) X) (hY : IsSmoothVectorField (𝓡 2) Y)
    {z : E 2} (hz : z ∈ H2Set) :
    liftVF (hypConn X Y) z = h2Nabla (liftVF X) (liftVF Y) z := by
  have hXc := (isSmoothVectorField_HypSurf_iff X).mp hX
  have hYc := (isSmoothVectorField_HypSurf_iff Y).mp hY
  set p := qmkE z
  have heq : qmk ⟨z, hz⟩ = qmk (Quotient.out p) := by
    have : qmkE z = p := rfl
    rw [qmkE_of_mem hz] at this
    exact this.trans (Quotient.out_eq p).symm
  rcases Quotient.exact heq with ⟨q, hq, hqz⟩
  have heqv := h2Nabla_equivariant (qToSL2 q hq.1) hXc hYc hXc hYc
    (fun w hw => liftVF_act X q hq hw) (fun w hw => liftVF_act Y q hq hw) hz
  have hact := liftVF_act (hypConn X Y) q hq hz
  rw [hqz, liftVF_out (hypConn X Y) p] at hact
  have hact' : (qToSL2 q hq.1).dact z (liftVF (hypConn X Y) z) =
      h2Nabla (liftVF X) (liftVF Y) (Quotient.out p).1 := hact.symm
  rw [← hqz, heqv] at hact'
  set g := qToSL2 q hq.1
  set d := liftVF (hypConn X Y) z - h2Nabla (liftVF X) (liftVF Y) z
  have hgd : g.dact z d = 0 := by simp [d, map_sub, hact']
  have h0 : h2Inner z d d = 0 := by rw [← h2Inner_dact g hz, hgd]; simp [h2Inner]
  dsimp [h2Inner] at h0
  have hsq : d 0 * d 0 + d 1 * d 1 = 0 :=
    (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 hz.ne')
  have hd0 : d 0 = 0 := by nlinarith [mul_self_nonneg (d 0), mul_self_nonneg (d 1)]
  have hd1 : d 1 = 0 := by nlinarith [mul_self_nonneg (d 0), mul_self_nonneg (d 1)]
  have hd : d = 0 := by ext i; fin_cases i; exact hd0; exact hd1
  exact sub_eq_zero.mp hd

lemma directionalDeriv_qmkE {X : (p : HypSurf) → TangentSpace (𝓡 2) p}
    {f : HypSurf → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) {z : E 2} (hz : z ∈ H2Set) :
    directionalDeriv (𝓡 2) X f (qmkE z) = fderiv ℝ (f ∘ qmkE) z (liftVF X z) := by
  have hcomp : mfderiv (𝓡 2) 𝓘(ℝ) (f ∘ qmkE) z =
      (mfderiv (𝓡 2) 𝓘(ℝ) f (qmkE z)).comp (dproj z) :=
    mfderiv_comp z ((hf (qmkE z)).mdifferentiableAt (by simp))
      ((qmkE_contMDiffAt hz).mdifferentiableAt (by simp))
  have hfd : mfderiv (𝓡 2) 𝓘(ℝ) (f ∘ qmkE) z = fderiv ℝ (f ∘ qmkE) z := by
    have hcd : ContDiffAt ℝ ∞ (f ∘ qmkE) z :=
      ((hf (qmkE z)).comp z (qmkE_contMDiffAt hz)).contDiffAt
    exact (hcd.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.mfderiv
  have h1 := DFunLike.congr_fun (hfd.symm.trans hcomp) (liftVF X z)
  change fderiv ℝ (f ∘ qmkE) z (liftVF X z) =
    mfderiv (𝓡 2) 𝓘(ℝ) f (qmkE z) (dproj z (dprojInv z (X (qmkE z)))) at h1
  rw [dproj_dprojInv hz] at h1; exact h1.symm

lemma h2Nabla_contDiffOn {uF vF : E 2 → E 2}
    (hu : ContDiffOn ℝ ∞ uF H2Set) (hv : ContDiffOn ℝ ∞ vF H2Set) :
    ContDiffOn ℝ ∞ (h2Nabla uF vF) H2Set := by
  intro z hz
  have hua := (hu z hz).contDiffAt (isOpen_H2Set.mem_nhds hz)
  have hva := (hv z hz).contDiffAt (isOpen_H2Set.mem_nhds hz)
  have h1 : ContDiffAt ℝ ∞ (fun w => fderiv ℝ vF w (uF w)) z :=
    (hva.fderiv_right (by simp)).clm_apply hua
  have p0 : ContDiff ℝ ∞ (fun w : E 2 => w 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have p1 : ContDiff ℝ ∞ (fun w : E 2 => w 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have u0 := p0.contDiffAt.comp z hua; have u1 := p1.contDiffAt.comp z hua
  have v0 := p0.contDiffAt.comp z hva; have v1 := p1.contDiffAt.comp z hva
  have h2 : ContDiffAt ℝ ∞ (fun w => h2Chris w (uF w) (vF w)) z := by
    rw [contDiffAt_piLp]; intro i; fin_cases i
    · exact ((u0.mul v1).add (u1.mul v0)).neg.div p1.contDiffAt hz.ne'
    · exact ((u0.mul v0).sub (u1.mul v1)).div p1.contDiffAt hz.ne'
  exact (h1.add h2).contDiffWithinAt

lemma h2Chris_zero (z u v : E 2) : h2Chris z u v 0 = -(u 0 * v 1 + u 1 * v 0) / z 1 := by
  simp [h2Chris]
lemma h2Chris_one (z u v : E 2) : h2Chris z u v 1 = (u 0 * v 0 - u 1 * v 1) / z 1 := rfl

lemma hypConn_val (X Y : (p : HypSurf) → TangentSpace (𝓡 2) p) (p : HypSurf) :
    (hypConn X Y p : E 2) = h2Nabla (liftVF X) (liftVF Y) (Quotient.out p).1 := rfl

lemma hypConn_isLeviCivita : IsLeviCivitaConnection (𝓡 2) hypMetric hypConn := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y hX hY
    rw [isSmoothVectorField_HypSurf_iff]
    exact (h2Nabla_contDiffOn ((isSmoothVectorField_HypSurf_iff X).mp hX)
      ((isSmoothVectorField_HypSurf_iff Y).mp hY)).congr
      (fun z hz => liftVF_hypConn hX hY hz)
  · intro X₁ X₂ Y _ _ _ p
    set z := (Quotient.out p).1
    have hl : liftVF (fun q => X₁ q + X₂ q) z = liftVF X₁ z + liftVF X₂ z := by
      simp [liftVF, map_add]
    refine cast_tangent_E2 rfl _ _ (PiLp.ext fun i => ?_)
    change h2Nabla (liftVF (fun q => X₁ q + X₂ q)) (liftVF Y) z i =
      h2Nabla (liftVF X₁) (liftVF Y) z i + h2Nabla (liftVF X₂) (liftVF Y) z i
    fin_cases i <;>
      (simp only [h2Nabla, hl, map_add, PiLp.add_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        h2Chris_zero, h2Chris_one]; ring)
  · intro f X Y _ _ _ p
    set z := (Quotient.out p).1
    have hp : qmkE z = p := by rw [qmkE_of_mem (Quotient.out p).2]; exact Quotient.out_eq p
    have hl : liftVF (fun q => f q • X q) z = f p • liftVF X z := by
      simp [liftVF, map_smul, hp]
    refine cast_tangent_E2 rfl _ _ (PiLp.ext fun i => ?_)
    change h2Nabla (liftVF (fun q => f q • X q)) (liftVF Y) z i =
      f p * h2Nabla (liftVF X) (liftVF Y) z i
    fin_cases i <;>
      (simp only [h2Nabla, hl, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, h2Chris_zero, h2Chris_one]; ring)
  · intro X Y₁ Y₂ _ hY₁ hY₂ p
    set z := (Quotient.out p).1
    have hz : z ∈ H2Set := (Quotient.out p).2
    have hl : liftVF (fun q => Y₁ q + Y₂ q) = liftVF Y₁ + liftVF Y₂ := by
      funext w; simp [liftVF, map_add]
    have hfd : fderiv ℝ (liftVF Y₁ + liftVF Y₂) z =
        fderiv ℝ (liftVF Y₁) z + fderiv ℝ (liftVF Y₂) z :=
      fderiv_add ((((isSmoothVectorField_HypSurf_iff Y₁).mp hY₁ z hz).contDiffAt
          (isOpen_H2Set.mem_nhds hz)).differentiableAt (by simp))
        ((((isSmoothVectorField_HypSurf_iff Y₂).mp hY₂ z hz).contDiffAt
          (isOpen_H2Set.mem_nhds hz)).differentiableAt (by simp))
    refine cast_tangent_E2 rfl _ _ (PiLp.ext fun i => ?_)
    change h2Nabla (liftVF X) (liftVF (fun q => Y₁ q + Y₂ q)) z i =
      h2Nabla (liftVF X) (liftVF Y₁) z i + h2Nabla (liftVF X) (liftVF Y₂) z i
    fin_cases i <;>
      (simp only [h2Nabla, hl, hfd, add_apply, Pi.add_apply, PiLp.add_apply, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, h2Chris_zero, h2Chris_one]; ring)
  · intro X f Y _ hf hY p
    set z := (Quotient.out p).1
    have hz : z ∈ H2Set := (Quotient.out p).2
    have hp : qmkE z = p := by rw [qmkE_of_mem hz]; exact Quotient.out_eq p
    have hl : liftVF (fun q => f q • Y q) = fun w => (f ∘ qmkE) w • liftVF Y w := by
      funext w; simp [liftVF, map_smul]
    have hdf : DifferentiableAt ℝ (f ∘ qmkE) z :=
      (((hf (qmkE z)).comp z (qmkE_contMDiffAt hz)).contDiffAt).differentiableAt (by simp)
    have hdY : DifferentiableAt ℝ (liftVF Y) z :=
      (((isSmoothVectorField_HypSurf_iff Y).mp hY z hz).contDiffAt
        (isOpen_H2Set.mem_nhds hz)).differentiableAt (by simp)
    have hfd : fderiv ℝ (fun w => (f ∘ qmkE) w • liftVF Y w) z (liftVF X z) =
        f p • (fderiv ℝ (liftVF Y) z (liftVF X z)) +
          directionalDeriv (𝓡 2) X f p • liftVF Y z := by
      have h1 := (hdf.hasFDerivAt.smul hdY.hasFDerivAt).fderiv
      have hdir : fderiv ℝ (f ∘ qmkE) z (liftVF X z) = directionalDeriv (𝓡 2) X f p := by
        rw [← hp]; exact (directionalDeriv_qmkE hf hz).symm
      have := DFunLike.congr_fun h1 (liftVF X z)
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        Function.comp_apply, hp, hdir] at this
      exact this
    have hYp : liftVF Y z = (Y p : E 2) := liftVF_out Y p
    refine cast_tangent_E2 rfl _ _ (PiLp.ext fun i => ?_)
    change h2Nabla (liftVF X) (liftVF (fun q => f q • Y q)) z i =
      directionalDeriv (𝓡 2) X f p * (show E 2 from Y p) i + f p * h2Nabla (liftVF X) (liftVF Y) z i
    have hfd' : fderiv ℝ (liftVF (fun q => f q • Y q)) z (liftVF X z) =
        f p • fderiv ℝ (liftVF Y) z (liftVF X z) +
          directionalDeriv (𝓡 2) X f p • liftVF Y z := by
      rw [hl]; exact hfd
    have hlz : liftVF (fun q => f q • Y q) z = f p • liftVF Y z := by
      rw [hl]; simp [hp]
    fin_cases i <;>
      (simp only [h2Nabla, hfd', hlz, ← hYp, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        h2Chris_zero, h2Chris_one]; ring)
  · intro X Y Z _ hY hZ p
    set z := (Quotient.out p).1
    have hz : z ∈ H2Set := (Quotient.out p).2
    have hp : qmkE z = p := by rw [qmkE_of_mem hz]; exact Quotient.out_eq p
    have hg_sm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun q => hypMetric.inner q (Y q) (Z q)) :=
      hypMetric.smooth Y Z hY hZ
    rw [← hp, directionalDeriv_qmkE hg_sm hz]
    have hev : ((fun q => hypMetric.inner q (Y q) (Z q)) ∘ qmkE) =ᶠ[𝓝 z]
        (fun w => h2Inner w (liftVF Y w) (liftVF Z w)) := by
      filter_upwards [isOpen_H2Set.mem_nhds hz] with w hw
      exact hypMetric_qmkE hw (Y (qmkE w)) (Z (qmkE w))
    have dY := (((isSmoothVectorField_HypSurf_iff Y).mp hY z hz).contDiffAt
      (isOpen_H2Set.mem_nhds hz)).differentiableAt (by simp)
    have dZ := (((isSmoothVectorField_HypSurf_iff Z).mp hZ z hz).contDiffAt
      (isOpen_H2Set.mem_nhds hz)).differentiableAt (by simp)
    rw [hev.fderiv_eq, h2Nabla_metric hz dY dZ, hp, liftVF_out Y p, liftVF_out Z p]
    rfl
  · intro X Y f hX hY hf p
    set z := (Quotient.out p).1
    have hz : z ∈ H2Set := (Quotient.out p).2
    have hp : qmkE z = p := by rw [qmkE_of_mem hz]; exact Quotient.out_eq p
    have hX_c := (isSmoothVectorField_HypSurf_iff X).mp hX
    have hY_c := (isSmoothVectorField_HypSurf_iff Y).mp hY
    have hdir_sm : ∀ {W}, IsSmoothVectorField (𝓡 2) W →
        ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (directionalDeriv (𝓡 2) W f) := by
      intro W hW q
      let zq := (Quotient.out q).1
      have hzq : zq ∈ H2Set := (Quotient.out q).2
      let eq := chartAt (E 2) q
      have heq : eq q = zq := by
        conv_lhs => rw [(Quotient.out_eq q).symm]
        exact surfChart_apply zq (defaultRad q) (defaultRad_spec q)
          (Metric.mem_ball_self (defaultRad_spec q).1)
      have hfq : ContDiffAt ℝ ∞ (f ∘ qmkE) zq :=
        ((hf (qmkE zq)).comp zq (qmkE_contMDiffAt hzq)).contDiffAt
      have hWq := (((isSmoothVectorField_HypSurf_iff W).mp hW zq hzq).contDiffAt
        (isOpen_H2Set.mem_nhds hzq))
      have hcd : ContDiffAt ℝ ∞ (fun w => fderiv ℝ (f ∘ qmkE) w (liftVF W w)) zq :=
        (hfq.fderiv_right (by simp)).clm_apply hWq
      have heq_md : ContMDiffAt (𝓡 2) (𝓡 2) ∞ eq q :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
          (mem_chart_source _ q)
      refine ((show ContDiffAt ℝ ∞ _ (eq q) from heq.symm ▸ hcd).contMDiffAt.comp q
        heq_md).congr_of_eventuallyEq ?_
      filter_upwards [eq.open_source.mem_nhds (mem_chart_source _ q)] with q' hq'
      have hw : eq q' ∈ Metric.ball zq (defaultRad q) := eq.map_source hq'
      have hwH : eq q' ∈ H2Set := (defaultRad_spec q).2.1 hw
      have hq'_eq : qmkE (eq q') = q' := by
        rw [qmkE_of_mem hwH, ← surfChart_inv zq (defaultRad q) (defaultRad_spec q) hw]
        exact (chartAt (E 2) q).left_inv hq'
      show directionalDeriv (𝓡 2) W f q' = fderiv ℝ (f ∘ qmkE) (eq q') (liftVF W (eq q'))
      rw [← directionalDeriv_qmkE hf hwH, hq'_eq]
    rw [← hp, directionalDeriv_qmkE hf hz,
      directionalDeriv_qmkE (hdir_sm hY) hz, directionalDeriv_qmkE (hdir_sm hX) hz]
    have hevY : (directionalDeriv (𝓡 2) Y f ∘ qmkE) =ᶠ[𝓝 z]
        (fun w => fderiv ℝ (f ∘ qmkE) w (liftVF Y w)) := by
      filter_upwards [isOpen_H2Set.mem_nhds hz] with w hw; exact directionalDeriv_qmkE hf hw
    have hevX : (directionalDeriv (𝓡 2) X f ∘ qmkE) =ᶠ[𝓝 z]
        (fun w => fderiv ℝ (f ∘ qmkE) w (liftVF X w)) := by
      filter_upwards [isOpen_H2Set.mem_nhds hz] with w hw; exact directionalDeriv_qmkE hf hw
    rw [hevY.fderiv_eq, hevX.fderiv_eq]
    have hfa : ContDiffAt ℝ ∞ (f ∘ qmkE) z :=
      ((hf (qmkE z)).comp z (qmkE_contMDiffAt hz)).contDiffAt
    have hXa := (hX_c z hz).contDiffAt (isOpen_H2Set.mem_nhds hz)
    have hYa := (hY_c z hz).contDiffAt (isOpen_H2Set.mem_nhds hz)
    have hf' := hfa.fderiv_right (m := ∞) (by simp)
    have hd1 := ((hf'.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hYa.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hd2 := ((hf'.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hXa.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hd1, hd2]
    have hsym : fderiv ℝ (fderiv ℝ (f ∘ qmkE)) z (liftVF X z) (liftVF Y z) =
        fderiv ℝ (fderiv ℝ (f ∘ qmkE)) z (liftVF Y z) (liftVF X z) :=
      hfa.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) _ _
    have hsub : liftVF (fun q => hypConn X Y q - hypConn Y X q) z =
        fderiv ℝ (liftVF Y) z (liftVF X z) - fderiv ℝ (liftVF X) z (liftVF Y z) := by
      have : liftVF (fun q => hypConn X Y q - hypConn Y X q) z =
          liftVF (hypConn X Y) z - liftVF (hypConn Y X) z := map_sub (dprojInv z) _ _
      rw [this, liftVF_hypConn hX hY hz, liftVF_hypConn hY hX hz, h2Nabla_torsion_free]
    rw [hsub]
    simp only [add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    linarith
/-- Derivative of a `C^∞` curve is `C^∞`. -/
lemma contDiff_deriv_top {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : ℝ → E'} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  have h : ContDiff ℝ (∞ + 1) f := by simpa using hf
  exact h.deriv'

/-- A continuous periodic function on `ℝ` with positive period attains a global minimum. -/
lemma periodic_exists_global_min {f : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic f T)
    (hf : Continuous f) (hT : 0 < T) : ∃ t₀ : ℝ, ∀ t : ℝ, f t₀ ≤ f t := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hT.le) hf.continuousOn
  refine ⟨t₀, fun t => ?_⟩
  let k : ℤ := Int.floor (t / T)
  have hk1 : (k : ℝ) * T ≤ t := by
    have := Int.floor_le (t / T); rwa [le_div_iff₀ hT] at this
  have hk2 : t ≤ ((k : ℝ) + 1) * T := by
    have := (Int.lt_floor_add_one (t / T)).le; rwa [div_le_iff₀ hT] at this
  have hmem : t - (k : ℝ) * T ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  have heq : f (t - (k : ℝ) * T) = f t := by
    have := (hper.int_mul k (t - (k : ℝ) * T)).symm
    rwa [sub_add_cancel] at this
  exact heq ▸ ht₀ hmem

/-! ### Part 5: Smooth curve lifting and bumpiness of `(HypSurf, hypMetric)` -/

/-- Uniqueness of continuous `ℍ²`-lifts on preconnected sets. -/
lemma lift_unique_on_preconnected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {c₁ c₂ : X → E 2}
    (hc₁ : ContinuousOn c₁ S) (hc₂ : ContinuousOn c₂ S)
    (hH₁ : ∀ x ∈ S, c₁ x ∈ H2Set) (hH₂ : ∀ x ∈ S, c₂ x ∈ H2Set)
    (heq : ∀ x ∈ S, qmkE (c₁ x) = qmkE (c₂ x))
    {x₀ : X} (hx₀ : x₀ ∈ S) (h0 : c₁ x₀ = c₂ x₀) :
    ∀ x ∈ S, c₁ x = c₂ x := by
  have _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let B : Set S := {x : S | c₁ x.1 = c₂ x.1}
  have hB_closed : IsClosed B :=
    isClosed_eq (hc₁.comp_continuous continuous_subtype_val fun x => x.2)
      (hc₂.comp_continuous continuous_subtype_val fun x => x.2)
  have hB_open : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro x (hx : c₁ x.1 = c₂ x.1)
    obtain ⟨r, hr⟩ := exists_goodBall ⟨c₁ x.1, hH₁ x.1 x.2⟩
    have h1 : ContinuousAt (fun y : S => c₁ y.1) x :=
      (hc₁.comp_continuous continuous_subtype_val fun y => y.2).continuousAt
    have h2 : ContinuousAt (fun y : S => c₂ y.1) x :=
      (hc₂.comp_continuous continuous_subtype_val fun y => y.2).continuousAt
    have hm1 : c₁ x.1 ∈ Metric.ball (c₁ x.1) r := Metric.mem_ball_self hr.1
    have hm2 : c₂ x.1 ∈ Metric.ball (c₁ x.1) r := hx ▸ hm1
    filter_upwards [h1.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hm1),
      h2.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hm2)] with y hy1 hy2
    show c₁ y.1 = c₂ y.1
    have hq : qmk ⟨c₁ y.1, hH₁ y.1 y.2⟩ = qmk ⟨c₂ y.1, hH₂ y.1 y.2⟩ := by
      have := heq y.1 y.2
      rwa [qmkE_of_mem (hH₁ y.1 y.2), qmkE_of_mem (hH₂ y.1 y.2)] at this
    have hs1 := surfChart_apply (c₁ x.1) r hr hy1
    have hs2 := surfChart_apply (c₁ x.1) r hr hy2
    exact hs1.symm.trans ((congrArg (surfChart (c₁ x.1) r hr) hq).trans hs2)
  have hB_univ : B = univ :=
    IsClopen.eq_univ ⟨hB_closed, hB_open⟩ ⟨⟨x₀, hx₀⟩, h0⟩
  intro x hx
  exact (show (⟨x, hx⟩ : S) ∈ B by rw [hB_univ]; trivial)

/-- Lift a continuous curve `γ : ℝ → HypSurf` on `[0, T]` (`T > 0`) starting at any `z₀ ∈ ℍ²`
over `γ 0`. -/
lemma lift_curve_Icc {γ : ℝ → HypSurf} (hγ : Continuous γ) {T : ℝ} (hT : 0 < T)
    {z₀ : E 2} (hz₀ : z₀ ∈ H2Set) (h0 : qmkE z₀ = γ 0) :
    ∃ c : ℝ → E 2, ContinuousOn c (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, c t ∈ H2Set) ∧
      c 0 = z₀ ∧ ∀ t ∈ Icc 0 T, qmkE (c t) = γ t := by
  obtain ⟨δ, hδ0, hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := 0) (b := T))
    (ι := HypSurf) (c := fun p => γ ⁻¹' (chartAt (E 2) p).source)
    (fun p => (chartAt (E 2) p).open_source.preimage hγ)
    (fun t _ => Set.mem_iUnion.mpr ⟨γ t, show t ∈ γ ⁻¹' (chartAt (E 2) (γ t)).source from mem_chart_source (E 2) (γ t)⟩)
  let N : ℕ := Nat.ceil (T / δ) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hstep : T / N < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have : T / δ < (N : ℝ) := by
      dsimp [N]; push_cast; linarith [Nat.le_ceil (T / δ)]
    have := mul_lt_mul_of_pos_right this hδ0
    rwa [div_mul_cancel₀ _ hδ0.ne', mul_comm] at this
  have hind : ∀ k : ℕ, k ≤ N → ∃ c : ℝ → E 2,
      ContinuousOn c (Icc 0 (k * (T / N))) ∧
      (∀ t ∈ Icc 0 (k * (T / N)), c t ∈ H2Set) ∧
      c 0 = z₀ ∧ ∀ t ∈ Icc 0 (k * (T / N)), qmkE (c t) = γ t := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => z₀, continuousOn_const, fun _ _ => hz₀, rfl, ?_⟩
      intro t ht; simp at ht; subst ht; exact h0
    | succ k ih =>
      intro hk
      obtain ⟨c, hc_cont, hc_H, hc0, hc_eq⟩ := ih (Nat.le_of_succ_le hk)
      set a : ℝ := k * (T / N)
      set b : ℝ := (k + 1 : ℕ) * (T / N)
      have ha_nn : 0 ≤ a := by positivity
      have hab : a ≤ b := by dsimp [a, b]; push_cast; linarith [div_pos hT (Nat.cast_pos.mpr hN_pos)]
      have hb_le : b ≤ T := by
        dsimp [b]
        have : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
        calc ((k + 1 : ℕ) : ℝ) * (T / N) ≤ N * (T / N) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = T := mul_div_cancel₀ T (Nat.cast_pos.mpr hN_pos).ne'
      have ha_mem : a ∈ Icc 0 T := ⟨ha_nn, hab.trans hb_le⟩
      obtain ⟨p, hp⟩ := hδ a ha_mem
      have hseg : ∀ t ∈ Icc a b, γ t ∈ (chartAt (E 2) p).source := fun t ht => by
        apply hp; rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have : b - a = T / N := by dsimp [a, b]; push_cast; ring
        linarith [ht.2]
      have hca_H : c a ∈ H2Set := hc_H a ⟨ha_nn, le_rfl⟩
      have hwa_ball : chartAt (E 2) p (γ a) ∈
          Metric.ball (Quotient.out p).1 (defaultRad p) :=
        (chartAt (E 2) p).map_source (hseg a ⟨le_rfl, hab⟩)
      have hwa_H : chartAt (E 2) p (γ a) ∈ H2Set := (defaultRad_spec p).2.1 hwa_ball
      have hqeq : qmk ⟨chartAt (E 2) p (γ a), hwa_H⟩ = qmk ⟨c a, hca_H⟩ := by
        have hli : (surfChart (Quotient.out p).1 (defaultRad p) (defaultRad_spec p)).symm (chartAt (E 2) p (γ a)) =
            γ a := (chartAt (E 2) p).left_inv (hseg a ⟨le_rfl, hab⟩)
        rw [← surfChart_inv _ _ (defaultRad_spec p) hwa_ball, hli,
          ← hc_eq a ⟨ha_nn, le_rfl⟩, qmkE_of_mem hca_H]
      rcases Quotient.exact hqeq with ⟨q, hq, hq_act⟩
      let c₂ : ℝ → E 2 := fun t => (qToSL2 q hq.1).act (chartAt (E 2) p (γ t))
      have hc₂_cont : ContinuousOn c₂ (Icc a b) := by
        have h1 : ContinuousOn (fun t => chartAt (E 2) p (γ t)) (Icc a b) :=
          (chartAt (E 2) p).continuousOn.comp hγ.continuousOn hseg
        exact (qToSL2 q hq.1).act_contDiffOn.continuousOn.comp h1
          (fun t ht => (defaultRad_spec p).2.1 ((chartAt (E 2) p).map_source (hseg t ht)))
      let c' : ℝ → E 2 := fun t => if t ≤ a then c t else c₂ t
      refine ⟨c', ?_, ?_, by simp [c', ha_nn, hc0], ?_⟩
      · have hIcc : Icc 0 b = Icc 0 a ∪ Icc a b := (Icc_union_Icc_eq_Icc ha_nn hab).symm
        rw [hIcc]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact hc_cont.congr fun t ht => if_pos ht.2
        · refine hc₂_cont.congr fun t ht => ?_
          by_cases hta : t ≤ a
          · have : t = a := le_antisymm hta ht.1
            subst this; simp only [c', if_pos le_rfl, c₂, hq_act]
          · exact if_neg hta
      · intro t ht; dsimp [c']; split_ifs with hta
        · exact hc_H t ⟨ht.1, hta⟩
        · exact (qToSL2 q hq.1).act_pos
            ((defaultRad_spec p).2.1 ((chartAt (E 2) p).map_source (hseg t ⟨by linarith, ht.2⟩)))
      · intro t ht; dsimp [c']; split_ifs with hta
        · exact hc_eq t ⟨ht.1, hta⟩
        · have ht' : t ∈ Icc a b := ⟨by linarith, ht.2⟩
          have hwb := (chartAt (E 2) p).map_source (hseg t ht')
          dsimp [c₂]
          rw [qmkE_act q hq ((defaultRad_spec p).2.1 hwb),
            qmkE_of_mem ((defaultRad_spec p).2.1 hwb),
            ← surfChart_inv _ _ (defaultRad_spec p) hwb]
          exact (chartAt (E 2) p).left_inv (hseg t ht')
  simpa [mul_div_cancel₀ T (Nat.cast_pos.mpr hN_pos).ne'] using hind N le_rfl

/-- Global smooth lift of any smooth curve `γ : ℝ → HypSurf` (and deck periodicity if `γ` is a
loop). -/
lemma lift_smooth_curve {γ : ℝ → HypSurf} (hγ : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ) :
    ∃ c : ℝ → E 2, ContDiff ℝ ∞ c ∧ (∀ θ : ℝ, c θ ∈ H2Set) ∧ (∀ θ : ℝ, qmkE (c θ) = γ θ) ∧
      (Function.Periodic γ (2 * Real.pi) →
        ∃ (q : QuatZ) (hq : inGamma q),
          ∀ θ : ℝ, c (θ + 2 * Real.pi) = (qToSL2 q hq.1).act (c θ)) := by
  let z₀ := (Quotient.out (γ 0)).1
  have hz₀ : z₀ ∈ H2Set := (Quotient.out (γ 0)).2
  have h0 : qmkE z₀ = γ 0 := by rw [qmkE_of_mem hz₀]; exact Quotient.out_eq (γ 0)
  have hpos : ∀ n : ℕ, ∃ c : ℝ → E 2, ContinuousOn c (Icc 0 (n + 1 : ℝ)) ∧
      (∀ t ∈ Icc 0 (n + 1 : ℝ), c t ∈ H2Set) ∧ c 0 = z₀ ∧
      ∀ t ∈ Icc 0 (n + 1 : ℝ), qmkE (c t) = γ t :=
    fun n => lift_curve_Icc hγ.continuous (by positivity) hz₀ h0
  have hneg : ∀ n : ℕ, ∃ c : ℝ → E 2, ContinuousOn c (Icc 0 (n + 1 : ℝ)) ∧
      (∀ t ∈ Icc 0 (n + 1 : ℝ), c t ∈ H2Set) ∧ c 0 = z₀ ∧
      ∀ t ∈ Icc 0 (n + 1 : ℝ), qmkE (c t) = γ (-t) :=
    fun n => lift_curve_Icc (hγ.continuous.comp continuous_neg) (by positivity) hz₀
      (by simpa using h0)
  choose cp hcp_c hcp_H hcp0 hcp_eq using hpos
  choose cn hcn_c hcn_H hcn0 hcn_eq using hneg
  have hcp_ag : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (0 : ℝ) (m + 1), cp m t = cp n t := by
    intro m n hmn
    have hsub : Icc (0 : ℝ) (m + 1) ⊆ Icc 0 (n + 1) :=
      Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact lift_unique_on_preconnected isPreconnected_Icc (hcp_c m) ((hcp_c n).mono hsub)
      (hcp_H m) (fun t ht => hcp_H n t (hsub ht))
      (fun t ht => (hcp_eq m t ht).trans (hcp_eq n t (hsub ht)).symm)
      ⟨le_rfl, by positivity⟩ ((hcp0 m).trans (hcp0 n).symm)
  have hcn_ag : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (0 : ℝ) (m + 1), cn m t = cn n t := by
    intro m n hmn
    have hsub : Icc (0 : ℝ) (m + 1) ⊆ Icc 0 (n + 1) :=
      Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact lift_unique_on_preconnected isPreconnected_Icc (hcn_c m) ((hcn_c n).mono hsub)
      (hcn_H m) (fun t ht => hcn_H n t (hsub ht))
      (fun t ht => (hcn_eq m t ht).trans (hcn_eq n t (hsub ht)).symm)
      ⟨le_rfl, by positivity⟩ ((hcn0 m).trans (hcn0 n).symm)
  let c : ℝ → E 2 := fun θ =>
    if 0 ≤ θ then cp (Nat.ceil θ) θ else cn (Nat.ceil (-θ)) (-θ)
  have hc_on : ∀ n : ℕ, ∀ θ ∈ Icc (-(n + 1 : ℝ)) (n + 1),
      c θ = if 0 ≤ θ then cp n θ else cn n (-θ) := by
    intro n θ hθ; dsimp [c]; split_ifs with h
    · have hm : Nat.ceil θ ≤ n ∨ n ≤ Nat.ceil θ := le_total _ _
      have ht1 : θ ∈ Icc (0 : ℝ) (Nat.ceil θ + 1) :=
        ⟨h, by linarith [Nat.le_ceil θ]⟩
      have ht2 : θ ∈ Icc (0 : ℝ) (n + 1) := ⟨h, hθ.2⟩
      rcases hm with hle | hle
      · exact hcp_ag _ _ hle θ ht1
      · exact (hcp_ag _ _ hle θ ht2).symm
    · have hneg' : 0 ≤ -θ := by linarith
      have ht1 : -θ ∈ Icc (0 : ℝ) (Nat.ceil (-θ) + 1) :=
        ⟨hneg', by linarith [Nat.le_ceil (-θ)]⟩
      have ht2 : -θ ∈ Icc (0 : ℝ) (n + 1) := ⟨hneg', by linarith [hθ.1]⟩
      rcases le_total (Nat.ceil (-θ)) n with hle | hle
      · exact hcn_ag _ _ hle (-θ) ht1
      · exact (hcn_ag _ _ hle (-θ) ht2).symm
  have hc_H : ∀ θ, c θ ∈ H2Set := fun θ => by
    dsimp [c]; split_ifs with h
    · exact hcp_H _ θ ⟨h, by linarith [Nat.le_ceil θ]⟩
    · exact hcn_H _ (-θ) ⟨by linarith, by linarith [Nat.le_ceil (-θ)]⟩
  have hc_eq : ∀ θ, qmkE (c θ) = γ θ := fun θ => by
    dsimp [c]; split_ifs with h
    · exact hcp_eq _ θ ⟨h, by linarith [Nat.le_ceil θ]⟩
    · simpa using hcn_eq _ (-θ) ⟨by linarith, by linarith [Nat.le_ceil (-θ)]⟩
  have hc_cont : Continuous c := by
    rw [continuous_iff_continuousAt]; intro θ
    let n := Nat.ceil |θ| + 1
    have hmem : Icc (-(n + 1 : ℝ)) (n + 1) ∈ 𝓝 θ := by
      apply Icc_mem_nhds <;> (
        dsimp [n]; push_cast
        have := Nat.le_ceil |θ|
        linarith [neg_abs_le θ, le_abs_self θ])
    have hcon : ContinuousOn (fun t : ℝ => if 0 ≤ t then cp n t else cn n (-t))
        (Icc (-(n + 1 : ℝ)) (n + 1)) := by
      have hu : Icc (-(n + 1 : ℝ)) (n + 1) = Icc (-(n + 1 : ℝ)) 0 ∪ Icc 0 (n + 1) :=
        (Icc_union_Icc_eq_Icc (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by positivity)).symm
      rw [hu]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · refine ((hcn_c n).comp continuousOn_neg
          (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)).congr fun t ht => ?_
        by_cases h0t : 0 ≤ t
        · have : t = 0 := le_antisymm ht.2 h0t
          subst this; simp [hcp0 n, hcn0 n]
        · exact if_neg h0t
      · exact (hcp_c n).congr fun t ht => if_pos ht.1
    exact ((hcon.congr (hc_on n)).continuousAt hmem)
  have hc_smooth : ContDiff ℝ ∞ c := by
    rw [contDiff_iff_contDiffAt]; intro θ
    obtain ⟨r, hr⟩ := exists_goodBall ⟨c θ, hc_H θ⟩
    let e := surfChart (c θ) r hr
    have hmem : γ θ ∈ e.source := by
      rw [← hc_eq θ, qmkE_of_mem (hc_H θ)]
      exact surfChart_mem (c θ) r hr (Metric.mem_ball_self hr.1)
    have hsm : ContDiffAt ℝ ∞ (e ∘ γ) θ :=
      ((contMDiffAt_of_mem_maximalAtlas (surfChart_mem_maximalAtlas (c θ) r hr) hmem).comp θ
        (hγ θ)).contDiffAt
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [hc_cont.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr.1))] with t ht
    show c t = e (γ t)
    rw [← hc_eq t, qmkE_of_mem (hc_H t), surfChart_apply (c θ) r hr ht]
  refine ⟨c, hc_smooth, hc_H, hc_eq, fun hper => ?_⟩
  have hq2 : qmk ⟨c 0, hc_H 0⟩ = qmk ⟨c (2 * Real.pi), hc_H (2 * Real.pi)⟩ := by
    rw [← qmkE_of_mem (hc_H 0), ← qmkE_of_mem (hc_H (2 * Real.pi)), hc_eq, hc_eq]
    simpa using (hper 0).symm
  rcases Quotient.exact hq2 with ⟨q, hq, hq0⟩
  refine ⟨q, hq, fun θ => ?_⟩
  have h1 : Continuous (fun t => c (t + 2 * Real.pi)) :=
    hc_cont.comp (continuous_id.add continuous_const)
  have h2 : Continuous (fun t => (qToSL2 q hq.1).act (c t)) :=
    (qToSL2 q hq.1).act_contDiffOn.continuousOn.comp_continuous hc_cont hc_H
  exact lift_unique_on_preconnected isPreconnected_univ h1.continuousOn h2.continuousOn
    (fun t _ => hc_H _) (fun t _ => (qToSL2 q hq.1).act_pos (hc_H t))
    (fun t _ => by rw [qmkE_act q hq (hc_H t), hc_eq, hc_eq, hper t])
    (x₀ := 0) trivial (by simpa using hq0.symm) θ trivial

/-- Velocity and energy of a curve `γ = qmkE ∘ c`. -/
lemma loopVel_qmkE_comp {c : ℝ → E 2} (hc : ContDiff ℝ ∞ c) (hH : ∀ θ, c θ ∈ H2Set) (θ : ℝ) :
    loopVel (𝓡 2) (fun t => qmkE (c t)) θ = dproj (c θ) (deriv c θ) := by
  dsimp [loopVel, dproj]
  have hcm : ContMDiffAt 𝓘(ℝ) (𝓡 2) ∞ c θ := hc.contDiffAt.contMDiffAt
  rw [show (fun t => qmkE (c t)) = qmkE ∘ c from rfl,
    mfderiv_comp θ ((qmkE_contMDiffAt (hH θ)).mdifferentiableAt (by simp))
      (hcm.mdifferentiableAt (by simp))]
  change mfderiv (𝓡 2) (𝓡 2) qmkE (c θ) (mfderiv 𝓘(ℝ) (𝓡 2) c θ (1 : ℝ)) = _
  congr 1
  rw [mfderiv_eq_fderiv]
  have hd : HasFDerivAt c (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv c θ)) θ :=
    (hc.contDiffAt.differentiableAt (by simp)).hasDerivAt.hasFDerivAt
  rw [hd.fderiv]; exact one_smul ℝ (deriv c θ)

lemma loopEnergy_qmkE_comp {c : ℝ → E 2} (hc : ContDiff ℝ ∞ c) (hH : ∀ θ, c θ ∈ H2Set) :
    loopEnergy (𝓡 2) hypMetric (fun t => qmkE (c t)) =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        h2Inner (c θ) (deriv c θ) (deriv c θ) := by
  dsimp [loopEnergy]; congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [loopVel_qmkE_comp hc hH θ, hypMetric_dproj (hH θ)]

/-- Powers of `g : SL2` indexed by `ℤ`. -/
def sl2NPow (g : SL2) : ℕ → SL2
  | 0 => SL2.one
  | n + 1 => g.mul (sl2NPow g n)

def sl2ZPow (g : SL2) : ℤ → SL2
  | Int.ofNat n => sl2NPow g n
  | Int.negSucc n => sl2NPow g.inv (n + 1)

lemma sl2ZPow_add_one (g : SL2) (k : ℤ) : sl2ZPow g (k + 1) = g.mul (sl2ZPow g k) := by
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => show SL2.one = g.mul (g.inv.mul SL2.one); rw [SL2.mul_one, SL2.mul_inv]
    | succ m =>
      have : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
      rw [this]
      change sl2NPow g.inv (m + 1) = g.mul (g.inv.mul (sl2NPow g.inv (m + 1)))
      rw [← SL2.mul_assoc, SL2.mul_inv, SL2.one_mul]

lemma equivariant_energy_shift {c φ : ℝ → E 2} (hc : ContDiff ℝ ∞ c) (hφ : ContDiff ℝ ∞ φ)
    {τ : ℝ → ℝ} {θ₀ δ : ℝ} (hδ1 : δ ≤ 1) (hφ_supp : ∀ t, |t - θ₀| ≥ δ → φ t = 0)
    {g : SL2} (C' : ℝ → ℝ → E 2) (hC'_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => C' p.1 p.2))
    (hC'_H : ∀ s θ, C' s θ ∈ H2Set)
    (hC'_per : ∀ s θ, C' s (θ + 2 * Real.pi) = g.act (C' s θ))
    (hC'_in : ∀ s θ, θ ∈ Ioo (θ₀ - Real.pi) (θ₀ + Real.pi) → C' s θ = c θ + τ s • φ θ)
    (hC'_out : ∀ s θ, (∀ m : ℤ, |θ - m * (2 * Real.pi) - θ₀| ≥ δ) → C' s θ = c θ) (s : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), h2Inner (C' s θ) (deriv (C' s) θ) (deriv (C' s) θ) =
      ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
        h2Inner (c θ + τ s • φ θ) (deriv c θ + τ s • deriv φ θ)
          (deriv c θ + τ s • deriv φ θ) := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hCs : ContDiff ℝ ∞ (C' s) := hC'_sm.comp (contDiff_prodMk_right s)
  have hf_per : Function.Periodic
      (fun θ => h2Inner (C' s θ) (deriv (C' s) θ) (deriv (C' s) θ)) (2 * Real.pi) := by
    intro θ
    have hd : deriv (C' s) (θ + 2 * Real.pi) = g.dact (C' s θ) (deriv (C' s) θ) := by
      have h1 : deriv (fun t => C' s (t + 2 * Real.pi)) θ = deriv (C' s) (θ + 2 * Real.pi) :=
        deriv_comp_add_const (C' s) (2 * Real.pi) θ
      have h2 : deriv (fun t => g.act (C' s t)) θ = g.dact (C' s θ) (deriv (C' s) θ) :=
        ((g.hasFDerivAt_act (hC'_H s θ)).comp_hasDerivAt θ
          (hCs.contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv
      rw [← h1, funext (hC'_per s), h2]
    dsimp only; rw [hd, hC'_per s θ, h2Inner_dact g (hC'_H s θ)]
  have hsh := hf_per.intervalIntegral_add_eq (0 : ℝ) (θ₀ - Real.pi)
  simp only [zero_add, show θ₀ - Real.pi + 2 * Real.pi = θ₀ + Real.pi by ring] at hsh
  have hsh' : (∫ θ in (0 : ℝ)..(2 * Real.pi), h2Inner (C' s θ) (deriv (C' s) θ) (deriv (C' s) θ)) = ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), h2Inner (C' s θ) (deriv (C' s) θ) (deriv (C' s) θ) := hsh
  rw [hsh']
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ => ?_)
  rw [Set.uIoc_of_le (by linarith)] at hθ
  by_cases htop : θ < θ₀ + Real.pi
  · have heq_loc : C' s =ᶠ[𝓝 θ] fun t => c t + τ s • φ t := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hθ.1, htop⟩] with t ht using hC'_in s t ht
    have hd_loc : deriv (C' s) θ = deriv c θ + τ s • deriv φ θ := by
      rw [heq_loc.deriv_eq]
      exact ((hc.contDiffAt.differentiableAt (by simp)).hasDerivAt.add
        ((hφ.contDiffAt.differentiableAt (by simp)).hasDerivAt.const_smul (τ s))).deriv
    rw [heq_loc.self_of_nhds, hd_loc]
  · have hθ_eq : θ = θ₀ + Real.pi := le_antisymm hθ.2 (le_of_not_gt htop)
    have heq_loc : C' s =ᶠ[𝓝 θ] c := by
      filter_upwards [Ioo_mem_nhds (by linarith : θ - 1 < θ) (by linarith : θ < θ + 1)]
        with t ht
      apply hC'_out s t; intro m
      have : t - m * (2 * Real.pi) - θ₀ = (t - θ) + Real.pi - m * (2 * Real.pi) := by
        rw [hθ_eq]; ring
      rw [this]; apply le_of_lt
      by_cases hm : m ≤ 0
      · have : (m : ℝ) * (2 * Real.pi) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm) two_pi_pos.le
        rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
      · have hm2 : 2 * Real.pi ≤ (m : ℝ) * (2 * Real.pi) :=
          le_mul_of_one_le_left two_pi_pos.le (by exact_mod_cast (show 1 ≤ m by omega))
        rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
    have hφz : φ θ = 0 := hφ_supp θ (by
      rw [hθ_eq, add_sub_cancel_left, abs_of_pos Real.pi_pos]; linarith)
    have hdφz : deriv φ θ = 0 := by
      have h0ev : φ =ᶠ[𝓝 θ] 0 := by
        filter_upwards [Ioo_mem_nhds (by linarith : θ - 1 < θ) (by linarith : θ < θ + 1)]
          with t ht
        apply hφ_supp t
        have : t - θ₀ = (t - θ) + Real.pi := by rw [hθ_eq]; ring
        rw [this, abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
      rw [h0ev.deriv_eq]; exact deriv_const θ (0 : E 2)
    rw [heq_loc.self_of_nhds, heq_loc.deriv_eq, hφz, hdφz]
    simp only [smul_zero, add_zero]

/-- First-variation identity for a localized bump perturbation of an equivariant curve in `ℍ²`. -/
lemma closedGeodesic_h2_ode_var {c : ℝ → E 2} (hc : ContDiff ℝ ∞ c) (hH : ∀ θ, c θ ∈ H2Set)
    {g : SL2} (hper : ∀ θ, c (θ + 2 * Real.pi) = g.act (c θ))
    (hcrit : ∀ C : ℝ → ℝ → E 2, ContDiff ℝ ∞ (fun p : ℝ × ℝ => C p.1 p.2) →
      (∀ s θ, C s θ ∈ H2Set) → (∀ s θ, C s (θ + 2 * Real.pi) = g.act (C s θ)) →
      (∀ θ, C 0 θ = c θ) →
      deriv (fun s => (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        h2Inner (C s θ) (deriv (C s) θ) (deriv (C s) θ)) 0 = 0)
    (θ₀ δ : ℝ) (_hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (φ : ℝ → E 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ t, |t - θ₀| ≥ δ → φ t = 0) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ HasDerivAt τ 1 0 ∧
      (∀ s t, (c t + τ s • φ t) ∈ H2Set) ∧
      deriv (fun s => (1 / (2 * Real.pi)) * ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
        h2Inner (c θ + τ s • φ θ) (deriv c θ + τ s • deriv φ θ)
          (deriv c θ + τ s • deriv φ θ)) 0 = 0 := by
  let y : ℝ → ℝ := fun θ => c θ 1
  have hy : ContDiff ℝ ∞ y := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hc
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hφ1 : ContDiff ℝ ∞ (fun t => φ t 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hφ
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : θ₀ - 2 ≤ θ₀ + 2)) hy.continuous.continuousOn
  have hy_min : 0 < y t_min := hH t_min
  obtain ⟨t_max, ht_max_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : θ₀ - 2 ≤ θ₀ + 2))
    (continuous_abs.comp hφ1.continuous).continuousOn
  let Mφ : ℝ := |φ t_max 1| + 1
  have hMφ : 0 < Mφ := by dsimp [Mφ]; positivity
  let ε : ℝ := y t_min / (2 * Mφ)
  have hε0 : 0 < ε := by positivity
  let τ : ℝ → ℝ := fun s => s / Real.sqrt (1 + (s / ε) ^ 2)
  have hτ_sm : ContDiff ℝ ∞ τ :=
    contDiff_id.div ((contDiff_const.add ((contDiff_id.div_const ε).pow 2)).sqrt
      (fun s => by positivity)) (fun s => (Real.sqrt_pos.mpr (by positivity)).ne')
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ_bd : ∀ s, |τ s| ≤ ε := fun s => by
    dsimp [τ]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
      div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hsq : |s| ^ 2 ≤ (ε * Real.sqrt (1 + (s / ε) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
      have : ε ^ 2 * (s / ε) ^ 2 = s ^ 2 := by field_simp [hε0.ne']
      nlinarith [sq_nonneg ε]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (abs_nonneg s), Real.sqrt_sq (by positivity)] at this
  have hτ_deriv : HasDerivAt τ 1 0 := by
    have hd : HasDerivAt (fun s : ℝ => Real.sqrt (1 + (s / ε) ^ 2)) 0 0 := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + (s / ε) ^ 2) 0 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).div_const ε).pow 2
        simpa using this.const_add 1
      simpa using h1.sqrt (by norm_num)
    have hdiv : HasDerivAt (fun s : ℝ => s / Real.sqrt (1 + (s / ε) ^ 2))
        ((1 * Real.sqrt (1 + (0 / ε) ^ 2) - (0 : ℝ) * 0) / (Real.sqrt (1 + (0 / ε) ^ 2)) ^ 2) 0 :=
      (hasDerivAt_id' (0 : ℝ)).div hd (by norm_num)
    simpa [τ] using hdiv
  have hC0_H : ∀ s t, (c t + τ s • φ t) ∈ H2Set := fun s t => by
    show 0 < y t + τ s * φ t 1
    by_cases ht : |t - θ₀| < δ
    · have hI : t ∈ Icc (θ₀ - 2) (θ₀ + 2) := by
        rw [abs_lt] at ht; exact ⟨by linarith, by linarith⟩
      have hylo : y t_min ≤ y t := ht_min hI
      have hφhi : |φ t 1| ≤ Mφ := by
        have : |φ t 1| ≤ |φ t_max 1| := ht_max hI
        dsimp [Mφ]; linarith
      have hprod : |τ s * φ t 1| ≤ y t_min / 2 := by
        rw [abs_mul]
        calc |τ s| * |φ t 1| ≤ ε * Mφ :=
              mul_le_mul (hτ_bd s) hφhi (abs_nonneg _) hε0.le
          _ = y t_min / 2 := by dsimp [ε]; field_simp [hMφ.ne']
      linarith [(abs_le.mp hprod).1]
    · rw [hφ_supp t (le_of_not_gt ht)]; simp [show 0 < y t from hH t]
  have hper_k : ∀ (k : ℤ) (u : ℝ), c (u + k * (2 * Real.pi)) = (sl2ZPow g k).act (c u) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u; simp [sl2ZPow, sl2NPow, SL2.one_act (hH u)]
    | succ n ih =>
      intro u
      have : u + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (u + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [this, hper, ih u, sl2ZPow_add_one, SL2.mul_act _ _ (hH u)]
    | pred n ih =>
      intro u
      have hstep := sl2ZPow_add_one g (-(n : ℤ) - 1)
      have hidx : (-(n : ℤ) - 1) + 1 = -(n : ℤ) := by ring
      rw [hidx] at hstep
      have hu : u + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) =
          (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      have h1 := ih u
      rw [hu, hper, hstep, SL2.mul_act _ _ (hH u)] at h1
      have := congrArg g.inv.act h1
      rwa [← SL2.mul_act _ _ (hH _), ← SL2.mul_act _ _ ((sl2ZPow g _).act_pos (hH u)),
        SL2.inv_mul, SL2.one_act (hH _), SL2.one_act ((sl2ZPow g _).act_pos (hH u))] at this
  let kFn : ℝ → ℤ := fun θ => Int.floor ((θ - (θ₀ - Real.pi)) / (2 * Real.pi))
  let C : ℝ → ℝ → E 2 := fun s θ =>
    let k := kFn θ
    let u := θ - k * (2 * Real.pi)
    (sl2ZPow g k).act (c u + τ s • φ u)
  have hC_unperturbed : ∀ s θ, (∀ k : ℤ, |θ - k * (2 * Real.pi) - θ₀| ≥ δ) → C s θ = c θ := by
    intro s θ hall
    dsimp [C]
    rw [hφ_supp _ (hall (kFn θ)), smul_zero, add_zero, ← hper_k]
    congr 1; ring
  have hC_on_shift : ∀ (k : ℤ) (s θ : ℝ),
      θ ∈ Ioo (θ₀ - Real.pi + k * (2 * Real.pi)) (θ₀ + Real.pi + k * (2 * Real.pi)) →
      C s θ = (sl2ZPow g k).act (c (θ - k * (2 * Real.pi)) + τ s • φ (θ - k * (2 * Real.pi))) := by
    intro k s θ hθ
    have hk : kFn θ = k := by
      dsimp [kFn]; rw [Int.floor_eq_iff]; constructor
      · rw [le_div_iff₀ two_pi_pos]; linarith [hθ.1]
      · rw [div_lt_iff₀ two_pi_pos]; linarith [hθ.2]
    dsimp [C]; rw [hk]
  have hC_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => C p.1 p.2) := by
    rw [contDiff_iff_contDiffAt]; rintro ⟨s₀, θ₁⟩
    set k := kFn θ₁
    set u₁ := θ₁ - k * (2 * Real.pi)
    have hu₁ : θ₀ - Real.pi ≤ u₁ ∧ u₁ < θ₀ + Real.pi := by
      have h1 := Int.floor_le ((θ₁ - (θ₀ - Real.pi)) / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one ((θ₁ - (θ₀ - Real.pi)) / (2 * Real.pi))
      rw [le_div_iff₀ two_pi_pos] at h1
      rw [div_lt_iff₀ two_pi_pos] at h2
      exact ⟨by dsimp [u₁, k, kFn]; linarith, by dsimp [u₁, k, kFn]; linarith⟩
    by_cases hmid : θ₀ - Real.pi < u₁
    · -- Inside the open period `(θ₀ - π + 2π k, θ₀ + π + 2π k)`
      have hopen : Ioo (θ₀ - Real.pi + k * (2 * Real.pi))
          (θ₀ + Real.pi + k * (2 * Real.pi)) ∈ 𝓝 θ₁ :=
        Ioo_mem_nhds (by dsimp [u₁] at hmid; linarith) (by dsimp [u₁] at hu₁; linarith [hu₁.2])
      let F : ℝ × ℝ → E 2 := fun p =>
        c (p.2 - k * (2 * Real.pi)) + τ p.1 • φ (p.2 - k * (2 * Real.pi))
      have hF_sm : ContDiff ℝ ∞ F :=
        (hc.comp (contDiff_snd.sub contDiff_const)).add
          ((hτ_sm.comp contDiff_fst).smul (hφ.comp (contDiff_snd.sub contDiff_const)))
      have hg_at : ContDiffAt ℝ ∞ (sl2ZPow g k).act (F (s₀, θ₁)) :=
        ((sl2ZPow g k).act_contDiffOn _ (hC0_H _ _)).contDiffAt
          (isOpen_H2Set.mem_nhds (hC0_H _ _))
      refine (hg_at.comp (s₀, θ₁) hF_sm.contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [prod_mem_nhds univ_mem hopen] with ⟨s, θ⟩ ⟨_, hθ⟩
      exact hC_on_shift k s θ hθ
    · -- Near the period boundary `u₁ = θ₀ - π`, `φ` vanishes so `C s θ = c θ`!
      have hu_eq : u₁ = θ₀ - Real.pi := le_antisymm (le_of_not_gt hmid) hu₁.1
      have hopen : Ioo (θ₁ - 1) (θ₁ + 1) ∈ 𝓝 θ₁ := Ioo_mem_nhds (by linarith) (by linarith)
      refine (hc.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [prod_mem_nhds univ_mem hopen] with ⟨s, θ⟩ ⟨_, hθ⟩
      apply hC_unperturbed s θ; intro m
      have hθ_eq : θ - m * (2 * Real.pi) - θ₀ =
          (θ - θ₁) - Real.pi + ((k - m : ℤ) : ℝ) * (2 * Real.pi) := by
        have : θ₁ = θ₀ - Real.pi + k * (2 * Real.pi) := by dsimp [u₁] at hu_eq; linarith
        push_cast; linarith
      rw [hθ_eq]; apply le_of_lt
      by_cases hkm : k - m ≤ 0
      · have : ((k - m : ℤ) : ℝ) * (2 * Real.pi) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hkm) two_pi_pos.le
        rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2]
      · have : (1 : ℝ) ≤ ((k - m : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ k - m by omega)
        have : 2 * Real.pi ≤ ((k - m : ℤ) : ℝ) * (2 * Real.pi) := by nlinarith
        rw [abs_of_pos (by linarith [hθ.1])]; linarith [hθ.1]
  have hC_H : ∀ s θ, C s θ ∈ H2Set := fun s θ =>
    (sl2ZPow g (kFn θ)).act_pos (hC0_H s _)
  have hC_per : ∀ s θ, C s (θ + 2 * Real.pi) = g.act (C s θ) := fun s θ => by
    have hk : kFn (θ + 2 * Real.pi) = kFn θ + 1 := by
      dsimp [kFn]
      have : (θ + 2 * Real.pi - (θ₀ - Real.pi)) / (2 * Real.pi) =
          (θ - (θ₀ - Real.pi)) / (2 * Real.pi) + 1 := by field_simp [two_pi_pos.ne']; ring
      rw [this, Int.floor_add_one]
    have hu : θ + 2 * Real.pi - ((kFn θ + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        θ - (kFn θ : ℝ) * (2 * Real.pi) := by push_cast; ring
    dsimp only [C]; rw [hk, hu, sl2ZPow_add_one, SL2.mul_act _ _ (hC0_H s _)]
  have hC_0 : ∀ θ, C 0 θ = c θ := fun θ => by
    dsimp only [C]; rw [hτ0, zero_smul, add_zero, ← hper_k]; congr 1; ring
  have hzero := hcrit C hC_sm hC_H hC_per hC_0
  let Efun : ℝ → ℝ := fun s =>
    ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
      h2Inner (c θ + τ s • φ θ) (deriv c θ + τ s • deriv φ θ)
        (deriv c θ + τ s • deriv φ θ)
  have hint_eq : ∀ s, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      h2Inner (C s θ) (deriv (C s) θ) (deriv (C s) θ) = Efun s :=
    equivariant_energy_shift hc hφ hδ1 hφ_supp C hC_sm hC_H hC_per
      (fun s t ht => by
        have := hC_on_shift 0 s t (by simpa using ht)
        simpa [sl2ZPow, sl2NPow, SL2.one_act (hC0_H s t)] using this)
      hC_unperturbed
  have hzero' : deriv (fun s => (1 / (2 * Real.pi)) * Efun s) 0 = 0 := by
    rwa [show (fun s => (1 / (2 * Real.pi)) * Efun s) =
      (fun s => (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        h2Inner (C s θ) (deriv (C s) θ) (deriv (C s) θ)) from
      funext fun s => by rw [hint_eq s]]
  exact ⟨τ, hτ_sm, hτ0, hτ_deriv, hC0_H, hzero'⟩

/-- Euler-Lagrange geodesic ODE for any lift `c` of a closed geodesic of `hypMetric`, or its
`SL₂(ℝ)`-translate `h.act ∘ c`. -/
lemma closedGeodesic_h2_ode {c : ℝ → E 2} (hc : ContDiff ℝ ∞ c) (hH : ∀ θ, c θ ∈ H2Set)
    {g : SL2} (hper : ∀ θ, c (θ + 2 * Real.pi) = g.act (c θ))
    (hcrit : ∀ (C : ℝ → ℝ → E 2),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => C p.1 p.2) →
      (∀ s θ, C s θ ∈ H2Set) →
      (∀ s θ, C s (θ + 2 * Real.pi) = g.act (C s θ)) →
      (∀ θ, C 0 θ = c θ) →
      deriv (fun s => (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), h2Inner (C s θ) (deriv (C s) θ) (deriv (C s) θ)) 0 = 0) :
    let x : ℝ → ℝ := fun θ => c θ 0
    let y : ℝ → ℝ := fun θ => c θ 1
    ∀ θ : ℝ,
      deriv (deriv x) θ = 2 * deriv x θ * deriv y θ / y θ ∧
      deriv (deriv y) θ = (deriv y θ ^ 2 - deriv x θ ^ 2) / y θ := by
  intro x y
  have hx : ContDiff ℝ ∞ x := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hc
  have hy : ContDiff ℝ ∞ y := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hc
  have hcx : ∀ θ, deriv c θ 0 = deriv x θ := fun θ => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt θ
      (hc.contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv
    exact h1.symm
  have hcy : ∀ θ, deriv c θ 1 = deriv y θ := fun θ => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt θ
      (hc.contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv
    exact h1.symm
  have htest : ∀ (θ₀ δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (φ : ℝ → E 2), ContDiff ℝ ∞ φ →
      (∀ t, |t - θ₀| ≥ δ → φ t = 0) →
      ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
        ((2 * deriv x θ * deriv y θ - y θ * deriv (deriv x) θ) / y θ ^ 3 * φ θ 0 +
         (deriv y θ ^ 2 - deriv x θ ^ 2 - y θ * deriv (deriv y) θ) / y θ ^ 3 * φ θ 1) = 0 := by
    intro θ₀ δ hδ0 hδ1 φ hφ hφ_supp
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hφ0 : ContDiff ℝ ∞ (fun t => φ t 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hφ
    have hφ1 : ContDiff ℝ ∞ (fun t => φ t 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hφ
    obtain ⟨τ, hτ_sm, hτ0, hτ_deriv, hC0_H, hzero'⟩ :=
      closedGeodesic_h2_ode_var hc hH hper hcrit θ₀ δ hδ0 hδ1 φ hφ hφ_supp
    let Efun : ℝ → ℝ := fun s =>
      ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
        h2Inner (c θ + τ s • φ θ) (deriv c θ + τ s • deriv φ θ)
          (deriv c θ + τ s • deriv φ θ)
    let F : ℝ → ℝ → ℝ := fun s θ =>
      ((deriv x θ + τ s * deriv (fun t => φ t 0) θ) ^ 2 +
       (deriv y θ + τ s * deriv (fun t => φ t 1) θ) ^ 2) / (y θ + τ s * φ θ 1) ^ 2
    let F' : ℝ → ℝ → ℝ := fun s θ =>
      let ux := deriv x θ + τ s * deriv (fun t => φ t 0) θ
      let uy := deriv y θ + τ s * deriv (fun t => φ t 1) θ
      let yv := y θ + τ s * φ θ 1
      let dτ := deriv τ s
      ((2 * ux * (dτ * deriv (fun t => φ t 0) θ) +
        2 * uy * (dτ * deriv (fun t => φ t 1) θ)) * yv ^ 2 -
       (ux ^ 2 + uy ^ 2) * (2 * yv * (dτ * φ θ 1))) / yv ^ 4
    have hE_eq : ∀ s, Efun s = ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), F s θ := fun s => by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hd0 : deriv φ θ 0 = deriv (fun t => φ t 0) θ :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt θ
          (hφ.contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv).symm
      have hd1 : deriv φ θ 1 = deriv (fun t => φ t 1) θ :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt θ
          (hφ.contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv).symm
      simp only [h2Inner, F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcx, hcy, hd0, hd1,
        sq, y]
    have hF'_cont : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) := by
      have cdx : Continuous (fun p : ℝ × ℝ => deriv x p.2) :=
        (contDiff_deriv_top hx).continuous.comp continuous_snd
      have cdy : Continuous (fun p : ℝ × ℝ => deriv y p.2) :=
        (contDiff_deriv_top hy).continuous.comp continuous_snd
      have cdφ0 : Continuous (fun p : ℝ × ℝ => deriv (fun t => φ t 0) p.2) :=
        (contDiff_deriv_top hφ0).continuous.comp continuous_snd
      have cdφ1 : Continuous (fun p : ℝ × ℝ => deriv (fun t => φ t 1) p.2) :=
        (contDiff_deriv_top hφ1).continuous.comp continuous_snd
      have cτ : Continuous (fun p : ℝ × ℝ => τ p.1) := hτ_sm.continuous.comp continuous_fst
      have cdτ : Continuous (fun p : ℝ × ℝ => deriv τ p.1) :=
        (contDiff_deriv_top hτ_sm).continuous.comp continuous_fst
      have cy : Continuous (fun p : ℝ × ℝ => y p.2) := hy.continuous.comp continuous_snd
      have cφ1 : Continuous (fun p : ℝ × ℝ => φ p.2 1) := hφ1.continuous.comp continuous_snd
      have cux := cdx.add (cτ.mul cdφ0)
      have cuy := cdy.add (cτ.mul cdφ1)
      have cyv := cy.add (cτ.mul cφ1)
      exact (((((continuous_const.mul cux).mul (cdτ.mul cdφ0)).add
        ((continuous_const.mul cuy).mul (cdτ.mul cdφ1))).mul (cyv.pow 2)).sub
        (((cux.pow 2).add (cuy.pow 2)).mul
          ((continuous_const.mul cyv).mul (cdτ.mul cφ1)))).div
        (cyv.pow 4) (fun p => pow_ne_zero 4 (show 0 < y p.2 + τ p.1 * φ p.2 1 from hC0_H p.1 p.2).ne')
    have hF_deriv : ∀ s θ, HasDerivAt (fun r => F r θ) (F' s θ) s := fun s θ => by
      have hdτ : HasDerivAt τ (deriv τ s) s :=
        (hτ_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
      have hux := (hdτ.mul_const (deriv (fun t => φ t 0) θ)).const_add (deriv x θ)
      have huy := (hdτ.mul_const (deriv (fun t => φ t 1) θ)).const_add (deriv y θ)
      have hyv := (hdτ.mul_const (φ θ 1)).const_add (y θ)
      have hyv_ne : y θ + τ s * φ θ 1 ≠ 0 := (show 0 < y θ + τ s * φ θ 1 from hC0_H s θ).ne'
      have hnum := (hux.pow 2).add (huy.pow 2)
      have hden := hyv.pow 2
      exact (hnum.div hden (pow_ne_zero 2 hyv_ne)).congr_deriv
        (by dsimp only [F']; norm_num; ring)
    have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Set.uIcc (θ₀ - Real.pi) (θ₀ + Real.pi)) :=
      isCompact_Icc.prod isCompact_uIcc
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
    have hleib : HasDerivAt Efun (∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), F' 0 θ) 0 := by
      rw [show Efun = fun s => ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), F s θ from funext hE_eq]
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Metric.ball (0 : ℝ) 1) (bound := fun _ => B)
        (Metric.ball_mem_nhds 0 zero_lt_one) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
      · refine Filter.Eventually.of_forall fun s => Continuous.aestronglyMeasurable ?_
        have hF_c : Continuous (F s) :=
          (((contDiff_deriv_top hx).continuous.add (continuous_const.mul (contDiff_deriv_top hφ0).continuous)).pow 2
            |>.add
           (((contDiff_deriv_top hy).continuous.add (continuous_const.mul (contDiff_deriv_top hφ1).continuous)).pow 2))
            |>.div ((hy.continuous.add (continuous_const.mul hφ1.continuous)).pow 2)
            (fun θ => pow_ne_zero 2 (show 0 < y θ + τ s * φ θ 1 from hC0_H s θ).ne')
        exact hF_c
      · exact (Continuous.intervalIntegrable
          (((contDiff_deriv_top hx).continuous.add (continuous_const.mul (contDiff_deriv_top hφ0).continuous)).pow 2
            |>.add
           (((contDiff_deriv_top hy).continuous.add (continuous_const.mul (contDiff_deriv_top hφ1).continuous)).pow 2)
            |>.div ((hy.continuous.add (continuous_const.mul hφ1.continuous)).pow 2)
            (fun θ => pow_ne_zero 2 (show 0 < y θ + τ 0 * φ θ 1 from hC0_H 0 θ).ne')) _ _)
      · exact (hF'_cont.comp (Continuous.prodMk_right 0)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun θ hθ s hs => ?_
        have hsI : s ∈ Icc (-1 : ℝ) 1 := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
          exact ⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩
        exact hB (s, θ) ⟨hsI, Set.uIoc_subset_uIcc hθ⟩
      · exact ae_of_all _ fun θ _ s _ => hF_deriv s θ
    have hE'0 : ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), F' 0 θ = 0 := by
      have := (hleib.const_mul (1 / (2 * Real.pi))).deriv
      rw [hzero'] at this
      have hne : (1 / (2 * Real.pi) : ℝ) ≠ 0 := one_div_ne_zero two_pi_pos.ne'
      exact (mul_eq_zero.mp this.symm).resolve_left hne
    have hdτ0 : deriv τ 0 = 1 := hτ_deriv.deriv
    have hF'0_eq : ∀ θ, F' 0 θ =
        2 * ((deriv x θ / y θ ^ 2) * deriv (fun t => φ t 0) θ +
             (deriv y θ / y θ ^ 2) * deriv (fun t => φ t 1) θ -
             ((deriv x θ ^ 2 + deriv y θ ^ 2) / y θ ^ 3) * φ θ 1) := fun θ => by
      have hy_ne : y θ ≠ 0 := (show 0 < y θ from hH θ).ne'
      dsimp [F']; rw [hτ0, hdτ0]; field_simp [hy_ne]; ring
    have hibp : ∀ (u v : ℝ → ℝ) (u' : ℝ → ℝ),
        Continuous u' → Continuous (deriv v) → Continuous u → Continuous v →
        (∀ θ, HasDerivAt u (u' θ) θ) → (∀ θ, HasDerivAt v (deriv v θ) θ) →
        v (θ₀ - Real.pi) = 0 → v (θ₀ + Real.pi) = 0 →
        ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), u θ * deriv v θ =
          - ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), u' θ * v θ := by
      intro u v u' hu' hv' hu hv hdu hdv hva hvb
      have hprod := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ => u θ * v θ) (f' := fun θ => u' θ * v θ + u θ * deriv v θ)
        (a := θ₀ - Real.pi) (b := θ₀ + Real.pi)
        (fun θ _ => (hdu θ).mul (hdv θ))
        (((hu'.mul hv).add (hu.mul hv')).intervalIntegrable _ _)
      have hadd := intervalIntegral.integral_add (a := θ₀ - Real.pi) (b := θ₀ + Real.pi) (μ := MeasureTheory.volume)
        (f := fun θ => u' θ * v θ) (g := fun θ => u θ * deriv v θ)
        ((hu'.mul hv).intervalIntegrable _ _) ((hu.mul hv').intervalIntegrable _ _)
      rw [hva, hvb, mul_zero, mul_zero, sub_self] at hprod
      rw [hadd] at hprod
      linarith
    have hdux : ∀ θ, HasDerivAt (fun t => deriv x t / y t ^ 2)
        ((y θ * deriv (deriv x) θ - 2 * deriv x θ * deriv y θ) / y θ ^ 3) θ := fun θ => by
      have hy_ne : y θ ≠ 0 := (show 0 < y θ from hH θ).ne'
      have h1 := ((contDiff_deriv_top hx).contDiffAt.differentiableAt (by simp)).hasDerivAt (x := θ)
      have h2 := ((hy.contDiffAt.differentiableAt (by simp)).hasDerivAt (x := θ)).pow 2
      exact (h1.div h2 (pow_ne_zero 2 hy_ne)).congr_deriv
        (by norm_num; field_simp [hy_ne])
    have hduy : ∀ θ, HasDerivAt (fun t => deriv y t / y t ^ 2)
        ((y θ * deriv (deriv y) θ - 2 * deriv y θ ^ 2) / y θ ^ 3) θ := fun θ => by
      have hy_ne : y θ ≠ 0 := (show 0 < y θ from hH θ).ne'
      have h1 := ((contDiff_deriv_top hy).contDiffAt.differentiableAt (by simp)).hasDerivAt (x := θ)
      have h2 := ((hy.contDiffAt.differentiableAt (by simp)).hasDerivAt (x := θ)).pow 2
      exact (h1.div h2 (pow_ne_zero 2 hy_ne)).congr_deriv
        (by norm_num; field_simp [hy_ne])
    have hφa : φ (θ₀ - Real.pi) = 0 := hφ_supp _ (by simp [abs_of_pos Real.pi_pos]; linarith)
    have hφb : φ (θ₀ + Real.pi) = 0 := hφ_supp _ (by simp [abs_of_pos Real.pi_pos]; linarith)
    have hc_ux' : Continuous (fun θ =>
        (y θ * deriv (deriv x) θ - 2 * deriv x θ * deriv y θ) / y θ ^ 3) :=
      ((hy.continuous.mul (contDiff_deriv_top (contDiff_deriv_top hx)).continuous).sub
        ((continuous_const.mul (contDiff_deriv_top hx).continuous).mul (contDiff_deriv_top hy).continuous)).div
        (hy.continuous.pow 3) (fun θ => pow_ne_zero 3 (hH θ).ne')
    have hc_uy' : Continuous (fun θ =>
        (y θ * deriv (deriv y) θ - 2 * deriv y θ ^ 2) / y θ ^ 3) :=
      ((hy.continuous.mul (contDiff_deriv_top (contDiff_deriv_top hy)).continuous).sub
        (continuous_const.mul ((contDiff_deriv_top hy).continuous.pow 2))).div
        (hy.continuous.pow 3) (fun θ => pow_ne_zero 3 (hH θ).ne')
    have hc_ux : Continuous (fun θ => deriv x θ / y θ ^ 2) :=
      (contDiff_deriv_top hx).continuous.div (hy.continuous.pow 2) (fun θ => pow_ne_zero 2 (hH θ).ne')
    have hc_uy : Continuous (fun θ => deriv y θ / y θ ^ 2) :=
      (contDiff_deriv_top hy).continuous.div (hy.continuous.pow 2) (fun θ => pow_ne_zero 2 (hH θ).ne')
    have hc_t3 : Continuous (fun θ =>
        ((deriv x θ ^ 2 + deriv y θ ^ 2) / y θ ^ 3) * φ θ 1) :=
      ((((contDiff_deriv_top hx).continuous.pow 2).add ((contDiff_deriv_top hy).continuous.pow 2)).div
        (hy.continuous.pow 3) (fun θ => pow_ne_zero 3 (hH θ).ne')).mul hφ1.continuous
    have hibp0 := hibp _ (fun t => φ t 0) _ hc_ux' (contDiff_deriv_top hφ0).continuous hc_ux hφ0.continuous
      hdux (fun θ => (hφ0.contDiffAt.differentiableAt (by simp)).hasDerivAt)
      (by simp [hφa]) (by simp [hφb])
    have hibp1 := hibp _ (fun t => φ t 1) _ hc_uy' (contDiff_deriv_top hφ1).continuous hc_uy hφ1.continuous
      hduy (fun θ => (hφ1.contDiffAt.differentiableAt (by simp)).hasDerivAt)
      (by simp [hφa]) (by simp [hφb])
    simp_rw [hF'0_eq] at hE'0
    rw [intervalIntegral.integral_const_mul] at hE'0
    have hE'1 : ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
        ((deriv x θ / y θ ^ 2) * deriv (fun t => φ t 0) θ +
         (deriv y θ / y θ ^ 2) * deriv (fun t => φ t 1) θ -
         ((deriv x θ ^ 2 + deriv y θ ^ 2) / y θ ^ 3) * φ θ 1) = 0 := by linarith
    have hsub1 := intervalIntegral.integral_sub (a := θ₀ - Real.pi) (b := θ₀ + Real.pi)
      (μ := MeasureTheory.volume)
      (f := fun θ => (deriv x θ / y θ ^ 2) * deriv (fun t => φ t 0) θ +
        (deriv y θ / y θ ^ 2) * deriv (fun t => φ t 1) θ)
      (g := fun θ => ((deriv x θ ^ 2 + deriv y θ ^ 2) / y θ ^ 3) * φ θ 1)
      (((hc_ux.mul (contDiff_deriv_top hφ0).continuous).add
        (hc_uy.mul (contDiff_deriv_top hφ1).continuous)).intervalIntegrable _ _)
      (hc_t3.intervalIntegrable _ _)
    have hadd1 := intervalIntegral.integral_add (a := θ₀ - Real.pi) (b := θ₀ + Real.pi)
      (μ := MeasureTheory.volume)
      (f := fun θ => (deriv x θ / y θ ^ 2) * deriv (fun t => φ t 0) θ)
      (g := fun θ => (deriv y θ / y θ ^ 2) * deriv (fun t => φ t 1) θ)
      ((hc_ux.mul (contDiff_deriv_top hφ0).continuous).intervalIntegrable _ _)
      ((hc_uy.mul (contDiff_deriv_top hφ1).continuous).intervalIntegrable _ _)
    rw [hsub1, hadd1, hibp0, hibp1] at hE'1
    have hcomb : ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
        ((2 * deriv x θ * deriv y θ - y θ * deriv (deriv x) θ) / y θ ^ 3 * φ θ 0 +
         (deriv y θ ^ 2 - deriv x θ ^ 2 - y θ * deriv (deriv y) θ) / y θ ^ 3 * φ θ 1) =
        (- ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
            (y θ * deriv (deriv x) θ - 2 * deriv x θ * deriv y θ) / y θ ^ 3 * φ θ 0) +
        (- ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
            (y θ * deriv (deriv y) θ - 2 * deriv y θ ^ 2) / y θ ^ 3 * φ θ 1) -
        (∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi),
            (deriv x θ ^ 2 + deriv y θ ^ 2) / y θ ^ 3 * φ θ 1) := by
      have ia := (hc_ux'.mul hφ0.continuous).neg.intervalIntegrable (μ := MeasureTheory.volume)
        (θ₀ - Real.pi) (θ₀ + Real.pi)
      have ib := (hc_uy'.mul hφ1.continuous).neg.intervalIntegrable (μ := MeasureTheory.volume)
        (θ₀ - Real.pi) (θ₀ + Real.pi)
      have ic := hc_t3.intervalIntegrable (μ := MeasureTheory.volume) (θ₀ - Real.pi) (θ₀ + Real.pi)
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_neg,
          ← intervalIntegral.integral_add (f := fun θ => -((y θ * deriv (deriv x) θ -
              2 * deriv x θ * deriv y θ) / y θ ^ 3 * φ θ 0))
            (g := fun θ => -((y θ * deriv (deriv y) θ - 2 * deriv y θ ^ 2) / y θ ^ 3 * φ θ 1)) ia ib,
          ← intervalIntegral.integral_sub
            (f := fun θ => -((y θ * deriv (deriv x) θ - 2 * deriv x θ * deriv y θ) / y θ ^ 3 * φ θ 0) +
              -((y θ * deriv (deriv y) θ - 2 * deriv y θ ^ 2) / y θ ^ 3 * φ θ 1))
            (g := fun θ => (deriv x θ ^ 2 + deriv y θ ^ 2) / y θ ^ 3 * φ θ 1) (ia.add ib) ic]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hy_ne : y θ ≠ 0 := (show 0 < y θ from hH θ).ne'
      field_simp [hy_ne]; try ring
    rw [hcomb]; linarith
  have hvanish : ∀ (G : ℝ → ℝ), Continuous G →
      (∀ θ₀ δ, 0 < δ → δ ≤ 1 → ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
        (∀ t, |t - θ₀| ≥ δ → χ t = 0) →
        ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), G θ * χ θ = 0) →
      ∀ θ₀, G θ₀ = 0 := by
    intro G hG hint θ₀
    by_contra hne
    have hpos_int : ∀ (H : ℝ → ℝ), Continuous H → 0 < H θ₀ →
        ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
          (∀ t, |t - θ₀| ≥ δ → χ t = 0) ∧
          0 < ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), H θ * χ θ := by
      intro H hH0 hHpos
      obtain ⟨η, hη0, hη⟩ := Metric.continuousAt_iff.mp hH0.continuousAt
        (H θ₀ / 2) (half_pos hHpos)
      let δ := min (η / 2) 1
      have hδ0 : 0 < δ := lt_min (half_pos hη0) zero_lt_one
      have hδ1 : δ ≤ 1 := min_le_right _ _
      let χ : ℝ → ℝ := fun t => expNegInvGlue (δ ^ 2 - (t - θ₀) ^ 2)
      have hχ_sm : ContDiff ℝ ∞ χ :=
        expNegInvGlue.contDiff.comp (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2))
      have hχ_supp : ∀ t, |t - θ₀| ≥ δ → χ t = 0 := fun t ht =>
        expNegInvGlue.zero_of_nonpos (by
          have : δ ^ 2 ≤ (t - θ₀) ^ 2 := by nlinarith [sq_abs (t - θ₀), abs_nonneg (t - θ₀)]
          linarith)
      have hχ_nn : ∀ t, 0 ≤ H t * χ t := fun t => by
        by_cases ht : |t - θ₀| < δ
        · have hd : dist t θ₀ < η := by
            rw [Real.dist_eq]; exact lt_of_lt_of_le ht ((min_le_left _ _).trans (by linarith))
          have hHt := hη hd; rw [Real.dist_eq] at hHt
          have hH_gt : 0 < H t := by linarith [(abs_lt.mp hHt).1]
          have hχ_gt : 0 ≤ χ t := by
            dsimp [χ]; by_cases hp : 0 < δ ^ 2 - (t - θ₀) ^ 2
            · rw [expNegInvGlue, if_neg (not_le.mpr hp)]; exact (Real.exp_pos _).le
            · exact (expNegInvGlue.zero_of_nonpos (le_of_not_gt hp)).ge
          exact mul_nonneg hH_gt.le hχ_gt
        · rw [hχ_supp t (le_of_not_gt ht), mul_zero]
      have h0_pos : 0 < H θ₀ * χ θ₀ := mul_pos hHpos (by
        dsimp [χ]; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sub_zero]
        rw [expNegInvGlue, if_neg (not_le.mpr (sq_pos_of_pos hδ0))]; exact Real.exp_pos _)
      refine ⟨δ, hδ0, hδ1, χ, hχ_sm, hχ_supp, ?_⟩
      rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall hχ_nn) ((hH0.mul hχ_sm.continuous).intervalIntegrable _ _)]
      · have hopen := isOpen_lt (continuous_const (y := (0 : ℝ))) (hH0.mul hχ_sm.continuous)
        obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp hopen θ₀ h0_pos
        let r' := min r 1
        have hr'0 : 0 < r' := lt_min hr0 zero_lt_one
        have hsub : Ioo (θ₀ - r') (θ₀ + r') ⊆
            Function.support (fun t => H t * χ t) ∩ Ioc (θ₀ - Real.pi) (θ₀ + Real.pi) := by
          intro t ht
          have h1 : r' ≤ 1 := min_le_right r 1
          have h2 : r' ≤ r := min_le_left r 1
          refine ⟨(hr (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩)).ne',
            ⟨by linarith [ht.1, Real.pi_gt_three], by linarith [ht.2, Real.pi_gt_three]⟩⟩
        exact ⟨by linarith [Real.pi_pos], lt_of_lt_of_le
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)) (measure_mono hsub)⟩
    rcases lt_or_gt_of_ne hne with hneg | hgt
    · obtain ⟨δ, hδ0, hδ1, χ, hχ_sm, hχ_supp, hpos⟩ :=
        hpos_int (fun t => -G t) hG.neg (neg_pos.mpr hneg)
      have hz := hint θ₀ δ hδ0 hδ1 χ hχ_sm hχ_supp
      simp_rw [neg_mul] at hpos; rw [intervalIntegral.integral_neg, hz, neg_zero] at hpos
      exact lt_irrefl 0 hpos
    · obtain ⟨δ, hδ0, hδ1, χ, hχ_sm, hχ_supp, hpos⟩ := hpos_int G hG hgt
      rw [hint θ₀ δ hδ0 hδ1 χ hχ_sm hχ_supp] at hpos
      exact lt_irrefl 0 hpos
  let G0 : ℝ → ℝ := fun θ => (2 * deriv x θ * deriv y θ - y θ * deriv (deriv x) θ) / y θ ^ 3
  let G1 : ℝ → ℝ := fun θ => (deriv y θ ^ 2 - deriv x θ ^ 2 - y θ * deriv (deriv y) θ) / y θ ^ 3
  have hG0_c : Continuous G0 :=
    ((((continuous_const.mul (contDiff_deriv_top hx).continuous).mul (contDiff_deriv_top hy).continuous).sub
      (hy.continuous.mul (contDiff_deriv_top (contDiff_deriv_top hx)).continuous)).div
      (hy.continuous.pow 3) (fun θ => pow_ne_zero 3 (hH θ).ne'))
  have hG1_c : Continuous G1 :=
    (((((contDiff_deriv_top hy).continuous.pow 2).sub ((contDiff_deriv_top hx).continuous.pow 2)).sub
      (hy.continuous.mul (contDiff_deriv_top (contDiff_deriv_top hy)).continuous)).div
      (hy.continuous.pow 3) (fun θ => pow_ne_zero 3 (hH θ).ne'))
  have hG0 : ∀ θ, G0 θ = 0 := hvanish G0 hG0_c fun θ₀ δ hδ0 hδ1 χ hχ hsupp => by
    let φ : ℝ → E 2 := fun t => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![χ t, 0]
    have hφ : ContDiff ℝ ∞ φ := by
      rw [contDiff_piLp]; intro i; fin_cases i; exact hχ; exact contDiff_const
    have := htest θ₀ δ hδ0 hδ1 φ hφ (fun t ht => by ext i; fin_cases i <;> simp [φ, hsupp t ht])
    simpa [φ, G0] using this
  have hG1 : ∀ θ, G1 θ = 0 := hvanish G1 hG1_c fun θ₀ δ hδ0 hδ1 χ hχ hsupp => by
    let φ : ℝ → E 2 := fun t => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, χ t]
    have hφ : ContDiff ℝ ∞ φ := by
      rw [contDiff_piLp]; intro i; fin_cases i; exact contDiff_const; exact hχ
    have := htest θ₀ δ hδ0 hδ1 φ hφ (fun t ht => by ext i; fin_cases i <;> simp [φ, hsupp t ht])
    simpa [φ, G1] using this
  intro θ
  have hy_pos : 0 < y θ := hH θ
  have h0 := (div_eq_zero_iff.mp (hG0 θ)).resolve_right (pow_ne_zero 3 hy_pos.ne')
  have h1 := (div_eq_zero_iff.mp (hG1 θ)).resolve_right (pow_ne_zero 3 hy_pos.ne')
  exact ⟨by field_simp [hy_pos.ne']; linarith, by field_simp [hy_pos.ne']; linarith⟩

/-- Second-derivative test at an interior extremum of a `C²` function. -/
lemma second_deriv_nonneg_of_isMinOn {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {t₀ : ℝ}
    (hmin : ∀ t, f t₀ ≤ f t) : 0 ≤ deriv (deriv f) t₀ := by
  have hd0 : deriv f t₀ = 0 := IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall hmin)
  have hdd : HasDerivAt (deriv f) (deriv (deriv f) t₀) t₀ :=
    ((contDiff_deriv_top hf).contDiffAt.differentiableAt (by simp)).hasDerivAt
  by_contra hneg; push Not at hneg
  have hsl : Tendsto (fun h : ℝ => (deriv f (t₀ + h) - deriv f t₀) / h) (𝓝[>] 0)
      (𝓝 (deriv (deriv f) t₀)) := by
    have := (hasDerivAt_iff_tendsto_slope.mp hdd).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (f := fun h : ℝ => t₀ + h)
        (s := ({t₀}ᶜ : Set ℝ))
        ((((continuous_const (y := t₀)).add continuous_id).tendsto' (0 : ℝ) t₀
          (add_zero t₀)).mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
          fun h (hh : 0 < h) => show t₀ + h ≠ t₀ by linarith))
    refine this.congr fun h => ?_
    simp [slope_def_field]
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hsl.eventually (gt_mem_nhds hneg))
  have hneg_on : ∀ t ∈ Ioo t₀ (t₀ + δ), deriv f t < 0 := fun t ht => by
    have hh : t - t₀ ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith [ht.1])]; linarith [ht.2],
       sub_pos.mpr ht.1⟩
    have hq := hδ hh
    change (deriv f (t₀ + (t - t₀)) - deriv f t₀) / (t - t₀) < 0 at hq
    rw [add_sub_cancel, hd0, sub_zero] at hq
    have hmul := mul_neg_of_neg_of_pos hq (sub_pos.mpr ht.1)
    rwa [div_mul_cancel₀ _ (sub_pos.mpr ht.1).ne'] at hmul
  obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope f (by linarith : t₀ < t₀ + δ / 2)
    hf.continuous.continuousOn (hf.differentiable (by simp)).differentiableOn
  have h1 : deriv f ξ < 0 := hneg_on ξ ⟨hξ.1, by linarith [hξ.2]⟩
  rw [hmvt, div_lt_iff₀ (by linarith), zero_mul] at h1
  linarith [hmin (t₀ + δ / 2)]

/-- `(HypSurf, hypMetric)` is bumpy! -/
lemma bumpy_second_var_vanish {om L : ℝ} (_hom_pos : 0 < om) (hL : 0 < L)
    (homL : om * (2 * Real.pi) = L) {f₁ f₂ : ℝ → ℝ}
    (hf₁_sm : ContDiff ℝ ∞ f₁) (hf₂_sm : ContDiff ℝ ∞ f₂)
    (hf₁_per : Function.Periodic f₁ (2 * Real.pi))
    (hf₂_per : Function.Periodic f₂ (2 * Real.pi))
    (hint0 : (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((deriv f₂ θ + om * f₂ θ) ^ 2 + deriv f₁ θ ^ 2) = 0) :
    (∀ θ, f₁ θ = f₁ 0) ∧ (∀ θ, f₂ θ = 0) := by
  let A : ℝ → ℝ := fun θ => (deriv f₂ θ + om * f₂ θ) ^ 2
  let B : ℝ → ℝ := fun θ => deriv f₁ θ ^ 2
  have hA_c : Continuous A :=
    ((contDiff_deriv_top hf₂_sm).continuous.add (continuous_const.mul hf₂_sm.continuous)).pow 2
  have hB_c : Continuous B := (contDiff_deriv_top hf₁_sm).continuous.pow 2
  have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), (A θ + B θ) = 0 := by
    have h1 : (1 / Real.pi : ℝ) ≠ 0 := one_div_ne_zero Real.pi_pos.ne'
    exact (mul_eq_zero.mp hint0).resolve_left h1
  have hAB0 : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), A θ + B θ = 0 := by
    intro θ hθ; by_contra hne
    have hpos : 0 < A θ + B θ := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hne)
    have hgt : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), (A t + B t) := by
      rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun t => add_nonneg (sq_nonneg _) (sq_nonneg _))
        ((hA_c.add hB_c).intervalIntegrable _ _)]
      refine ⟨two_pi_pos, ?_⟩
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp
        (isOpen_lt continuous_const (hA_c.add hB_c)) θ hpos
      by_cases hlo : θ < Real.pi
      · let r := min δ Real.pi
        have hr0 : 0 < r := lt_min hδ0 Real.pi_pos
        have hsub : Ioo θ (θ + r) ⊆
            Function.support (fun t => A t + B t) ∩ Ioc 0 (2 * Real.pi) := fun t ht =>
          ⟨(hδ (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [ht.1])]; exact lt_of_lt_of_le (by linarith [ht.2]) (min_le_left _ _))).ne',
           ⟨by linarith [hθ.1, ht.1], by linarith [ht.2, min_le_right δ Real.pi]⟩⟩
        exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
          (measure_mono hsub)
      · let r := min δ (Real.pi / 2)
        have hr0 : 0 < r := lt_min hδ0 (by positivity)
        have hsub : Ioo (θ - r) θ ⊆
            Function.support (fun t => A t + B t) ∩ Ioc 0 (2 * Real.pi) := fun t ht =>
          ⟨(hδ (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [ht.2])]; exact lt_of_lt_of_le (by linarith [ht.1]) (min_le_left _ _))).ne',
           ⟨by linarith [ht.1, min_le_right δ (Real.pi / 2)], by linarith [ht.2, hθ.2]⟩⟩
        exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
          (measure_mono hsub)
    linarith
  have hA_per : Function.Periodic A (2 * Real.pi) := fun θ => by
    have hd : deriv f₂ (θ + 2 * Real.pi) = deriv f₂ θ := by
      have h1 := deriv_comp_add_const f₂ (2 * Real.pi) θ
      have hfe : (fun x => f₂ (x + 2 * Real.pi)) = f₂ := funext hf₂_per
      rw [hfe] at h1; exact h1.symm
    simp [A, hd, hf₂_per θ]
  have hB_per : Function.Periodic B (2 * Real.pi) := fun θ => by
    have hd : deriv f₁ (θ + 2 * Real.pi) = deriv f₁ θ := by
      have h1 := deriv_comp_add_const f₁ (2 * Real.pi) θ
      have hfe : (fun x => f₁ (x + 2 * Real.pi)) = f₁ := funext hf₁_per
      rw [hfe] at h1; exact h1.symm
    simp [B, hd]
  have hAB_all : ∀ θ : ℝ, A θ = 0 ∧ B θ = 0 := fun θ => by
    let k := Int.floor (θ / (2 * Real.pi))
    let u := θ - (k : ℝ) * (2 * Real.pi)
    have hk1 : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ two_pi_pos).mp (Int.floor_le _)
    have hk2 : θ < ((k : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ two_pi_pos).mp (Int.lt_floor_add_one _)
    have hu : u ∈ Icc 0 (2 * Real.pi) := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    have hAu : A θ = A u := by
      have := hA_per.int_mul k u; dsimp [u] at this ⊢; rwa [sub_add_cancel] at this
    have hBu : B θ = B u := by
      have := hB_per.int_mul k u; dsimp [u] at this ⊢; rwa [sub_add_cancel] at this
    have hz := hAB0 u hu
    rw [← hAu, ← hBu] at hz
    exact ⟨by nlinarith [sq_nonneg (deriv f₂ θ + om * f₂ θ), sq_nonneg (deriv f₁ θ)],
           by nlinarith [sq_nonneg (deriv f₂ θ + om * f₂ θ), sq_nonneg (deriv f₁ θ)]⟩
  have hf₁_const : ∀ θ, f₁ θ = f₁ 0 := fun θ =>
    is_const_of_deriv_eq_zero
      (fun t => (hf₁_sm.contDiffAt.differentiableAt (by simp)))
      (fun t => sq_eq_zero_iff.mp (hAB_all t).2) θ 0
  have hf₂_zero : ∀ θ, f₂ θ = 0 := by
    have hd : ∀ t, HasDerivAt (fun s => Real.exp (om * s) * f₂ s) 0 t := fun t => by
      have h1 : HasDerivAt (fun s => Real.exp (om * s)) (Real.exp (om * t) * (om * 1)) t :=
        ((hasDerivAt_id' t).const_mul om).exp
      have h2 := (hf₂_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt (x := t)
      have heq := sq_eq_zero_iff.mp (hAB_all t).1
      refine (h1.mul h2).congr_deriv ?_
      have : deriv f₂ t = -om * f₂ t := by linarith
      rw [this]; ring
    have hc0 : ∀ t, Real.exp (om * t) * f₂ t = f₂ 0 := fun t => by
      simpa using is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
        (fun s => (hd s).deriv) t 0
    have h2pi := hc0 (2 * Real.pi)
    have hp0 := hf₂_per 0; rw [zero_add] at hp0
    rw [homL, hp0] at h2pi
    have hne1 : Real.exp L ≠ 1 := (Real.one_lt_exp_iff.mpr hL).ne'
    have hf₂0 : f₂ 0 = 0 := by
      by_contra h0; exact hne1 (mul_right_cancel₀ h0 (by linarith))
    intro θ
    exact (mul_eq_zero.mp ((hc0 θ).trans hf₂0)).resolve_left (Real.exp_pos _).ne'
  exact ⟨hf₁_const, hf₂_zero⟩

lemma bumpy_energy_second_deriv {om : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁_sm : ContDiff ℝ ∞ f₁) (hf₂_sm : ContDiff ℝ ∞ f₂) :
    let A : ℝ → ℝ := fun θ => (deriv f₂ θ + om * f₂ θ) ^ 2
    let B : ℝ → ℝ := fun θ => deriv f₁ θ ^ 2
    let gE : ℝ → ℝ := fun r => (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (r ^ 2 * Real.exp (-(2 * r * f₁ θ)) * A θ + (om + r * deriv f₁ θ) ^ 2)
    deriv (fun s => deriv (fun t => gE (s + t)) 0) 0 =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (A θ + B θ) := by
  intro A B gE
  have hA_c : Continuous A :=
    ((contDiff_deriv_top hf₂_sm).continuous.add (continuous_const.mul hf₂_sm.continuous)).pow 2
  have hB_c : Continuous B := (contDiff_deriv_top hf₁_sm).continuous.pow 2
  let H : ℝ → ℝ → ℝ := fun r θ =>
    r ^ 2 * Real.exp (-(2 * r * f₁ θ)) * A θ + (om + r * deriv f₁ θ) ^ 2
  let H' : ℝ → ℝ → ℝ := fun r θ =>
    (2 * r - 2 * r ^ 2 * f₁ θ) * Real.exp (-(2 * r * f₁ θ)) * A θ +
      2 * (om + r * deriv f₁ θ) * deriv f₁ θ
  let gE' : ℝ → ℝ := fun s => (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), H' s θ
  have hH'_c : Continuous (fun p : ℝ × ℝ => H' p.1 p.2) := by
    have cr : Continuous (fun p : ℝ × ℝ => p.1) := continuous_fst
    have cf1 : Continuous (fun p : ℝ × ℝ => f₁ p.2) := hf₁_sm.continuous.comp continuous_snd
    have cdf1 : Continuous (fun p : ℝ × ℝ => deriv f₁ p.2) :=
      (contDiff_deriv_top hf₁_sm).continuous.comp continuous_snd
    have cA : Continuous (fun p : ℝ × ℝ => A p.2) := hA_c.comp continuous_snd
    exact ((((continuous_const.mul cr).sub
      ((continuous_const.mul (cr.pow 2)).mul cf1)).mul
        (Real.continuous_exp.comp (((continuous_const.mul cr).mul cf1).neg))).mul cA).add
      ((continuous_const.mul (continuous_const.add (cr.mul cdf1))).mul cdf1)
  have hgE_d1 : ∀ s, deriv (fun t => gE (s + t)) 0 = gE' s := fun s => by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := s - 1) (b := s + 1) |>.prod
      (isCompact_uIcc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
      hH'_c.continuousOn
    have hhd : HasDerivAt (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), H r θ)
        (∫ θ in (0 : ℝ)..(2 * Real.pi), H' s θ) s := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Metric.ball s 1) (bound := fun _ => M) (Metric.ball_mem_nhds s zero_lt_one)
        ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
      · exact Filter.Eventually.of_forall fun r => ((((continuous_const.mul
          (Real.continuous_exp.comp ((continuous_const.mul hf₁_sm.continuous).neg))).mul hA_c).add
          ((continuous_const.add (continuous_const.mul
            (contDiff_deriv_top hf₁_sm).continuous)).pow 2))).aestronglyMeasurable
      · exact ((((continuous_const.mul
          (Real.continuous_exp.comp ((continuous_const.mul hf₁_sm.continuous).neg))).mul hA_c).add
          ((continuous_const.add (continuous_const.mul
            (contDiff_deriv_top hf₁_sm).continuous)).pow 2))).intervalIntegrable _ _
      · exact (hH'_c.comp (Continuous.prodMk_right s)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun θ hθ r hr => hM (r, θ) ⟨?_, Set.uIoc_subset_uIcc hθ⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr; exact ⟨by linarith, by linarith⟩
      · refine Filter.Eventually.of_forall fun θ _ r _ => ?_
        have h1 : HasDerivAt (fun u : ℝ => u ^ 2 * Real.exp (-(2 * u * f₁ θ)))
            ((2 * r - 2 * r ^ 2 * f₁ θ) * Real.exp (-(2 * r * f₁ θ))) r := by
          have ha : HasDerivAt (fun u : ℝ => u ^ 2) (2 * r) r :=
            (hasDerivAt_pow 2 r).congr_deriv (by push_cast; ring)
          have hb : HasDerivAt (fun u : ℝ => Real.exp (-(2 * u * f₁ θ)))
              (Real.exp (-(2 * r * f₁ θ)) * (-(2 * f₁ θ))) r := by
            simpa [mul_comm, mul_left_comm] using
              ((((hasDerivAt_id' r).const_mul 2).mul_const (f₁ θ)).neg).exp
          exact (ha.mul hb).congr_deriv (by ring)
        have h2 : HasDerivAt (fun u : ℝ => (om + u * deriv f₁ θ) ^ 2)
            (2 * (om + r * deriv f₁ θ) * deriv f₁ θ) r := by
          have hc : HasDerivAt (fun u : ℝ => om + u * deriv f₁ θ) (deriv f₁ θ) r := by
            simpa using ((hasDerivAt_id' r).mul_const (deriv f₁ θ)).const_add om
          exact (hc.pow 2).congr_deriv (by push_cast; ring)
        exact (h1.mul_const (A θ)).add h2
    have hd_gE' : HasDerivAt gE (gE' s) (s + (0 : ℝ)) := by
      rw [add_zero]; exact hhd.const_mul (1 / (2 * Real.pi))
    have hd_sh : HasDerivAt (fun t : ℝ => s + t) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add s
    exact ((hd_gE'.comp (0 : ℝ) hd_sh).congr_deriv (mul_one _)).deriv
  let H'' : ℝ → ℝ → ℝ := fun r θ =>
    ((2 - 4 * r * f₁ θ) - 2 * f₁ θ * (2 * r - 2 * r ^ 2 * f₁ θ)) *
      Real.exp (-(2 * r * f₁ θ)) * A θ + 2 * B θ
  have hH''_c : Continuous (fun p : ℝ × ℝ => H'' p.1 p.2) := by
    have cr : Continuous (fun p : ℝ × ℝ => p.1) := continuous_fst
    have cf1 : Continuous (fun p : ℝ × ℝ => f₁ p.2) := hf₁_sm.continuous.comp continuous_snd
    have cA : Continuous (fun p : ℝ × ℝ => A p.2) := hA_c.comp continuous_snd
    have cB : Continuous (fun p : ℝ × ℝ => B p.2) := hB_c.comp continuous_snd
    exact (((((continuous_const.sub ((continuous_const.mul cr).mul cf1)).sub
      ((continuous_const.mul cf1).mul ((continuous_const.mul cr).sub
        ((continuous_const.mul (cr.pow 2)).mul cf1)))).mul
        (Real.continuous_exp.comp (((continuous_const.mul cr).mul cf1).neg))).mul cA).add (continuous_const.mul cB))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.prod
    (isCompact_uIcc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
    hH''_c.continuousOn
  have hhd2 : HasDerivAt (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), H' r θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), H'' 0 θ) 0 := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball 0 1) (bound := fun _ => M) (Metric.ball_mem_nhds 0 zero_lt_one)
      ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · exact Filter.Eventually.of_forall fun r =>
        (hH'_c.comp (Continuous.prodMk_right r)).aestronglyMeasurable
    · exact (hH'_c.comp (Continuous.prodMk_right 0)).intervalIntegrable _ _
    · exact (hH''_c.comp (Continuous.prodMk_right 0)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun θ hθ r hr => hM (r, θ) ⟨?_, Set.uIoc_subset_uIcc hθ⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hr; exact ⟨by linarith, by linarith⟩
    · refine Filter.Eventually.of_forall fun θ _ r _ => ?_
      have hp1 : HasDerivAt (fun u : ℝ => 2 * u - 2 * u ^ 2 * f₁ θ) (2 - 4 * r * f₁ θ) r := by
        have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * r) r :=
          (hasDerivAt_pow 2 r).congr_deriv (by push_cast; ring)
        exact (((hasDerivAt_id' r).const_mul 2).sub
          ((hsq.const_mul 2).mul_const (f₁ θ))).congr_deriv (by ring)
      have hp2 : HasDerivAt (fun u : ℝ => Real.exp (-(2 * u * f₁ θ)))
          (Real.exp (-(2 * r * f₁ θ)) * (-(2 * f₁ θ))) r := by
        simpa [mul_comm, mul_left_comm] using
          ((((hasDerivAt_id' r).const_mul 2).mul_const (f₁ θ)).neg).exp
      have hp3 : HasDerivAt (fun u : ℝ => 2 * (om + u * deriv f₁ θ) * deriv f₁ θ) (2 * B θ) r := by
        exact (((((hasDerivAt_id' r).mul_const (deriv f₁ θ)).const_add om).const_mul 2).mul_const
          (deriv f₁ θ)).congr_deriv (by dsimp only [B]; ring)
      exact (((hp1.mul hp2).mul_const (A θ)).add hp3).congr_deriv (by dsimp only [H'']; ring)
  rw [show (fun s => deriv (fun t => gE (s + t)) 0) = gE' from funext hgE_d1,
    (hhd2.const_mul (1 / (2 * Real.pi))).deriv]
  have h0s : ∀ θ, H'' 0 θ = 2 * (A θ + B θ) := fun θ => by simp [H'']; ring
  simp_rw [h0s, intervalIntegral.integral_const_mul]
  field_simp [Real.pi_pos.ne']

lemma hypMetric_isBumpy : IsBumpyMetric (𝓡 2) hypMetric := by
  intro γ ⟨⟨hper, hγ_sm⟩, ⟨θ_nz, hnz⟩, hcrit⟩ J ⟨⟨Γ₁, hΓ₁_0, hΓ₁_var, hΓ₁_J⟩, hhess⟩
  obtain ⟨c, hc_sm, hc_H, hc_eq, hdeck⟩ := lift_smooth_curve hγ_sm
  obtain ⟨q, hq, hc_per⟩ := hdeck hper
  let g := qToSL2 q hq.1
  have hcrit_c : ∀ (C : ℝ → ℝ → E 2),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => C p.1 p.2) →
      (∀ s θ, C s θ ∈ H2Set) →
      (∀ s θ, C s (θ + 2 * Real.pi) = g.act (C s θ)) →
      (∀ θ, C 0 θ = c θ) →
      deriv (fun s => (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), h2Inner (C s θ) (deriv (C s) θ) (deriv (C s) θ)) 0 = 0 := by
    intro C hC_sm hC_H hC_per hC0
    let Γ : ℝ → ℝ → HypSurf := fun s θ => qmkE (C s θ)
    have hΓ : IsSmoothVariation (𝓡 2) γ Γ := by
      refine ⟨fun p => (qmkE_contMDiffAt (hC_H p.1 p.2)).comp p hC_sm.contDiffAt.contMDiffAt,
        fun s θ => by show qmkE (C s (θ + 2 * Real.pi)) = qmkE (C s θ); rw [hC_per, qmkE_act q hq (hC_H s θ)],
        fun θ => by show qmkE (C 0 θ) = γ θ; rw [hC0, hc_eq]⟩
    have := hcrit Γ hΓ
    have heq_E : ∀ s, loopEnergy (𝓡 2) hypMetric (Γ s) = (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), h2Inner (C s θ) (deriv (C s) θ) (deriv (C s) θ) :=
      fun s => loopEnergy_qmkE_comp (hC_sm.comp (ContDiff.prodMk contDiff_const contDiff_id))
        (hC_H s)
    simpa [heq_E] using this
  have hode := closedGeodesic_h2_ode hc_sm hc_H hc_per hcrit_c
  let spd : ℝ → ℝ := fun θ => h2Inner (c θ) (deriv c θ) (deriv c θ)
  have hcx : ∀ θ, deriv c θ 0 = deriv (fun t => c t 0) θ := fun θ =>
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt θ
      (hc_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv).symm
  have hcy : ∀ θ, deriv c θ 1 = deriv (fun t => c t 1) θ := fun θ =>
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt θ
      (hc_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv).symm
  have hspd_const : ∀ θ, spd θ = spd θ_nz := by
    have hderiv0 : ∀ θ, HasDerivAt spd 0 θ := fun θ => by
      have hx_s : ContDiff ℝ ∞ (fun t => c t 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hc_sm
      have hy_s : ContDiff ℝ ∞ (fun t => c t 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hc_sm
      have hdx := ((contDiff_deriv_top hx_s).contDiffAt.differentiableAt (by simp)).hasDerivAt (x := θ)
      have hdy := ((contDiff_deriv_top hy_s).contDiffAt.differentiableAt (by simp)).hasDerivAt (x := θ)
      have hy := (hy_s.contDiffAt.differentiableAt (by simp)).hasDerivAt (x := θ)
      have hy_ne : c θ 1 ≠ 0 := (hc_H θ).ne'
      have hfn : spd = fun t =>
          (deriv (fun s => c s 0) t ^ 2 + deriv (fun s => c s 1) t ^ 2) / (c t 1) ^ 2 := by
        funext t; simp [spd, h2Inner, hcx, hcy, sq]
      rw [hfn]
      refine (((hdx.pow 2).add (hdy.pow 2)).div (hy.pow 2) (pow_ne_zero 2 hy_ne)).congr_deriv ?_
      rcases hode θ with ⟨ex, ey⟩
      simp only [Pi.add_apply, Pi.pow_apply]; push_cast; simp only [pow_one]
      rw [ex, ey]
      have hy_ne' : (c θ).ofLp 1 ≠ 0 := hy_ne
      field_simp [hy_ne']; ring
    intro θ
    exact is_const_of_deriv_eq_zero (fun t => (hderiv0 t).differentiableAt)
      (fun t => (hderiv0 t).deriv) θ θ_nz
  have hspd_pos : 0 < spd θ_nz := by
    have hvel : loopVel (𝓡 2) γ θ_nz = dproj (c θ_nz) (deriv c θ_nz) := by
      rw [show γ = fun t => qmkE (c t) from funext (fun t => (hc_eq t).symm)]
      exact loopVel_qmkE_comp hc_sm hc_H θ_nz
    have hne : deriv c θ_nz ≠ 0 := by
      intro h0; apply hnz
      have : (show E 2 from loopVel (𝓡 2) γ θ_nz) = 0 := by rw [hvel, h0, map_zero]; rfl
      exact this
    have : 0 < (deriv c θ_nz 0) ^ 2 + (deriv c θ_nz 1) ^ 2 := by
      by_cases h0 : deriv c θ_nz 0 = 0
      · have h1 : deriv c θ_nz 1 ≠ 0 := fun h1 => hne (by ext i; fin_cases i; exact h0; exact h1)
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    dsimp [spd, h2Inner]; simp only [← sq]; exact div_pos this (sq_pos_of_pos (hc_H θ_nz))
  have hq_ne : q ≠ qOne := by
    rintro rfl
    have hc_2pi : Function.Periodic (fun t => c t 1) (2 * Real.pi) := fun t => by
      have := hc_per t; rw [qToSL2_one, SL2.one_act (hc_H t)] at this; exact congrArg (fun v : E 2 => v 1) this
    obtain ⟨t₀, ht₀⟩ := periodic_exists_global_min hc_2pi
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hc_sm.continuous) two_pi_pos
    have hy_s : ContDiff ℝ ∞ (fun t => c t 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hc_sm
    have hy' : deriv (fun t => c t 1) t₀ = 0 :=
      IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall ht₀)
    have hy'' : 0 ≤ deriv (deriv (fun t => c t 1)) t₀ := second_deriv_nonneg_of_isMinOn hy_s ht₀
    rw [(hode t₀).2, hy'] at hy''
    have hx'2 : deriv (fun t => c t 0) t₀ ^ 2 ≤ 0 := by
      have := mul_nonneg hy'' (show 0 < c t₀ 1 from hc_H t₀).le
      rw [div_mul_cancel₀ _ (hc_H t₀).ne'] at this; linarith
    have hx' : deriv (fun t => c t 0) t₀ = 0 := by nlinarith [sq_nonneg (deriv (fun t => c t 0) t₀)]
    have h0 : spd t₀ = 0 := by simp [spd, h2Inner, hcx, hcy, hx', hy']
    rw [hspd_const t₀] at h0; linarith
  have htr4 : 4 ≤ |g.a + g.d| := inGamma_abs_trace_ge_four hq hq_ne
  obtain ⟨g', hg'_act, hg'_tr⟩ :
      ∃ g' : SL2, (∀ z ∈ H2Set, g'.act z = g.act z) ∧ 2 < g'.a + g'.d := by
    by_cases hp : 0 ≤ g.a + g.d
    · rw [abs_of_nonneg hp] at htr4; exact ⟨g, fun _ _ => rfl, by linarith⟩
    · rw [abs_of_neg (lt_of_not_ge hp)] at htr4
      exact ⟨g.neg, fun z hz => g.neg_act hz, by dsimp [SL2.neg]; linarith⟩
  obtain ⟨h, L, hL, hdiag⟩ := g'.exists_conj_diag_of_trace_gt_two hg'_tr
  set dM : SL2 := ⟨Real.exp (L / 2), 0, 0, Real.exp (-(L / 2)), by rw [← Real.exp_add]; simp⟩
  have hdM_act : ∀ z : E 2, dM.act z = Real.exp L • z := fun z => by
    have hden : dM.denSq z = Real.exp (-L) := by
      dsimp [SL2.denSq, dM]; simp [← Real.exp_nat_mul]; ring
    have h0 : (dM.act z) 0 = Real.exp L * z 0 := by
      rw [SL2.act_re, hden]; dsimp [dM]
      simp only [mul_zero, zero_mul, zero_add, add_zero]
      rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]
      calc Real.exp (L / 2) * z 0 * Real.exp (-(L / 2)) * Real.exp L
          = (Real.exp (L / 2) * Real.exp (-(L / 2))) * Real.exp L * z 0 := by ring
        _ = Real.exp L * z 0 := by rw [← Real.exp_add]; simp
    have h1 : (dM.act z) 1 = Real.exp L * z 1 := by
      rw [SL2.act_im, hden, div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm]
    refine PiLp.ext fun i => ?_
    fin_cases i
    · simpa using h0
    · simpa using h1
  let ch : ℝ → E 2 := fun θ => h.act (c θ)
  have hch_sm : ContDiff ℝ ∞ ch := by
    rw [contDiff_iff_contDiffAt]; intro θ
    have ha : ContDiffAt ℝ ∞ h.act (c θ) :=
      (h.act_contDiffOn _ (hc_H θ)).contDiffAt (isOpen_H2Set.mem_nhds (hc_H θ))
    exact ha.comp θ hc_sm.contDiffAt
  have hch_H : ∀ θ, ch θ ∈ H2Set := fun θ => h.act_pos (hc_H θ)
  have hch_per : ∀ θ, ch (θ + 2 * Real.pi) = dM.act (ch θ) := fun θ => by
    dsimp [ch]
    have hhg : h.mul g' = dM.mul h := by
      rw [← hdiag, SL2.mul_assoc, SL2.inv_mul, SL2.mul_one]
    rw [hc_per, ← hg'_act _ (hc_H θ), ← SL2.mul_act _ _ (hc_H θ), hhg,
      SL2.mul_act _ _ (hc_H θ)]
  have hch_ode := closedGeodesic_h2_ode hch_sm hch_H hch_per (by
    intro C hC_sm hC_H hC_per hC0
    let C' : ℝ → ℝ → E 2 := fun s θ => h.inv.act (C s θ)
    have hC'_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => C' p.1 p.2) := by
      rw [contDiff_iff_contDiffAt]; intro p
      have ha : ContDiffAt ℝ ∞ h.inv.act (C p.1 p.2) :=
        (h.inv.act_contDiffOn _ (hC_H p.1 p.2)).contDiffAt (isOpen_H2Set.mem_nhds (hC_H p.1 p.2))
      have hb : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => C q.1 q.2) p := hC_sm.contDiffAt
      exact ContDiffAt.comp (g := h.inv.act) (f := fun q : ℝ × ℝ => C q.1 q.2) p ha hb
    have hC'_per : ∀ s θ, C' s (θ + 2 * Real.pi) = g.act (C' s θ) := fun s θ => by
      dsimp [C']
      rw [hC_per, ← hdiag, ← hg'_act _ (h.inv.act_pos (hC_H s θ)),
        ← SL2.mul_act _ _ (hC_H s θ), ← SL2.mul_assoc, ← SL2.mul_assoc,
        SL2.inv_mul, SL2.one_mul, SL2.mul_act _ _ (hC_H s θ)]
    have hC'0 : ∀ θ, C' 0 θ = c θ := fun θ => by
      dsimp [C']; rw [hC0]; dsimp [ch]
      rw [← SL2.mul_act _ _ (hc_H θ), SL2.inv_mul, SL2.one_act (hc_H θ)]
    have heq_int : ∀ s, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        h2Inner (C' s θ) (deriv (C' s) θ) (deriv (C' s) θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          h2Inner (C s θ) (deriv (C s) θ) (deriv (C s) θ) := fun s => by
      have hCs : ContDiff ℝ ∞ (C s) := hC_sm.comp (ContDiff.prodMk contDiff_const contDiff_id)
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hd : deriv (C' s) θ = h.inv.dact (C s θ) (deriv (C s) θ) :=
        ((h.inv.hasFDerivAt_act (hC_H s θ)).comp_hasDerivAt θ
          (hCs.contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv
      rw [hd]; exact h2Inner_dact h.inv (hC_H s θ) _ _
    simpa [heq_int] using hcrit_c C' hC'_sm (fun s θ => h.inv.act_pos (hC_H s θ)) hC'_per hC'0)
  have hch_spd : ∀ θ, h2Inner (ch θ) (deriv ch θ) (deriv ch θ) = spd θ_nz := fun θ => by
    have hd : deriv ch θ = h.dact (c θ) (deriv c θ) :=
      ((h.hasFDerivAt_act (hc_H θ)).comp_hasDerivAt θ
        (hc_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv
    rw [hd, h2Inner_dact h (hc_H θ)]; exact hspd_const θ
  let xh : ℝ → ℝ := fun θ => ch θ 0
  let yh : ℝ → ℝ := fun θ => ch θ 1
  have hxh_sm : ContDiff ℝ ∞ xh := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hch_sm
  have hyh_sm : ContDiff ℝ ∞ yh := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hch_sm
  have hchx : ∀ θ, deriv ch θ 0 = deriv xh θ := fun θ =>
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt θ
      (hch_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv).symm
  have hchy : ∀ θ, deriv ch θ 1 = deriv yh θ := fun θ =>
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt θ
      (hch_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv).symm
  let rFn : ℝ → ℝ := fun θ => xh θ / yh θ
  have hr_sm : ContDiff ℝ ∞ rFn := hxh_sm.div hyh_sm (fun θ => (hch_H θ).ne')
  have hr_per : Function.Periodic rFn (2 * Real.pi) := fun θ => by
    have hp := hch_per θ; rw [hdM_act] at hp
    have hx1 : xh (θ + 2 * Real.pi) = Real.exp L * xh θ := congrArg (fun v : E 2 => v 0) hp
    have hy1 : yh (θ + 2 * Real.pi) = Real.exp L * yh θ := congrArg (fun v : E 2 => v 1) hp
    dsimp [rFn]; rw [hx1, hy1, mul_div_mul_left _ _ (Real.exp_pos L).ne']
  have hr_ode : ∀ θ, deriv (deriv rFn) θ = spd θ_nz * rFn θ := fun θ => by
    have hdr : ∀ t, HasDerivAt rFn
        ((deriv xh t * yh t - xh t * deriv yh t) / yh t ^ 2) t := fun t =>
      ((hxh_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt.div
        (hyh_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt (hch_H t).ne')
    have hdr_eq : deriv rFn = fun t => (deriv xh t * yh t - xh t * deriv yh t) / yh t ^ 2 :=
      funext fun t => (hdr t).deriv
    rw [hdr_eq]
    have dx1 := (hxh_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt (x := θ)
    have dy1 := (hyh_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt (x := θ)
    have dx2 := ((contDiff_deriv_top hxh_sm).contDiffAt.differentiableAt (by simp)).hasDerivAt (x := θ)
    have dy2 := ((contDiff_deriv_top hyh_sm).contDiffAt.differentiableAt (by simp)).hasDerivAt (x := θ)
    have hy_ne : yh θ ≠ 0 := (hch_H θ).ne'
    have hdd : deriv (fun t => (deriv xh t * yh t - xh t * deriv yh t) / yh t ^ 2) θ = _ := (((dx2.mul dy1).sub (dx1.mul dy2)).div (dy1.pow 2) (pow_ne_zero 2 hy_ne)).deriv
    rw [hdd]
    rcases hch_ode θ with ⟨ex, ey⟩
    change deriv (deriv xh) θ = _ at ex; change deriv (deriv yh) θ = _ at ey
    have hsp : (deriv xh θ ^ 2 + deriv yh θ ^ 2) / yh θ ^ 2 = spd θ_nz := by
      have := hch_spd θ; simp only [h2Inner, hchx, hchy, ← sq] at this; exact this
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, rFn]
    push_cast; simp only [pow_one]; rw [ex, ey, ← hsp]
    change ((2 * deriv xh θ * deriv yh θ / yh θ * yh θ + deriv xh θ * deriv yh θ -
        (deriv xh θ * deriv yh θ + xh θ * ((deriv yh θ ^ 2 - deriv xh θ ^ 2) / yh θ))) * yh θ ^ 2 -
        (deriv xh θ * yh θ - xh θ * deriv yh θ) * (2 * yh θ * deriv yh θ)) /
        (yh θ ^ 2) ^ 2 =
      (deriv xh θ ^ 2 + deriv yh θ ^ 2) / yh θ ^ 2 * (xh θ / yh θ)
    field_simp [hy_ne]; ring
  have hxh_zero : ∀ θ, xh θ = 0 := by
    obtain ⟨t_min, hmin⟩ := periodic_exists_global_min hr_per hr_sm.continuous two_pi_pos
    have hge := second_deriv_nonneg_of_isMinOn hr_sm hmin
    rw [hr_ode t_min] at hge
    have hr_lo : 0 ≤ rFn t_min := nonneg_of_mul_nonneg_right hge hspd_pos
    obtain ⟨t_max, hmax⟩ := periodic_exists_global_min
      (show Function.Periodic (fun t => -rFn t) (2 * Real.pi) from fun t => by simp [hr_per t])
      hr_sm.continuous.neg two_pi_pos
    have hle := second_deriv_nonneg_of_isMinOn hr_sm.neg hmax
    have hneg_dd : deriv (deriv (fun t => -rFn t)) t_max = -deriv (deriv rFn) t_max := by
      have : deriv (fun t => -rFn t) = fun t => -deriv rFn t := funext fun t => deriv.neg
      rw [this]; exact deriv.neg
    rw [hneg_dd, hr_ode t_max] at hle
    have hr_hi : rFn t_max ≤ 0 := by nlinarith [hspd_pos]
    intro θ
    have h1 : 0 ≤ rFn θ := hr_lo.trans (hmin θ)
    have h2 : rFn θ ≤ 0 := (neg_le_neg_iff.mp (hmax θ)).trans hr_hi
    have hr0 : rFn θ = 0 := le_antisymm h2 h1
    exact (div_eq_zero_iff.mp hr0).resolve_right (hch_H θ).ne'
  let om : ℝ := L / (2 * Real.pi)
  have hom_pos : 0 < om := div_pos hL two_pi_pos
  let y₀ : ℝ := yh 0
  have hy₀_pos : 0 < y₀ := hch_H 0
  have hyh_eq : ∀ θ, yh θ = y₀ * Real.exp (om * θ) := by
    let lFn : ℝ → ℝ := fun θ => Real.log (yh θ)
    have hdl : ∀ θ, HasDerivAt lFn (deriv yh θ / yh θ) θ := fun θ =>
      (hyh_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt.log (hch_H θ).ne'
    have hddl : ∀ θ, HasDerivAt (fun t => deriv yh t / yh t) 0 θ := fun θ => by
      have dy1 := (hyh_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt (x := θ)
      have dy2 := ((contDiff_deriv_top hyh_sm).contDiffAt.differentiableAt (by simp)).hasDerivAt (x := θ)
      have hy_ne : yh θ ≠ 0 := (hch_H θ).ne'
      refine (dy2.div dy1 hy_ne).congr_deriv ?_
      have ey : deriv (deriv yh) θ = (deriv yh θ ^ 2 - deriv xh θ ^ 2) / yh θ := (hch_ode θ).2
      have hdx0 : deriv xh θ = 0 := by rw [funext hxh_zero, deriv_const]
      rw [ey, hdx0]; field_simp [hy_ne]; ring
    have hconst : ∀ θ, deriv yh θ / yh θ = deriv yh 0 / yh 0 := fun θ =>
      is_const_of_deriv_eq_zero (fun t => (hddl t).differentiableAt)
        (fun t => (hddl t).deriv) θ 0
    set α := deriv yh 0 / yh 0
    have hlin : ∀ θ, lFn θ - α * θ = lFn 0 := fun θ => by
      have hd : ∀ t, HasDerivAt (fun s => lFn s - α * s) 0 t := fun t => by
        have hsub : HasDerivAt (fun s => lFn s - α * s) (deriv yh t / yh t - α * 1) t :=
          (hdl t).sub ((hasDerivAt_id' t).const_mul α)
        rw [hconst t] at hsub; simpa using hsub
      simpa using is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
        (fun t => (hd t).deriv) θ 0
    have hα : α = om := by
      have h1 := hlin (2 * Real.pi)
      have hy2 : yh (2 * Real.pi) = Real.exp L * yh 0 := by
        have := congrArg (fun v : E 2 => v 1) (hch_per 0)
        rw [zero_add, hdM_act] at this; exact this
      dsimp [lFn] at h1
      rw [hy2, Real.log_mul (Real.exp_pos L).ne' hy₀_pos.ne', Real.log_exp] at h1
      dsimp [om]; field_simp [two_pi_pos.ne']; linarith
    intro θ
    have h1 := hlin θ; rw [hα] at h1
    have h2 : Real.log (yh θ) = Real.log y₀ + om * θ := by dsimp [lFn, y₀] at h1 ⊢; linarith
    rw [← Real.exp_log (show 0 < yh θ from hch_H θ), h2, Real.exp_add, Real.exp_log hy₀_pos]
  let Jh : ℝ → E 2 := fun θ => h.dact (c θ) (dprojInv (c θ) ((hc_eq θ).symm ▸ J θ))
  let f₂ : ℝ → ℝ := fun θ => Jh θ 0 / yh θ
  let f₁ : ℝ → ℝ := fun θ => Jh θ 1 / yh θ
  have hJh_sm : ContDiff ℝ ∞ Jh := by
    rw [contDiff_iff_contDiffAt]; intro θ₀
    obtain ⟨r, hr⟩ := exists_goodBall ⟨c θ₀, hc_H θ₀⟩
    let e := surfChart (c θ₀) r hr
    have hΓ1_sm := hΓ₁_var.1
    have hmem0 : Γ₁ 0 θ₀ ∈ e.source := by
      rw [hΓ₁_0, ← hc_eq θ₀, qmkE_of_mem (hc_H θ₀)]
      exact surfChart_mem (c θ₀) r hr (Metric.mem_ball_self hr.1)
    have he_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => e (Γ₁ p.1 p.2)) (0, θ₀) :=
      ((contMDiffAt_of_mem_maximalAtlas (surfChart_mem_maximalAtlas (c θ₀) r hr) hmem0).comp
        (0, θ₀) (hΓ1_sm (0, θ₀))).contDiffAt
    have hps_sm : ContDiffAt ℝ ∞ (fun θ => deriv (fun s => e (Γ₁ s θ)) 0) θ₀ := by
      have hf' : ContDiffAt ℝ ∞ (fderiv ℝ (fun p : ℝ × ℝ => e (Γ₁ p.1 p.2))) (0, θ₀) :=
        he_cd.fderiv_right (by simp)
      have hinl : ContDiff ℝ ∞ (fun θ : ℝ => ((0 : ℝ), θ)) :=
        ContDiff.prodMk contDiff_const contDiff_id
      have hclm : ContDiffAt ℝ ∞
          (fun θ => fderiv ℝ (fun p : ℝ × ℝ => e (Γ₁ p.1 p.2)) (0, θ) (1, 0)) θ₀ :=
        (hf'.comp θ₀ hinl.contDiffAt).clm_apply contDiffAt_const
      refine hclm.congr_of_eventuallyEq ?_
      have hopen : (fun p : ℝ × ℝ => Γ₁ p.1 p.2) ⁻¹' e.source ∈ 𝓝 (0, θ₀) :=
        hΓ1_sm.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hmem0)
      obtain ⟨ε, hε0, hε⟩ := Metric.mem_nhds_iff.mp hopen
      filter_upwards [Metric.ball_mem_nhds θ₀ hε0] with θ hθ
      have hmem' : (0, θ) ∈ (fun p : ℝ × ℝ => Γ₁ p.1 p.2) ⁻¹' e.source :=
        hε (by rw [Metric.mem_ball, Prod.dist_eq]; simp [show dist θ θ₀ < ε from hθ])
      have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => e (Γ₁ p.1 p.2)) (0, θ) :=
        (((contMDiffAt_of_mem_maximalAtlas (surfChart_mem_maximalAtlas (c θ₀) r hr) hmem').comp
          (0, θ) (hΓ1_sm (0, θ))).contDiffAt).differentiableAt (by simp)
      have hpr : HasDerivAt (fun s : ℝ => (s, θ)) (1, 0) 0 :=
        (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) θ)
      exact (hd.hasFDerivAt.comp_hasDerivAt 0 hpr).deriv
    have hps_eq : (fun θ => dprojInv (c θ) ((hc_eq θ).symm ▸ J θ)) =ᶠ[𝓝 θ₀]
        (fun θ => deriv (fun s => e (Γ₁ s θ)) 0) := by
      filter_upwards [hc_sm.continuous.continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr.1))] with θ hθ
      have hmem : qmkE (c θ) ∈ e.source := by
        rw [qmkE_of_mem (hc_H θ)]; exact surfChart_mem (c θ₀) r hr hθ
      have he_md : MDifferentiableAt (𝓡 2) (𝓡 2) e (qmkE (c θ)) :=
        (contMDiffAt_of_mem_maximalAtlas (surfChart_mem_maximalAtlas (c θ₀) r hr)
          hmem).mdifferentiableAt (by simp)
      have hev : e ∘ qmkE =ᶠ[𝓝 (c θ)] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hθ] with w hw
        show e (qmkE w) = w; rw [qmkE_of_mem (hr.2.1 hw), surfChart_apply (c θ₀) r hr hw]
      have hdinv : dprojInv (c θ) = mfderiv (𝓡 2) (𝓡 2) e (qmkE (c θ)) := by
        have hc1 : (mfderiv (𝓡 2) (𝓡 2) e (qmkE (c θ))).comp (dproj (c θ)) =
            ContinuousLinearMap.id ℝ (E 2) := by
          have hmc := mfderiv_comp (c θ) he_md
            ((qmkE_contMDiffAt (hc_H θ)).mdifferentiableAt (by simp))
          rw [hev.mfderiv_eq, mfderiv_id] at hmc
          exact hmc.symm
        symm
        ext v
        have hdv : dproj (c θ) (dprojInv (c θ) v) = v := dproj_dprojInv (hc_H θ) v
        have hcv : mfderiv (𝓡 2) (𝓡 2) e (qmkE (c θ)) (dproj (c θ) (dprojInv (c θ) v)) =
            dprojInv (c θ) v := DFunLike.congr_fun hc1 (dprojInv (c θ) v)
        rwa [hdv] at hcv
      rw [hdinv, ← hΓ₁_J θ]
      have hs_sm : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (fun s => Γ₁ s θ) :=
        show ContMDiff 𝓘(ℝ) (𝓡 2) ∞ ((fun p : ℝ × ℝ => Γ₁ p.1 p.2) ∘ fun s => (s, θ)) from
          hΓ1_sm.comp ((contDiff_id.prodMk (contDiff_const (c := θ))).contMDiff)
      have h0eq : Γ₁ 0 θ = qmkE (c θ) := (hΓ₁_0 θ).trans (hc_eq θ).symm
      have he_md' : MDifferentiableAt (𝓡 2) (𝓡 2) e (Γ₁ 0 θ) := h0eq.symm ▸ he_md
      have hcomp := DFunLike.congr_fun
        (mfderiv_comp (0 : ℝ) he_md' ((hs_sm 0).mdifferentiableAt (by simp))) (1 : ℝ)
      have hder : mfderiv 𝓘(ℝ) (𝓡 2) (e ∘ fun s => Γ₁ s θ) 0 (1 : ℝ) =
          deriv (fun s => e (Γ₁ s θ)) 0 := by
        have hcd : ContDiffAt ℝ ∞ (fun s => e (Γ₁ s θ)) 0 :=
          ((contMDiffAt_of_mem_maximalAtlas (surfChart_mem_maximalAtlas (c θ₀) r hr)
            (h0eq.symm ▸ hmem)).comp 0 (hs_sm 0)).contDiffAt
        have h1 := DFunLike.congr_fun
          (hcd.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.hasMFDerivAt.mfderiv (1 : ℝ)
        exact h1.trans (one_smul ℝ _)
      refine Eq.trans ?_ hder
      refine Eq.trans ?_ hcomp.symm
      have hgen : ∀ (p₁ p₂ p₃ : HypSurf) (e₁ : p₂ = p₃) (e₂ : p₁ = p₂)
          (v : TangentSpace (𝓡 2) p₁),
          mfderiv (𝓡 2) (𝓡 2) e p₃ (e₁ ▸ (e₂ ▸ v)) = mfderiv (𝓡 2) (𝓡 2) e p₁ v := by
        rintro _ _ _ rfl rfl _; rfl
      exact hgen (Γ₁ 0 θ) (γ θ) (qmkE (c θ)) (hc_eq θ).symm (hΓ₁_0 θ) _
    have hu_sm : ContDiffAt ℝ ∞ (fun θ => dprojInv (c θ) ((hc_eq θ).symm ▸ J θ)) θ₀ :=
      hps_sm.congr_of_eventuallyEq hps_eq
    have p0 : ContDiff ℝ ∞ (fun b : E 2 => b 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have p1 : ContDiff ℝ ∞ (fun b : E 2 => b 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have c0 := p0.contDiffAt.comp θ₀ hc_sm.contDiffAt
    have c1 := p1.contDiffAt.comp θ₀ hc_sm.contDiffAt
    have u0 := p0.contDiffAt.comp θ₀ hu_sm
    have u1 := p1.contDiffAt.comp θ₀ hu_sm
    have hp := (contDiffAt_const (c := h.c).mul c0).add (contDiffAt_const (c := h.d))
    have hqv := contDiffAt_const (c := h.c).mul c1
    have hD := ((hp.pow 2).add (hqv.pow 2)).pow 2
    have hDne : (h.denSq (c θ₀)) ^ 2 ≠ 0 := pow_ne_zero 2 (h.denSq_pos (hc_H θ₀)).ne'
    have hal := ((hp.pow 2).sub (hqv.pow 2)).div hD hDne
    have hbe := ((contDiffAt_const (c := (2 : ℝ)).mul hp).mul hqv).neg.div hD hDne
    rw [contDiffAt_piLp]; intro i; fin_cases i
    · exact (hal.mul u0).sub (hbe.mul u1)
    · exact (hbe.mul u0).add (hal.mul u1)
  have hf₂_sm : ContDiff ℝ ∞ f₂ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hJh_sm).div hyh_sm (fun θ => (hch_H θ).ne')
  have hf₁_sm : ContDiff ℝ ∞ f₁ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hJh_sm).div hyh_sm (fun θ => (hch_H θ).ne')
  have hJ_per : ∀ θ, (J (θ + 2 * Real.pi) : E 2) = (J θ : E 2) := fun θ => by
    have hfn : (fun s => Γ₁ s (θ + 2 * Real.pi)) = (fun s => Γ₁ s θ) :=
      funext fun s => hΓ₁_var.2.1 s θ
    have h1 : (J (θ + 2 * Real.pi) : E 2) =
        ((mfderiv 𝓘(ℝ) (𝓡 2) (fun s => Γ₁ s (θ + 2 * Real.pi)) 0 (1 : ℝ) :
          TangentSpace (𝓡 2) (Γ₁ 0 (θ + 2 * Real.pi))) : E 2) :=
      (congrArg (fun v : TangentSpace (𝓡 2) _ => (v : E 2))
        (hΓ₁_J (θ + 2 * Real.pi))).symm.trans (cast_tangent_E2_val _ _)
    have h2 : (J θ : E 2) =
        ((mfderiv 𝓘(ℝ) (𝓡 2) (fun s => Γ₁ s θ) 0 (1 : ℝ) : TangentSpace (𝓡 2) (Γ₁ 0 θ)) : E 2) :=
      (congrArg (fun v : TangentSpace (𝓡 2) _ => (v : E 2))
        (hΓ₁_J θ)).symm.trans (cast_tangent_E2_val _ _)
    have hgen : ∀ (g₁ g₂ : ℝ → HypSurf), g₁ = g₂ →
        ((mfderiv 𝓘(ℝ) (𝓡 2) g₁ 0 (1 : ℝ) : TangentSpace (𝓡 2) (g₁ 0)) : E 2) =
        ((mfderiv 𝓘(ℝ) (𝓡 2) g₂ 0 (1 : ℝ) : TangentSpace (𝓡 2) (g₂ 0)) : E 2) := by
      rintro _ _ rfl; rfl
    exact h1.trans ((hgen _ _ hfn).trans h2.symm)
  have hJh_per : ∀ θ, Jh (θ + 2 * Real.pi) = Real.exp L • Jh θ := fun θ => by
    have hd_inv : dprojInv (c (θ + 2 * Real.pi)) ((hc_eq (θ + 2 * Real.pi)).symm ▸ J (θ + 2 * Real.pi)) =
        g.dact (c θ) (dprojInv (c θ) ((hc_eq θ).symm ▸ J θ)) := by
      have h1 := dprojInv_act q hq (hc_H θ) ((hc_eq θ).symm ▸ J θ)
      rw [← h1]
      have hsub : ∀ (a : E 2) (ha : a = g.act (c θ)) (w : TangentSpace (𝓡 2) (qmkE a))
          (w' : TangentSpace (𝓡 2) (qmkE (g.act (c θ)))),
          (w : E 2) = (w' : E 2) → dprojInv a w = dprojInv (g.act (c θ)) w' := by
        rintro _ rfl w w' hw; congr 1
      refine hsub _ (hc_per θ) _ _ ?_
      have hcast2 : ∀ {p q : HypSurf} (e : p = q) (u : TangentSpace (𝓡 2) p),
          (show E 2 from (e ▸ u : TangentSpace (𝓡 2) q)) = (show E 2 from u) := by
        rintro _ _ rfl _; rfl
      have h1 := hcast2 (hc_eq (θ + 2 * Real.pi)).symm (J (θ + 2 * Real.pi))
      have h2 : (show E 2 from J (θ + 2 * Real.pi)) = (show E 2 from J θ) := hJ_per θ
      have h3 := (hcast2 (hc_eq θ).symm (J θ)).symm
      exact h1.trans (h2.trans (h3.trans (hcast2 _ _).symm))
    dsimp only [Jh]; rw [hd_inv, hc_per θ]
    have hev : (h.act ∘ g.act) =ᶠ[𝓝 (c θ)] (fun w => Real.exp L • h.act w) := by
      filter_upwards [isOpen_H2Set.mem_nhds (hc_H θ)] with w hw
      dsimp only [Function.comp_def]
      have hhg : h.mul g' = dM.mul h := by
        rw [← hdiag, SL2.mul_assoc, SL2.inv_mul, SL2.mul_one]
      rw [← hg'_act w hw, ← SL2.mul_act _ _ hw, hhg, SL2.mul_act _ _ hw, hdM_act]
    have hlhs := ((h.hasFDerivAt_act (g.act_pos (hc_H θ))).comp (c θ)
      (g.hasFDerivAt_act (hc_H θ))).fderiv
    have hrhs := ((h.hasFDerivAt_act (hc_H θ)).const_smul (Real.exp L)).fderiv
    have heq_f := hlhs.symm.trans (hev.fderiv_eq.trans hrhs)
    exact DFunLike.congr_fun heq_f _
  have hf₂_per : Function.Periodic f₂ (2 * Real.pi) := fun θ => by
    have hy1 : yh (θ + 2 * Real.pi) = Real.exp L * yh θ := by
      rw [hyh_eq, hyh_eq]; dsimp [om]
      have : L / (2 * Real.pi) * (θ + 2 * Real.pi) = L + L / (2 * Real.pi) * θ := by
        field_simp [two_pi_pos.ne']; ring
      rw [this, Real.exp_add]; ring
    dsimp [f₂]; rw [hJh_per, hy1, PiLp.smul_apply, smul_eq_mul,
      mul_div_mul_left _ _ (Real.exp_pos L).ne']
  have hf₁_per : Function.Periodic f₁ (2 * Real.pi) := fun θ => by
    have hy1 : yh (θ + 2 * Real.pi) = Real.exp L * yh θ := by
      rw [hyh_eq, hyh_eq]; dsimp [om]
      have : L / (2 * Real.pi) * (θ + 2 * Real.pi) = L + L / (2 * Real.pi) * θ := by
        field_simp [two_pi_pos.ne']; ring
      rw [this, Real.exp_add]; ring
    dsimp [f₁]; rw [hJh_per, hy1, PiLp.smul_apply, smul_eq_mul,
      mul_div_mul_left _ _ (Real.exp_pos L).ne']
  let Ch : ℝ → ℝ → E 2 := fun r θ =>
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![r * f₂ θ * yh θ, yh θ * Real.exp (r * f₁ θ)]
  have hCh_H : ∀ r θ, Ch r θ ∈ H2Set := fun r θ =>
    mul_pos (show 0 < yh θ from hch_H θ) (Real.exp_pos _)
  have hCh_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Ch p.1 p.2) := by
    rw [contDiff_piLp]; intro i; fin_cases i
    · exact (contDiff_fst.mul (hf₂_sm.comp contDiff_snd)).mul (hyh_sm.comp contDiff_snd)
    · exact (hyh_sm.comp contDiff_snd).mul
        (Real.contDiff_exp.comp (contDiff_fst.mul (hf₁_sm.comp contDiff_snd)))
  have hCh_0 : ∀ θ, Ch 0 θ = ch θ := fun θ => by
    ext i; fin_cases i
    · change 0 * f₂ θ * yh θ = xh θ; rw [hxh_zero]; ring
    · change yh θ * Real.exp (0 * f₁ θ) = yh θ; simp
  have hCh_per : ∀ r θ, Ch r (θ + 2 * Real.pi) = dM.act (Ch r θ) := fun r θ => by
    rw [hdM_act]
    have hy1 : yh (θ + 2 * Real.pi) = Real.exp L * yh θ := by
      have := congrArg (fun v : E 2 => v 1) (hch_per θ); rwa [hdM_act] at this
    ext i; fin_cases i
    · change r * f₂ (θ + 2 * Real.pi) * yh (θ + 2 * Real.pi) = Real.exp L * (r * f₂ θ * yh θ)
      rw [hf₂_per θ, hy1]; ring
    · change yh (θ + 2 * Real.pi) * Real.exp (r * f₁ (θ + 2 * Real.pi)) =
        Real.exp L * (yh θ * Real.exp (r * f₁ θ))
      rw [hf₁_per θ, hy1]; ring
  let Γ₂ : ℝ → ℝ → ℝ → HypSurf := fun s t θ => qmkE (h.inv.act (Ch (s + t) θ))
  have hΓ₂_0 : ∀ θ, Γ₂ 0 0 θ = γ θ := fun θ => by
    dsimp [Γ₂]; rw [add_zero, hCh_0]; dsimp [ch]
    rw [← SL2.mul_act _ _ (hc_H θ), SL2.inv_mul, SL2.one_act (hc_H θ), hc_eq]
  have hΓ₂_var : IsSmoothTwoParamVariation (𝓡 2) γ Γ₂ := by
    refine ⟨?_, ?_, hΓ₂_0⟩
    · intro p
      have h1 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => Ch (q.1.1 + q.1.2) q.2) :=
        hCh_sm.comp (ContDiff.prodMk
          ((contDiff_fst.comp contDiff_fst).add (contDiff_snd.comp contDiff_fst)) contDiff_snd)
      have h2 : ContDiffAt ℝ ∞ h.inv.act (Ch (p.1.1 + p.1.2) p.2) :=
        (h.inv.act_contDiffOn _ (hCh_H _ _)).contDiffAt (isOpen_H2Set.mem_nhds (hCh_H _ _))
      exact (qmkE_contMDiffAt (h.inv.act_pos (hCh_H _ _))).comp p
        (h2.comp p h1.contDiffAt).contMDiffAt
    · intro s t θ
      dsimp [Γ₂]
      have : h.inv.act (Ch (s + t) (θ + 2 * Real.pi)) = g.act (h.inv.act (Ch (s + t) θ)) := by
        rw [hCh_per, ← hdiag, ← hg'_act _ (h.inv.act_pos (hCh_H _ _)),
          ← SL2.mul_act _ _ (hCh_H _ _), ← SL2.mul_assoc, ← SL2.mul_assoc,
          SL2.inv_mul, SL2.one_mul, SL2.mul_act _ _ (hCh_H _ _)]
      rw [this, qmkE_act q hq (h.inv.act_pos (hCh_H _ _))]
  have hΓ₂_J : ∀ θ, (hΓ₂_0 θ) ▸ mfderiv 𝓘(ℝ) (𝓡 2) (fun s => Γ₂ s 0 θ) 0 (1 : ℝ) = J θ := by
    intro θ
    have hdCh : HasDerivAt (fun s : ℝ => Ch s θ) (Jh θ) 0 := by
      have h0d : HasDerivAt (fun s : ℝ => s * f₂ θ * yh θ) (Jh θ 0) 0 :=
        (((hasDerivAt_id' (0 : ℝ)).mul_const (f₂ θ)).mul_const (yh θ)).congr_deriv
          (by dsimp only [f₂]; rw [one_mul, div_mul_cancel₀ _ (hch_H θ).ne'])
      have h1d : HasDerivAt (fun s : ℝ => yh θ * Real.exp (s * f₁ θ)) (Jh θ 1) 0 :=
        ((((hasDerivAt_id' (0 : ℝ)).mul_const (f₁ θ)).exp).const_mul (yh θ)).congr_deriv
          (by have hy0 : yh θ ≠ 0 := (hch_H θ).ne'; simp only [f₁, zero_mul, Real.exp_zero]; field_simp [hy0])
      have hp : HasDerivAt (fun s : ℝ => ![s * f₂ θ * yh θ, yh θ * Real.exp (s * f₁ θ)])
          ![Jh θ 0, Jh θ 1] 0 :=
        hasDerivAt_pi.mpr fun i => by fin_cases i; exact h0d; exact h1d
      refine (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
        0 hp)).congr_deriv ?_
      refine PiLp.ext fun i => ?_; fin_cases i <;> rfl
    have hdinv : HasDerivAt (fun s : ℝ => h.inv.act (Ch s θ))
        (dprojInv (c θ) ((hc_eq θ).symm ▸ J θ)) 0 := by
      refine ((h.inv.hasFDerivAt_act (hCh_H 0 θ)).comp_hasDerivAt 0 hdCh).congr_deriv ?_
      rw [hCh_0]; dsimp only [Jh, ch]
      have hev : h.inv.act ∘ h.act =ᶠ[𝓝 (c θ)] id := by
        filter_upwards [isOpen_H2Set.mem_nhds (hc_H θ)] with w hw
        dsimp only [Function.comp_def, id_eq]; exact (SL2.mul_act h.inv h hw).symm.trans (by rw [SL2.inv_mul, SL2.one_act hw])
      have hc1 := ((h.inv.hasFDerivAt_act (h.act_pos (hc_H θ))).comp (c θ)
        (h.hasFDerivAt_act (hc_H θ))).fderiv
      rw [hev.fderiv_eq, fderiv_id] at hc1
      exact (DFunLike.congr_fun hc1 _).symm
    have hvel := loopVel_qmkE_comp
      (show ContDiff ℝ ∞ (fun s : ℝ => h.inv.act (Ch s θ)) from by
        rw [contDiff_iff_contDiffAt]; intro s
        have ha : ContDiffAt ℝ ∞ h.inv.act (Ch s θ) :=
          (h.inv.act_contDiffOn _ (hCh_H s θ)).contDiffAt (isOpen_H2Set.mem_nhds (hCh_H s θ))
        have hb : ContDiffAt ℝ ∞ (fun t : ℝ => Ch t θ) s :=
          (hCh_sm.comp (contDiff_prodMk_left θ)).contDiffAt
        exact ContDiffAt.comp (g := h.inv.act) (f := fun t : ℝ => Ch t θ) s ha hb)
      (fun s => h.inv.act_pos (hCh_H s θ)) 0
    simp only [loopVel, hdinv.deriv] at hvel
    have hfn : (fun s => Γ₂ s 0 θ) = (fun s => qmkE (h.inv.act (Ch s θ))) := by
      funext s; simp [Γ₂]
    have hcast : ∀ {p₁ p₂ : HypSurf} (e : p₁ = p₂) (v : TangentSpace (𝓡 2) p₁),
        ((e ▸ v : TangentSpace (𝓡 2) p₂) : E 2) = (v : E 2) := by rintro _ _ rfl _; rfl
    apply cast_tangent_E2 (hΓ₂_0 θ)
    refine Eq.trans (b := (dproj (h.inv.act (Ch 0 θ))
        (dprojInv (c θ) ((hc_eq θ).symm ▸ J θ)) : E 2)) ?_ ?_
    · have hgen : ∀ (g₁ g₂ : ℝ → HypSurf), g₁ = g₂ →
          ((mfderiv 𝓘(ℝ) (𝓡 2) g₁ 0 (1 : ℝ) : TangentSpace (𝓡 2) (g₁ 0)) : E 2) =
          ((mfderiv 𝓘(ℝ) (𝓡 2) g₂ 0 (1 : ℝ) : TangentSpace (𝓡 2) (g₂ 0)) : E 2) := by
        rintro _ _ rfl; rfl
      exact (hgen _ _ hfn).trans (congrArg (fun v : TangentSpace (𝓡 2) _ => (v : E 2)) hvel)
    · have h0eq : h.inv.act (Ch 0 θ) = c θ := by
        rw [hCh_0]; dsimp [ch]; rw [← SL2.mul_act _ _ (hc_H θ), SL2.inv_mul, SL2.one_act (hc_H θ)]
      have hsub : ∀ (a : E 2), a = c θ →
          (dproj a (dprojInv (c θ) ((hc_eq θ).symm ▸ J θ)) : E 2) =
          (dproj (c θ) (dprojInv (c θ) ((hc_eq θ).symm ▸ J θ)) : E 2) := by
        rintro _ rfl; rfl
      exact (hsub _ h0eq).trans ((congrArg (fun v : TangentSpace (𝓡 2) _ => (v : E 2))
        (dproj_dprojInv (hc_H θ) _)).trans (cast_tangent_E2_val _ _))
  let gE : ℝ → ℝ := fun r => (1 / (2 * Real.pi)) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (r ^ 2 * Real.exp (-(2 * r * f₁ θ)) * (deriv f₂ θ + om * f₂ θ) ^ 2 +
       (om + r * deriv f₁ θ) ^ 2)
  have hE_closed : ∀ s t, loopEnergy (𝓡 2) hypMetric (Γ₂ s t) = gE (s + t) := by
    intro s t; set r := s + t
    have hCr_sm : ContDiff ℝ ∞ (fun θ => h.inv.act (Ch r θ)) := by
      rw [contDiff_iff_contDiffAt]; intro θ
      exact ((h.inv.act_contDiffOn _ (hCh_H r θ)).contDiffAt
        (isOpen_H2Set.mem_nhds (hCh_H r θ))).comp θ
        (hCh_sm.comp (ContDiff.prodMk contDiff_const contDiff_id)).contDiffAt
    dsimp only [Γ₂]; rw [loopEnergy_qmkE_comp hCr_sm (fun θ => h.inv.act_pos (hCh_H r θ))]
    dsimp only [gE]; congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hChr : ContDiff ℝ ∞ (Ch r) := hCh_sm.comp (ContDiff.prodMk contDiff_const contDiff_id)
    have hd : deriv (fun u => h.inv.act (Ch r u)) θ = h.inv.dact (Ch r θ) (deriv (Ch r) θ) :=
      ((h.inv.hasFDerivAt_act (hCh_H r θ)).comp_hasDerivAt θ
        (hChr.contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv
    rw [hd, h2Inner_dact h.inv (hCh_H r θ)]
    have hdyh : HasDerivAt yh (om * yh θ) θ := by
      rw [funext hyh_eq]
      have hd : HasDerivAt (fun t : ℝ => y₀ * Real.exp (om * t))
          (y₀ * (Real.exp (om * θ) * (om * 1))) θ :=
        (((hasDerivAt_id' θ).const_mul om).exp).const_mul y₀
      exact (funext hyh_eq ▸ hd.congr_deriv (by rw [hyh_eq]; ring))
    have hd0 : deriv (Ch r) θ 0 = r * (deriv f₂ θ + om * f₂ θ) * yh θ := by
      have h1 : deriv (Ch r) θ 0 = deriv (fun u => r * f₂ u * yh u) θ :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt θ
          (hChr.contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv).symm
      rw [h1]
      have h2 : deriv (fun t => r * f₂ t * yh t) θ = _ := (((hf₂_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt.const_mul r).mul hdyh).deriv
      rw [h2]; ring
    have hd1 : deriv (Ch r) θ 1 = (om + r * deriv f₁ θ) * (yh θ * Real.exp (r * f₁ θ)) := by
      have h1 : deriv (Ch r) θ 1 = deriv (fun u => yh u * Real.exp (r * f₁ u)) θ :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt θ
          (hChr.contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv).symm
      rw [h1]
      have h2 : deriv (fun t => yh t * Real.exp (r * f₁ t)) θ = _ := (hdyh.mul (((hf₁_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt.const_mul r).exp)).deriv
      rw [h2]; ring
    have hy_ne : yh θ ≠ 0 := (hch_H θ).ne'
    have he_ne : Real.exp (r * f₁ θ) ≠ 0 := (Real.exp_pos _).ne'
    have hCh1 : Ch r θ 1 = yh θ * Real.exp (r * f₁ θ) := rfl
    simp only [h2Inner, hd0, hd1, hCh1]
    have hexp_inv : Real.exp (-(2 * r * f₁ θ)) = 1 / (Real.exp (r * f₁ θ)) ^ 2 := by
      rw [Real.exp_neg, one_div, ← Real.exp_nat_mul]; congr 2; ring
    rw [hexp_inv]; field_simp [hy_ne, he_ne]
  have hker := hhess Γ₂ hΓ₂_0 hΓ₂_var hΓ₂_J
  simp_rw [hE_closed] at hker
  rw [bumpy_energy_second_deriv hf₁_sm hf₂_sm] at hker
  obtain ⟨hf₁_const, hf₂_zero⟩ := bumpy_second_var_vanish hom_pos hL
    (div_mul_cancel₀ L two_pi_pos.ne') hf₁_sm hf₂_sm hf₁_per hf₂_per hker
  refine ⟨f₁ 0 / om, fun θ => ?_⟩
  have hJh_eq : Jh θ = (f₁ 0 / om) • deriv ch θ := by
    have h0 : Jh θ 0 = 0 := by
      have := hf₂_zero θ; dsimp [f₂] at this
      exact (div_eq_zero_iff.mp this).resolve_right (hch_H θ).ne'
    have h1 : Jh θ 1 = f₁ 0 * yh θ := by
      have hfc : Jh θ 1 / yh θ = f₁ 0 := hf₁_const θ
      rw [← hfc, div_mul_cancel₀ _ (hch_H θ).ne']
    have hdc0 : deriv ch θ 0 = 0 := by rw [hchx, funext hxh_zero, deriv_const]
    have hdc1 : deriv ch θ 1 = om * yh θ := by
      have hd : HasDerivAt (fun t : ℝ => y₀ * Real.exp (om * t))
          (y₀ * (Real.exp (om * θ) * (om * 1))) θ :=
        (((hasDerivAt_id' θ).const_mul om).exp).const_mul y₀
      rw [hchy, show yh = fun t : ℝ => y₀ * Real.exp (om * t) from funext hyh_eq, hd.deriv]
      ring
    refine PiLp.ext fun i => ?_
    fin_cases i
    · simp [h0, hdc0]
    · change Jh θ 1 = f₁ 0 / om * deriv ch θ 1
      rw [h1, hdc1]; field_simp [hom_pos.ne']
  have hdch : deriv ch θ = h.dact (c θ) (deriv c θ) :=
    ((h.hasFDerivAt_act (hc_H θ)).comp_hasDerivAt θ
      (hc_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv
  dsimp only [Jh] at hJh_eq
  rw [hdch, ← map_smul] at hJh_eq
  have hd_eq : dprojInv (c θ) ((hc_eq θ).symm ▸ J θ) = (f₁ 0 / om) • deriv c θ := by
    set d := dprojInv (c θ) ((hc_eq θ).symm ▸ J θ) - (f₁ 0 / om) • deriv c θ
    have h0 : h2Inner (c θ) d d = 0 := by
      rw [← h2Inner_dact h (hc_H θ), show h.dact (c θ) d = 0 by simp [d, map_sub, hJh_eq]]
      simp [h2Inner]
    have hsq := (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 (hc_H θ).ne')
    have hd00 : d 0 = 0 := by nlinarith [mul_self_nonneg (d 0), mul_self_nonneg (d 1)]
    have hd11 : d 1 = 0 := by nlinarith [mul_self_nonneg (d 0), mul_self_nonneg (d 1)]
    have hd0 : d = 0 := by refine PiLp.ext fun i => ?_; fin_cases i; exact hd00; exact hd11
    exact sub_eq_zero.mp hd0
  have hvel : loopVel (𝓡 2) γ θ = (hc_eq θ) ▸ dproj (c θ) (deriv c θ) := by
    have hv := loopVel_qmkE_comp hc_sm hc_H θ
    have hfn : γ = fun t => qmkE (c t) := funext fun t => (hc_eq t).symm
    apply (cast_tangent_E2 _ _ _ ?_).symm
    have hcast : ∀ {p₁ p₂ : HypSurf} (e : p₁ = p₂) (v : TangentSpace (𝓡 2) p₁),
        ((e ▸ v : TangentSpace (𝓡 2) p₂) : E 2) = (v : E 2) := by rintro _ _ rfl _; rfl
    rw [← hv, ← hfn]
  have := congrArg (dproj (c θ)) hd_eq
  rw [dproj_dprojInv (hc_H θ), map_smul] at this
  have hcast : ∀ {p₁ p₂ : HypSurf} (e : p₁ = p₂) (v : TangentSpace (𝓡 2) p₁),
      ((e ▸ v : TangentSpace (𝓡 2) p₂) : E 2) = (v : E 2) := by rintro _ _ rfl _; rfl
  change (show E 2 from J θ) = (f₁ 0 / om) • (show E 2 from loopVel (𝓡 2) γ θ)
  have h1 : (show E 2 from J θ) = (f₁ 0 / om) • (show E 2 from dproj (c θ) (deriv c θ)) := by
    have := congrArg (fun v : TangentSpace (𝓡 2) (qmkE (c θ)) => (v : E 2)) this
    rwa [hcast] at this
  have h2 : (show E 2 from loopVel (𝓡 2) γ θ) = (show E 2 from dproj (c θ) (deriv c θ)) := by
    rw [hvel, hcast]
  rw [h1, h2]
lemma ev_cd2 {α β : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] {f : α → β} {x : α} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y :=
  (h.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).eventually (by simp)

lemma ev_diff {α β : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] {f : α → β} {x : α} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (ev_cd2 h).mono fun _ hy => hy.differentiableAt (by simp)

lemma tb_ext {p₁ p₂ : HypSurf} {v₁ : TangentSpace (𝓡 2) p₁} {v₂ : TangentSpace (𝓡 2) p₂}
    (hp : p₁ = p₂) (hv : hp ▸ v₁ = v₂) :
    (⟨p₁, v₁⟩ : TangentBundle (𝓡 2) HypSurf) = ⟨p₂, v₂⟩ := by
  cases hp; cases hv; rfl

/-! ### Part 6: Sasaki metric on `TM`, unit tangent bundle `T_1 M`, and simultaneous disproof -/

/-- Local fiberwise Dombrowski map `(u, w) ↦ w + h2Chris z u v` on `E 2 × E 2`. -/
noncomputable def h2ChrisCLM (z v : E 2) : E 2 →L[ℝ] E 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => h2Chris z u v
      map_add' := fun u₁ u₂ => PiLp.ext fun i => by
        fin_cases i <;>
          (simp only [PiLp.add_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
            h2Chris_zero, h2Chris_one]; ring)
      map_smul' := fun r u => PiLp.ext fun i => by
        fin_cases i <;>
          (simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.zero_eta,
            Fin.mk_one, Fin.isValue, h2Chris_zero, h2Chris_one]; ring) }

noncomputable def h2KCLM (z v : E 2) : (E 2 × E 2) →L[ℝ] E 2 :=
  ContinuousLinearMap.snd ℝ (E 2) (E 2) +
    (h2ChrisCLM z v).comp (ContinuousLinearMap.fst ℝ (E 2) (E 2))

@[local simp] lemma h2KCLM_apply (z v : E 2) (ξ : E 2 × E 2) :
    h2KCLM z v ξ = ξ.2 + h2Chris z ξ.1 v := rfl

/-- Dombrowski connection map `hypK` on `TangentBundle (𝓡 2) HypSurf`. -/
noncomputable def hypK (q : TangentBundle (𝓡 2) HypSurf) :
    TangentSpace (𝓡 2).tangent q →L[ℝ] TangentSpace (𝓡 2) q.proj :=
  h2KCLM (Quotient.out q.proj).1 q.snd

lemma hypK_isConnectionMapAt (q : TangentBundle (𝓡 2) HypSurf) :
    IsConnectionMapAt (𝓡 2) hypConn q (hypK q) := by
  set p := q.proj
  set z := (Quotient.out p).1
  have hz : z ∈ H2Set := (Quotient.out p).2
  let e := chartAt (E 2) p
  have hep : e p = z := by
    conv_lhs => rw [(Quotient.out_eq p).symm]
    exact surfChart_apply z (defaultRad p) (defaultRad_spec p)
      (Metric.mem_ball_self (defaultRad_spec p).1)
  constructor
  · intro w
    let ι : TangentSpace (𝓡 2) p → TangentBundle (𝓡 2) HypSurf :=
      fun u => TotalSpace.mk' (E 2) p u
    have hcd : ContDiff ℝ ∞ (fun u : E 2 => (z, u)) :=
      ContDiff.prodMk contDiff_const contDiff_id
    have heq_chart : (extChartAt (𝓡 2).tangent q ∘ ι) = fun u : E 2 => (z, u) := by
      funext u
      have hmem : p ∈ e.source := mem_chart_source _ p
      apply Prod.ext
      · exact hep
      · show tangentCoordChange (𝓡 2) p p p u = u
        exact tangentCoordChange_self (I := 𝓡 2) (x := p) (z := p) (v := u) ⟨hmem, trivial⟩
    let qv : E 2 := (q.snd : E 2)
    let ι' : E 2 → TangentBundle (𝓡 2) HypSurf := fun u => ⟨p, (u : TangentSpace (𝓡 2) p)⟩
    have hsm_ι : ContMDiffAt 𝓘(ℝ, E 2) (𝓡 2).tangent ∞ ι' qv :=
      contMDiffAt_totalSpace.mpr ⟨contMDiffAt_const, by
        have hid : ContMDiffAt 𝓘(ℝ, E 2) (𝓡 2) ∞ (fun u : E 2 => u) qv := contMDiffAt_id
        refine hid.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
        exact tangentCoordChange_self (I := 𝓡 2) (x := p) (z := p) (v := u)
          ⟨mem_chart_source _ p, trivial⟩⟩
    have hmd : MDifferentiableAt 𝓘(ℝ, E 2) (𝓡 2).tangent ι' qv :=
      hsm_ι.mdifferentiableAt (by simp)
    have hfd_v : fderiv ℝ (extChartAt (𝓡 2).tangent q ∘ ι') qv w = ((0 : E 2), w) := by
      rw [show extChartAt (𝓡 2).tangent q ∘ ι' = fun u : E 2 => (z, u) from heq_chart]
      exact DFunLike.congr_fun ((hasFDerivAt_const z qv).prodMk (hasFDerivAt_id qv)).fderiv w
    have hmf_v : (mfderiv 𝓘(ℝ, E 2) (𝓡 2).tangent ι' qv w : E 2 × E 2) = ((0 : E 2), w) := by
      have hm : (mfderiv 𝓘(ℝ, E 2) (𝓡 2).tangent ι' qv : E 2 →L[ℝ] E 2 × E 2) =
          fderiv ℝ (extChartAt (𝓡 2).tangent q ∘ ι') qv := by
        simp only [mfderiv, hmd, ↓reduceIte, writtenInExtChartAt, modelWithCornersSelf_coe,
          Set.range_id, fderivWithin_univ]
        rfl
      exact (DFunLike.congr_fun hm w).trans hfd_v
    refine cast_tangent_E2 rfl _ _ ?_
    have hmf_v' : (mfderiv 𝓘(ℝ, E 2) (𝓡 2).tangent ι' qv w : E 2 × E 2) =
        ((0 : E 2), (w : E 2)) := hmf_v
    have hkv : (hypK q (mfderiv 𝓘(ℝ, E 2) (𝓡 2).tangent ι' qv w) : E 2) =
        (mfderiv 𝓘(ℝ, E 2) (𝓡 2).tangent ι' qv w : E 2 × E 2).2 +
          h2Chris z (mfderiv 𝓘(ℝ, E 2) (𝓡 2).tangent ι' qv w : E 2 × E 2).1 qv := rfl
    have hz0 : h2Chris z 0 qv = 0 := by ext i; fin_cases i <;> simp [h2Chris]
    let wE : E 2 := w
    have hsum : ((0 : E 2), wE).2 + h2Chris z ((0 : E 2), wE).1 qv = wE := by
      change wE + h2Chris z 0 qv = wE; rw [hz0, add_zero]
    rw [hkv, hmf_v']; exact hsum
  · intro X Y _ hY hYp
    let sY : HypSurf → TangentBundle (𝓡 2) HypSurf := fun x => TotalSpace.mk' (E 2) x (Y x)
    have hmd : MDifferentiableAt (𝓡 2) (𝓡 2).tangent sY p := (hY p).mdifferentiableAt (by simp)
    have hq_eq : sY p = q := by cases q; dsimp [sY, p] at hYp ⊢; rw [hYp]
    have hev : (extChartAt (𝓡 2).tangent (sY p) ∘ sY ∘ (extChartAt (𝓡 2) p).symm) =ᶠ[𝓝 z]
        (fun w : E 2 => (w, liftVF Y w)) := by
      rw [hq_eq]
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (defaultRad_spec p).1)] with w hw
      have hwH : w ∈ H2Set := (defaultRad_spec p).2.1 hw
      have hsymm : e.symm w = qmkE w := by
        rw [qmkE_of_mem hwH]; exact surfChart_inv z (defaultRad p) (defaultRad_spec p) hw
      have hmem : qmkE w ∈ e.source := by rw [← hsymm]; exact e.map_target hw
      apply Prod.ext
      · exact e.right_inv hw
      · dsimp only [Function.comp_def, sY]
        change tangentCoordChange (𝓡 2) (e.symm w) p (e.symm w) (Y (e.symm w)) =
          liftVF Y w
        rw [hsymm]
        have he_md : MDifferentiableAt (𝓡 2) (𝓡 2) e (qmkE w) :=
          (contMDiffAt_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) _)
            hmem).mdifferentiableAt (by simp)
        have hev' : e ∘ qmkE =ᶠ[𝓝 w] id := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hw] with v hv
          show e (qmkE v) = v; rw [qmkE_of_mem ((defaultRad_spec p).2.1 hv)]; exact surfChart_apply z _ (defaultRad_spec p) hv
        have hdinv : dprojInv w = mfderiv (𝓡 2) (𝓡 2) e (qmkE w) := by
          have hc1 := mfderiv_comp w he_md ((qmkE_contMDiffAt hwH).mdifferentiableAt (by simp))
          rw [hev'.mfderiv_eq, mfderiv_id] at hc1
          symm; ext v'
          have hcv := DFunLike.congr_fun hc1.symm (dprojInv w v')
          change mfderiv (𝓡 2) (𝓡 2) e (qmkE w) (dproj w (dprojInv w v')) = dprojInv w v' at hcv
          rwa [dproj_dprojInv hwH v'] at hcv
        dsimp [liftVF]; rw [hdinv]
        simp only [tangentCoordChange_def, mfderiv, he_md, ↓reduceIte, writtenInExtChartAt,
          extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
          modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
        rfl
    have hdY : DifferentiableAt ℝ (liftVF Y) z :=
      (((isSmoothVectorField_HypSurf_iff Y).mp hY z hz).contDiffAt
        (isOpen_H2Set.mem_nhds hz)).differentiableAt (by simp)
    have hmf_sY : (mfderiv (𝓡 2) (𝓡 2).tangent sY p (X p) : E 2 × E 2) =
        fderiv ℝ (fun w : E 2 => (w, liftVF Y w)) z (X p : E 2) := by
      have h1 : (mfderiv (𝓡 2) (𝓡 2).tangent sY p : E 2 →L[ℝ] E 2 × E 2) =
          fderiv ℝ (extChartAt (𝓡 2).tangent (sY p) ∘ sY ∘ (extChartAt (𝓡 2) p).symm) z := by
        simp only [mfderiv, hmd, ↓reduceIte, writtenInExtChartAt, modelWithCornersSelf_coe,
          Set.range_id, fderivWithin_univ]
        congr 1
      rw [hev.fderiv_eq] at h1
      exact DFunLike.congr_fun h1 (X p : E 2)
    have hfd : fderiv ℝ (fun w : E 2 => (w, liftVF Y w)) z (X p : E 2) =
        ((X p : E 2), fderiv ℝ (liftVF Y) z (X p : E 2)) := by
      have hpr : HasFDerivAt (fun w : E 2 => (w, liftVF Y w))
          ((ContinuousLinearMap.id ℝ (E 2)).prod (fderiv ℝ (liftVF Y) z)) z :=
        (hasFDerivAt_id z).prodMk hdY.hasFDerivAt
      rw [hpr.fderiv]; rfl
    refine cast_tangent_E2 rfl _ _ ?_
    have hkv : (hypK q (mfderiv (𝓡 2) (𝓡 2).tangent sY p (X p)) : E 2) =
        (mfderiv (𝓡 2) (𝓡 2).tangent sY p (X p) : E 2 × E 2).2 +
          h2Chris z (mfderiv (𝓡 2) (𝓡 2).tangent sY p (X p) : E 2 × E 2).1 (q.snd : E 2) := rfl
    have hYpz : (q.snd : E 2) = liftVF Y z := by rw [← hYp, liftVF_out Y p]
    rw [hkv, hmf_sY, hfd, hYpz, ← liftVF_out X p]; rfl

/-- Tangent-bundle covering map `tmkE : E 2 × E 2 → TangentBundle (𝓡 2) HypSurf`. -/
noncomputable def tmkE (a : E 2 × E 2) : TangentBundle (𝓡 2) HypSurf :=
  TotalSpace.mk' (E 2) (qmkE a.1) (dproj a.1 a.2)

lemma tmkE_proj (a : E 2 × E 2) : (tmkE a).proj = qmkE a.1 := rfl

lemma tm_proj_contMDiff :
    ContMDiff (𝓡 2).tangent (𝓡 2) ∞
      (Bundle.TotalSpace.proj : TangentBundle (𝓡 2) HypSurf → HypSurf) :=
  contMDiff_proj (TangentSpace (𝓡 2))

lemma tm_proj_cont :
    Continuous (Bundle.TotalSpace.proj : TangentBundle (𝓡 2) HypSurf → HypSurf) :=
  tm_proj_contMDiff.continuous

lemma tmkE_contMDiffAt {a : E 2 × E 2} (ha : a.1 ∈ H2Set) :
    ContMDiffAt 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent ∞ tmkE a := by
  rw [contMDiffAt_totalSpace]
  refine ⟨(qmkE_contMDiffAt ha).comp a contDiff_fst.contMDiff.contMDiffAt, ContDiffAt.contMDiffAt ?_⟩
  set p₀ := qmkE a.1
  set z₀ := (Quotient.out p₀).1
  set e₀ := chartAt (E 2) p₀
  have hp₀ : p₀ ∈ e₀.source := mem_chart_source (E 2) p₀
  have hcont_q : ContinuousAt qmkE a.1 := (qmkE_contMDiffAt ha).continuousAt
  have he0_cd : ContDiffAt ℝ ∞ (e₀ ∘ qmkE) a.1 :=
    ((contMDiffAt_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas p₀) hp₀).comp
      a.1 (qmkE_contMDiffAt ha)).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun b : E 2 × E 2 => fderiv ℝ (e₀ ∘ qmkE) b.1 b.2) a :=
    ((he0_cd.fderiv_right (m := ∞) (by simp)).comp a contDiffAt_fst).clm_apply contDiffAt_snd
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_H2Set.preimage continuous_fst).mem_nhds ha,
    (hcont_q.comp continuous_fst.continuousAt).preimage_mem_nhds (e₀.open_source.mem_nhds hp₀)]
    with b hbH hbe
  have he0_md : MDifferentiableAt (𝓡 2) (𝓡 2) e₀ (qmkE b.1) :=
    (contMDiffAt_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas p₀)
      hbe).mdifferentiableAt (by simp)
  have hcomp := DFunLike.congr_fun
    (mfderiv_comp b.1 he0_md ((qmkE_contMDiffAt hbH).mdifferentiableAt (by simp))) b.2
  have hlhs : fderiv ℝ (e₀ ∘ qmkE) b.1 b.2 =
      (mfderiv (𝓡 2) (𝓡 2) e₀ (qmkE b.1) (dproj b.1 b.2) : E 2) := by
    have h0 : (mfderiv (𝓡 2) (𝓡 2) (e₀ ∘ qmkE) b.1 b.2 : E 2) = fderiv ℝ (e₀ ∘ qmkE) b.1 b.2 := by
      rw [mfderiv_eq_fderiv]; rfl
    exact h0.symm.trans hcomp
  change (tangentCoordChange (𝓡 2) (qmkE b.1) p₀ (qmkE b.1) (dproj b.1 b.2) : E 2) = _
  rw [hlhs]
  simp only [tangentCoordChange_def, mfderiv, he0_md, ↓reduceIte, writtenInExtChartAt,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
    modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  rfl

lemma tmkE_act (q : QuatZ) (hq : inGamma q) {z : E 2} (hz : z ∈ H2Set) (v : E 2) :
    tmkE ((qToSL2 q hq.1).act z, (qToSL2 q hq.1).dact z v) = tmkE (z, v) := by
  dsimp [tmkE]
  have hp := qmkE_act q hq hz
  have hd := dproj_act_eq q hq hz v
  have hmk : ∀ {p₁ p₂ : HypSurf} {v₁ : TangentSpace (𝓡 2) p₁} {v₂ : TangentSpace (𝓡 2) p₂}
      (h : p₁ = p₂), h ▸ v₁ = v₂ →
      (⟨p₁, v₁⟩ : TangentBundle (𝓡 2) HypSurf) = ⟨p₂, v₂⟩ := by rintro _ _ _ _ rfl rfl; rfl
  exact hmk hp hd

/-- Evaluation of `dπ` and `hypK` on `mfderiv tmkE (z, v) (u, w)` (zero second derivatives!). -/
lemma proj_mfderiv_tmkE {z : E 2} (hz : z ∈ H2Set) (v u w : E 2) :
    mfderiv (𝓡 2).tangent (𝓡 2) TotalSpace.proj (tmkE (z, v))
      (mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (z, v) (u, w)) = dproj z u := by
  have hcomp := mfderiv_comp (z, v)
    (((contMDiff_proj (TangentSpace (𝓡 2)) : ContMDiff (𝓡 2).tangent (𝓡 2) ∞ (Bundle.TotalSpace.proj : TangentBundle (𝓡 2) HypSurf → HypSurf)) (tmkE (z, v))).mdifferentiableAt (by simp))
    ((tmkE_contMDiffAt (a := (z, v)) hz).mdifferentiableAt (by simp))
  have hfn : TotalSpace.proj ∘ tmkE = qmkE ∘ Prod.fst := rfl
  have h1 : mfderiv (𝓡 2).tangent (𝓡 2) TotalSpace.proj (tmkE (z, v))
      (mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (z, v) (u, w)) =
      mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2) (TotalSpace.proj ∘ tmkE) (z, v) (u, w) :=
    (DFunLike.congr_fun hcomp ((u, w) : TangentSpace 𝓘(ℝ, E 2 × E 2) (z, v))).symm
  rw [h1, hfn]
  have h2 := DFunLike.congr_fun (mfderiv_comp (z, v)
    ((qmkE_contMDiffAt hz).mdifferentiableAt (by simp))
    ((contDiff_fst (n := ∞)).contDiffAt.contMDiffAt.mdifferentiableAt (by simp)))
    ((u, w) : TangentSpace 𝓘(ℝ, E 2 × E 2) (z, v))
  refine h2.trans ?_
  change dproj z (mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2) Prod.fst (z, v) (u, w)) = dproj z u
  have hfst : HasFDerivAt (Prod.fst : E 2 × E 2 → E 2)
      (ContinuousLinearMap.fst ℝ (E 2) (E 2)) (z, v) := hasFDerivAt_fst
  rw [mfderiv_eq_fderiv, hfst.fderiv]; rfl

lemma hypK_mfderiv_tmkE {z : E 2} (hz : z ∈ H2Set) (v u w : E 2) :
    hypK (tmkE (z, v))
      (mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (z, v) (u, w)) =
      dproj z (w + h2Chris z u v) := by
  have hconn := hypK_isConnectionMapAt (tmkE (z, v))
  have hsplit : (u, w) = (u, (0 : E 2)) + ((0 : E 2), w) := by simp
  have h1 : mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (z, v) (u, w) =
      mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (z, v) (u, 0) +
      mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (z, v) (0, w) := by
    rw [hsplit]; exact (mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (z, v)).map_add
      ((u, (0 : E 2)) : TangentSpace 𝓘(ℝ, E 2 × E 2) (z, v))
      (((0 : E 2), w) : TangentSpace 𝓘(ℝ, E 2 × E 2) (z, v))
  rw [h1, (hypK (tmkE (z, v))).map_add]
  have hvert : hypK (tmkE (z, v))
      (mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (z, v) (0, w)) = dproj z w := by
    let dprE : E 2 →L[ℝ] E 2 := dproj z
    let ιE : E 2 → TangentBundle (𝓡 2) HypSurf := fun x => ⟨qmkE z, (x : TangentSpace (𝓡 2) (qmkE z))⟩
    let j : E 2 → E 2 × E 2 := fun y => (z, y)
    have hcomp_fn : tmkE ∘ j = ιE ∘ dprE := rfl
    have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ (E 2) (E 2)) v :=
      (hasFDerivAt_const z v).prodMk (hasFDerivAt_id v)
    have hι_sm : ContMDiff 𝓘(ℝ, E 2) (𝓡 2).tangent ∞ ιE := fun x =>
      contMDiffAt_totalSpace.mpr ⟨contMDiffAt_const,
        (contMDiffAt_id (I := 𝓘(ℝ, E 2)) (x := x)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y =>
            tangentCoordChange_self (I := 𝓡 2) (x := qmkE z) (z := qmkE z) (v := y)
              ⟨mem_chart_source _ (qmkE z), trivial⟩)⟩
    have hlhs := DFunLike.congr_fun
      (mfderiv_comp v ((tmkE_contMDiffAt (a := (z, v)) hz).mdifferentiableAt (by simp))
        hj.hasMFDerivAt.mdifferentiableAt) w
    have hrhs := DFunLike.congr_fun
      (mfderiv_comp v ((hι_sm (dprE v)).mdifferentiableAt (by simp))
        dprE.hasFDerivAt.hasMFDerivAt.mdifferentiableAt) w
    have hlhs' : mfderiv 𝓘(ℝ, E 2) (𝓡 2).tangent (tmkE ∘ j) v w =
        mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (z, v) (0, w) := by
      refine hlhs.trans ?_
      change mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (z, v)
        (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2 × E 2) j v w) = _
      rw [hj.hasMFDerivAt.mfderiv]; rfl
    have hrhs' : mfderiv 𝓘(ℝ, E 2) (𝓡 2).tangent (ιE ∘ dprE) v w =
        mfderiv 𝓘(ℝ, E 2) (𝓡 2).tangent ιE (dprE v) (dprE w) := by
      refine hrhs.trans ?_
      change mfderiv 𝓘(ℝ, E 2) (𝓡 2).tangent ιE (dprE v)
        (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) dprE v w) = _
      rw [dprE.hasFDerivAt.hasMFDerivAt.mfderiv]; rfl
    rw [← hlhs', hcomp_fn, hrhs']
    exact hconn.1 (dproj z w)
  have hhoriz : hypK (tmkE (z, v))
      (mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (z, v) (u, 0)) =
      dproj z (h2Chris z u v) := by
    obtain ⟨r, hr⟩ := exists_goodBall ⟨z, hz⟩
    let e := surfChart z r hr
    let cut1 : ℝ → ℝ := fun t =>
      expNegInvGlue ((2 * r / 3) ^ 2 - t) /
        (expNegInvGlue ((2 * r / 3) ^ 2 - t) + expNegInvGlue (t - (r / 3) ^ 2))
    have hcut_den : ∀ t : ℝ,
        0 < expNegInvGlue ((2 * r / 3) ^ 2 - t) + expNegInvGlue (t - (r / 3) ^ 2) := fun t => by
      have hr0 := hr.1
      by_cases ht : t ≤ (r / 2) ^ 2
      · have hp : 0 < (2 * r / 3) ^ 2 - t := by nlinarith
        have h1 : 0 < expNegInvGlue ((2 * r / 3) ^ 2 - t) := by
          rw [expNegInvGlue, if_neg (not_le.mpr hp)]; exact Real.exp_pos _
        have h2 : 0 ≤ expNegInvGlue (t - (r / 3) ^ 2) := by
          by_cases h' : t - (r / 3) ^ 2 ≤ 0
          · rw [expNegInvGlue, if_pos h']
          · rw [expNegInvGlue, if_neg h']; exact (Real.exp_pos _).le
        linarith
      · have hp : 0 < t - (r / 3) ^ 2 := by nlinarith
        have h2 : 0 < expNegInvGlue (t - (r / 3) ^ 2) := by
          rw [expNegInvGlue, if_neg (not_le.mpr hp)]; exact Real.exp_pos _
        have h1 : 0 ≤ expNegInvGlue ((2 * r / 3) ^ 2 - t) := by
          by_cases h' : (2 * r / 3) ^ 2 - t ≤ 0
          · rw [expNegInvGlue, if_pos h']
          · rw [expNegInvGlue, if_neg h']; exact (Real.exp_pos _).le
        linarith
    have hcut_sm : ContDiff ℝ ∞ cut1 :=
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).div
        ((expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).add
         (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)))
        (fun t => (hcut_den t).ne')
    let χE : E 2 → ℝ := fun w => cut1 (‖w - z‖ ^ 2)
    have hnormSq_sm : ContDiff ℝ ∞ (fun w : E 2 => ‖w - z‖ ^ 2) := by
      have : (fun w : E 2 => ‖w - z‖ ^ 2) = fun w => (w 0 - z 0) ^ 2 + (w 1 - z 1) ^ 2 := by
        funext w; simp [EuclideanSpace.norm_eq, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      rw [this]
      exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ∞)).sub contDiff_const).pow 2).add
        ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := ∞)).sub contDiff_const).pow 2)
    have hχE_sm : ContDiff ℝ ∞ χE := hcut_sm.comp hnormSq_sm
    have hχE_one : ∀ w ∈ Metric.ball z (r / 3), χE w = 1 := fun w hw => by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hle : ‖w - z‖ ^ 2 - (r / 3) ^ 2 ≤ 0 := by nlinarith [norm_nonneg (w - z), hr.1]
      have hz2 : expNegInvGlue (‖w - z‖ ^ 2 - (r / 3) ^ 2) = 0 := expNegInvGlue.zero_of_nonpos hle
      have hd := hcut_den (‖w - z‖ ^ 2); rw [hz2, add_zero] at hd
      dsimp [χE, cut1]; rw [hz2, add_zero, div_self hd.ne']
    have hχE_zero : ∀ w, 2 * r / 3 ≤ ‖w - z‖ → χE w = 0 := fun w hw => by
      have hle : (2 * r / 3) ^ 2 - ‖w - z‖ ^ 2 ≤ 0 := by nlinarith [hr.1]
      dsimp [χE, cut1]; rw [expNegInvGlue.zero_of_nonpos hle, zero_div]
    let mkField : E 2 → (p : HypSurf) → TangentSpace (𝓡 2) p := fun vec p =>
      if hp : p ∈ e.source then
        have hpe : qmkE (e p) = p := by
          rw [qmkE_of_mem (hr.2.1 (e.map_source hp)), ← surfChart_inv z r hr (e.map_source hp),
            e.left_inv hp]
        hpe ▸ (χE (e p) • dproj (e p) vec)
      else 0
    have hmk_on : ∀ vec w, w ∈ Metric.ball z (r / 3) →
        mkField vec (qmkE w) = dproj w vec := fun vec w hw => by
      have hwr : w ∈ Metric.ball z r := Metric.ball_subset_ball (by linarith [hr.1]) hw
      have hwH : w ∈ H2Set := hr.2.1 hwr
      have hmem : qmkE w ∈ e.source := by rw [qmkE_of_mem hwH]; exact surfChart_mem z r hr hwr
      have hew : e (qmkE w) = w := by rw [qmkE_of_mem hwH]; exact surfChart_apply z r hr hwr
      dsimp only [mkField]; rw [dif_pos hmem]
      have hqe : qmkE (e (qmkE w)) = qmkE w := congrArg qmkE hew
      refine cast_tangent_E2 rfl _ _ ((cast_tangent_E2_val hqe _).trans ?_)
      have h1 : χE (e (qmkE w)) = 1 := by rw [hew]; exact hχE_one w hw
      rw [h1, one_smul, hew]
    have hmk_sm : ∀ vec, IsSmoothVectorField (𝓡 2) (mkField vec) := fun vec => by
      intro p
      by_cases hp : p ∈ e.source
      · have he_sm : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e p :=
          contMDiffAt_of_mem_maximalAtlas (n := ∞) (surfChart_mem_maximalAtlas z r hr) hp
        have hmap : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
            (fun p' => tmkE (e p', χE (e p') • vec)) p :=
          (tmkE_contMDiffAt (a := (e p, χE (e p) • vec)) (hr.2.1 (e.map_source hp))).comp p
            (he_sm.prodMk_space
              ((hχE_sm.contDiffAt.contMDiffAt.comp p he_sm).smul contMDiffAt_const))
        refine hmap.congr_of_eventuallyEq ?_
        filter_upwards [e.open_source.mem_nhds hp] with p' hp'
        dsimp only [mkField, tmkE]; rw [dif_pos hp', map_smul]
        have hpe : qmkE (e p') = p' := by
          rw [qmkE_of_mem (hr.2.1 (e.map_source hp')),
            ← surfChart_inv z r hr (e.map_source hp'), e.left_inv hp']
        have hgen : ∀ (q₁ q₂ : HypSurf) (h : q₁ = q₂) (w : TangentSpace (𝓡 2) q₁),
            (⟨q₂, h ▸ w⟩ : TangentBundle (𝓡 2) HypSurf) = ⟨q₁, w⟩ := by
          rintro _ _ rfl _; rfl
        exact hgen _ _ hpe _
      · -- Outside closed image `e.symm '' closedBall z (2r/3)`, `mkField vec = 0`!
        let K : Set HypSurf := e.symm '' Metric.closedBall z (2 * r / 3)
        have hK_cl : IsClosed K :=
          ((isCompact_closedBall z (2 * r / 3)).image_of_continuousOn
            (e.continuousOn_invFun.mono fun w hw => by
              rw [Metric.mem_closedBall] at hw
              exact Metric.mem_ball.mpr (lt_of_le_of_lt hw (by linarith [hr.1])))).isClosed
        have hpK : p ∉ K := by
          rintro ⟨w, hw, rfl⟩
          exact hp (e.map_target (Metric.mem_ball.mpr
            (lt_of_le_of_lt hw (by linarith [hr.1]))))
        have hzero : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
            (fun p' : HypSurf => TotalSpace.mk' (E 2) p' (0 : TangentSpace (𝓡 2) p')) p :=
          contMDiffAt_totalSpace.mpr ⟨contMDiffAt_id,
            (contMDiffAt_const (c := (0 : E 2))).congr_of_eventuallyEq
              (by filter_upwards [(chartAt (E 2) p).open_source.mem_nhds (mem_chart_source _ p)]
                    with p' _; exact map_zero (tangentCoordChange (𝓡 2) p' p p'))⟩
        refine hzero.congr_of_eventuallyEq ?_
        filter_upwards [hK_cl.isOpen_compl.mem_nhds hpK] with p' hp'
        dsimp only [mkField]; split_ifs with hps
        · have hgt : 2 * r / 3 ≤ ‖e p' - z‖ := by
            by_contra hlt; push Not at hlt
            exact hp' ⟨e p', by rw [Metric.mem_closedBall, dist_eq_norm]; exact hlt.le,
              e.left_inv hps⟩
          have hz0 : χE (e p') = 0 := hχE_zero (e p') hgt
          congr 1
          refine cast_tangent_E2 rfl _ _ ?_
          rw [hz0, zero_smul]
          exact cast_tangent_E2_val _ (0 : TangentSpace (𝓡 2) (qmkE (e p')))
        · rfl
    let X := mkField u
    let Y := mkField v
    have hXz : X (qmkE z) = dproj z u := hmk_on u z (Metric.mem_ball_self (by linarith [hr.1]))
    have hYz : Y (qmkE z) = dproj z v := hmk_on v z (Metric.mem_ball_self (by linarith [hr.1]))
    let sY : HypSurf → TangentBundle (𝓡 2) HypSurf := fun p => TotalSpace.mk' (E 2) p (Y p)
    let jv : E 2 → E 2 × E 2 := fun w => (w, v)
    have hev : (sY ∘ qmkE) =ᶠ[𝓝 z] (tmkE ∘ jv) := by
      filter_upwards [Metric.ball_mem_nhds z (by linarith [hr.1] : 0 < r / 3)] with w hw
      dsimp only [Function.comp_def, sY, Y, tmkE, jv]; rw [hmk_on v w hw]
    have hjv : HasFDerivAt jv (ContinuousLinearMap.inl ℝ (E 2) (E 2)) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const v z)
    have hlhs := DFunLike.congr_fun
      (mfderiv_comp z ((hmk_sm v (qmkE z)).mdifferentiableAt (by simp))
        ((qmkE_contMDiffAt hz).mdifferentiableAt (by simp))) u
    have hrhs := DFunLike.congr_fun
      (mfderiv_comp z ((tmkE_contMDiffAt (a := (z, v)) hz).mdifferentiableAt (by simp))
        hjv.hasMFDerivAt.mdifferentiableAt) u
    have hrhs' : mfderiv 𝓘(ℝ, E 2) (𝓡 2).tangent (tmkE ∘ jv) z u =
        mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (z, v) (u, 0) := by
      refine hrhs.trans ?_
      change mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (z, v)
        (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2 × E 2) jv z u) = _
      rw [hjv.hasMFDerivAt.mfderiv]; rfl
    have hlhs' : mfderiv 𝓘(ℝ, E 2) (𝓡 2).tangent (sY ∘ qmkE) z u =
        mfderiv (𝓡 2) (𝓡 2).tangent sY (qmkE z) (X (qmkE z)) := by
      refine hlhs.trans ?_
      change mfderiv (𝓡 2) (𝓡 2).tangent sY (qmkE z) (dproj z u) = _
      rw [← hXz]
    have heq_d : mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (z, v) (u, 0) =
        mfderiv (𝓡 2) (𝓡 2).tangent sY (qmkE z) (X (qmkE z)) :=
      hrhs'.symm.trans ((DFunLike.congr_fun hev.mfderiv_eq u).symm.trans hlhs')
    rw [heq_d]; refine (hconn.2 X Y (hmk_sm u) (hmk_sm v) hYz).trans ?_
    have hlv := liftVF_hypConn (hmk_sm u) (hmk_sm v) hz
    have hY_loc : liftVF Y =ᶠ[𝓝 z] fun _ => v := by
      filter_upwards [Metric.ball_mem_nhds z (by linarith [hr.1] : 0 < r / 3)] with w hw
      have hwr : w ∈ Metric.ball z r := Metric.ball_subset_ball (by linarith [hr.1]) hw
      dsimp [liftVF, Y]; rw [hmk_on v w hw, dprojInv_dproj (hr.2.1 hwr)]
    have hX_z : liftVF X z = u := by dsimp [liftVF]; rw [hXz, dprojInv_dproj hz]
    have hY_z : liftVF Y z = v := hY_loc.self_of_nhds
    dsimp [h2Nabla] at hlv
    change liftVF (hypConn X Y) z =
      fderiv ℝ (liftVF Y) z (liftVF X z) + h2Chris z (liftVF X z) (liftVF Y z) at hlv
    rw [hY_loc.fderiv_eq, fderiv_const_apply, zero_apply, zero_add,
      hX_z, hY_z] at hlv
    change hypConn X Y (qmkE z) = dproj z (h2Chris z u v)
    rw [← hlv]; dsimp [liftVF]; rw [dproj_dprojInv hz]
  rw [hvert, hhoriz, add_comm]; exact ((dproj z).map_add _ _).symm

/-- Sasaki inner product CLM on `TangentSpace (𝓡 2).tangent q`. -/
noncomputable def sasakiInner (q : TangentBundle (𝓡 2) HypSurf) :
    TangentSpace (𝓡 2).tangent q →L[ℝ] TangentSpace (𝓡 2).tangent q →L[ℝ] ℝ :=
  let dπE : (E 2 × E 2) →L[ℝ] E 2 :=
    { toFun := fun ξ => (mfderiv (𝓡 2).tangent (𝓡 2) TotalSpace.proj q ξ : E 2)
      map_add' := fun ξ₁ ξ₂ => (mfderiv (𝓡 2).tangent (𝓡 2) TotalSpace.proj q).map_add ξ₁ ξ₂
      map_smul' := fun c ξ => (mfderiv (𝓡 2).tangent (𝓡 2) TotalSpace.proj q).map_smul c ξ
      cont := (mfderiv (𝓡 2).tangent (𝓡 2) TotalSpace.proj q).cont }
  let kE : (E 2 × E 2) →L[ℝ] E 2 :=
    { toFun := fun ξ => (hypK q ξ : E 2)
      map_add' := fun ξ₁ ξ₂ => (hypK q).map_add ξ₁ ξ₂
      map_smul' := fun c ξ => (hypK q).map_smul c ξ
      cont := (hypK q).cont }
  let gE : E 2 →L[ℝ] E 2 →L[ℝ] ℝ := h2InnerCLM (Quotient.out q.proj).1
  (((gE.comp dπE).flip.comp dπE).flip + ((gE.comp kE).flip.comp kE).flip :
    (E 2 × E 2) →L[ℝ] (E 2 × E 2) →L[ℝ] ℝ)

lemma extChartAt_tangent_target_fst (q : TangentBundle (𝓡 2) HypSurf) {a : E 2 × E 2}
    (ha : a ∈ (extChartAt (𝓡 2).tangent q).target) :
    a.1 ∈ Metric.ball (Quotient.out q.proj).1 (defaultRad q.proj) := by
  have h : a.1 ∈ (chartAt (E 2) q.proj).target := by
    rw [extChartAt_target] at ha
    exact (by simpa [FiberBundle.chartedSpace_chartAt] using ha : a.1 ∈ _ ∧ _).1
  exact h

lemma mem_extChartAt_tangent_source (q q' : TangentBundle (𝓡 2) HypSurf)
    (h : q'.proj ∈ (chartAt (E 2) q.proj).source) :
    q' ∈ (extChartAt (𝓡 2).tangent q).source := by
  rw [extChartAt_source]
  simpa [FiberBundle.chartedSpace_chartAt] using h

lemma sasakiInner_apply (q : TangentBundle (𝓡 2) HypSurf)
    (ξ ζ : TangentSpace (𝓡 2).tangent q) :
    sasakiInner q ξ ζ =
      hypMetric.inner q.proj
        (mfderiv (𝓡 2).tangent (𝓡 2) TotalSpace.proj q ξ)
        (mfderiv (𝓡 2).tangent (𝓡 2) TotalSpace.proj q ζ) +
      hypMetric.inner q.proj (hypK q ξ) (hypK q ζ) := rfl

lemma dproj_tb_eq_fst (q : TangentBundle (𝓡 2) HypSurf) (ξ : TangentSpace (𝓡 2).tangent q) :
    (show E 2 from mfderiv (𝓡 2).tangent (𝓡 2) TotalSpace.proj q ξ) =
      (show E 2 × E 2 from ξ).1 := by
  have hmd : MDifferentiableAt (𝓡 2).tangent (𝓡 2) TotalSpace.proj q :=
    ((contMDiff_proj (TangentSpace (𝓡 2)) : ContMDiff (𝓡 2).tangent (𝓡 2) ∞ (Bundle.TotalSpace.proj : TangentBundle (𝓡 2) HypSurf → HypSurf)) q).mdifferentiableAt (by simp)
  have hev : (extChartAt (𝓡 2) q.proj ∘ TotalSpace.proj ∘ (extChartAt (𝓡 2).tangent q).symm) =ᶠ[
      𝓝 (extChartAt (𝓡 2).tangent q q)] Prod.fst := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q)] with a ha
    have h1 : TotalSpace.proj ((extChartAt (𝓡 2).tangent q).symm a) =
        (chartAt (E 2) q.proj).symm a.1 := rfl
    show chartAt (E 2) q.proj (TotalSpace.proj ((extChartAt (𝓡 2).tangent q).symm a)) = a.1
    rw [h1]; exact (chartAt (E 2) q.proj).right_inv (extChartAt_tangent_target_fst q ha)
  have hm : (mfderiv (𝓡 2).tangent (𝓡 2) TotalSpace.proj q ξ : E 2) =
      fderiv ℝ (extChartAt (𝓡 2) q.proj ∘ TotalSpace.proj ∘ (extChartAt (𝓡 2).tangent q).symm)
        (extChartAt (𝓡 2).tangent q q) (ξ : E 2 × E 2) := by
    have hrng : Set.range ((𝓡 2).tangent) = Set.univ := ModelWithCorners.Boundaryless.range_eq_univ
    simp only [mfderiv, hmd, ↓reduceIte, hrng, fderivWithin_univ]
    rfl
  have hfst : HasFDerivAt (Prod.fst : E 2 × E 2 → E 2)
      (ContinuousLinearMap.fst ℝ (E 2) (E 2)) (extChartAt (𝓡 2).tangent q q) := hasFDerivAt_fst
  exact hm.trans (by rw [hev.fderiv_eq, hfst.fderiv]; rfl)

/-- Sasaki Riemannian metric `hypSasaki` on `TangentBundle (𝓡 2) HypSurf`. -/
noncomputable def hypSasaki :
    RiemannianMetric (𝓡 2).tangent (TangentBundle (𝓡 2) HypSurf) where
  inner := sasakiInner
  symm q ξ ζ := by
    rw [sasakiInner_apply, sasakiInner_apply, hypMetric.symm q.proj (mfderiv _ _ _ q ξ),
      hypMetric.symm q.proj (hypK q ξ)]
  pos q ξ hξ := by
    have hnn : ∀ u : TangentSpace (𝓡 2) q.proj, 0 ≤ hypMetric.inner q.proj u u := fun u => by
      by_cases hu : u = 0; · subst hu; simp
      · exact (hypMetric.pos q.proj u hu).le
    by_cases h1 : mfderiv (𝓡 2).tangent (𝓡 2) TotalSpace.proj q ξ = 0
    · have h2 : hypK q ξ ≠ 0 := by
        intro h2; apply hξ
        have hf : (show E 2 × E 2 from ξ).1 = 0 := by rw [← dproj_tb_eq_fst q ξ, h1]; rfl
        have hs : (show E 2 × E 2 from ξ).2 = 0 := by
          change (show E 2 × E 2 from ξ).2 +
            h2Chris (Quotient.out q.proj).1 (show E 2 × E 2 from ξ).1 q.snd = 0 at h2
          rw [hf, show h2Chris (Quotient.out q.proj).1 0 q.snd = 0 by
            ext i; fin_cases i <;> simp [h2Chris], add_zero] at h2
          exact h2
        exact Prod.ext hf hs
      exact add_pos_of_nonneg_of_pos (hnn _) (hypMetric.pos q.proj _ h2)
    · exact add_pos_of_pos_of_nonneg (hypMetric.pos q.proj _ h1) (hnn _)
  smooth Ξ Ζ hΞ hΖ := by
    intro q₀
    set p₀ := q₀.proj
    set z₀ := (Quotient.out p₀).1
    have hz₀ : z₀ ∈ H2Set := (Quotient.out p₀).2
    let eT := extChartAt (𝓡 2).tangent q₀
    have hq₀_src : q₀ ∈ eT.source := mem_extChartAt_source q₀
    have hq₀_tgt : eT q₀ ∈ eT.target := mem_extChartAt_target q₀
    have heT_symm_eq : ∀ a ∈ eT.target, eT.symm a = tmkE a := by
      intro a ha
      have ha1 : a.1 ∈ Metric.ball z₀ (defaultRad p₀) := extChartAt_tangent_target_fst q₀ ha
      have haH : a.1 ∈ H2Set := (defaultRad_spec p₀).2.1 ha1
      have hp_eq : (chartAt (E 2) p₀).symm a.1 = qmkE a.1 := by
        rw [qmkE_of_mem haH]; exact surfChart_inv z₀ (defaultRad p₀) (defaultRad_spec p₀) ha1
      have hmem : qmkE a.1 ∈ (chartAt (E 2) p₀).source := by
        rw [← hp_eq]; exact (chartAt (E 2) p₀).map_target ha1
      have hev : (chartAt (E 2) p₀ ∘ qmkE) =ᶠ[𝓝 a.1] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds ha1] with w hw
        show chartAt (E 2) p₀ (qmkE w) = w
        rw [qmkE_of_mem ((defaultRad_spec p₀).2.1 hw)]; exact surfChart_apply z₀ _ (defaultRad_spec p₀) hw
      have heT_q : eT (tmkE a) = a := by
        have ht_src : tmkE a ∈ eT.source := mem_extChartAt_tangent_source q₀ (tmkE a) hmem
        apply Prod.ext
        · show chartAt (E 2) p₀ (qmkE a.1) = a.1
          rw [qmkE_of_mem haH]; exact surfChart_apply z₀ _ (defaultRad_spec p₀) ha1
        · show tangentCoordChange (𝓡 2) (qmkE a.1) p₀
              (qmkE a.1) (dproj a.1 a.2) = a.2
          have hmd_ch : MDifferentiableAt (𝓡 2) (𝓡 2) (chartAt (E 2) p₀) (qmkE a.1) :=
            (contMDiffAt_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) _)
              hmem).mdifferentiableAt (by simp)
          have hcomp := DFunLike.congr_fun
            (mfderiv_comp a.1 hmd_ch ((qmkE_contMDiffAt haH).mdifferentiableAt (by simp))) a.2
          rw [hev.mfderiv_eq, mfderiv_id] at hcomp
          change a.2 = mfderiv (𝓡 2) (𝓡 2) (chartAt (E 2) p₀) (qmkE a.1) (dproj a.1 a.2) at hcomp
          refine Eq.trans ?_ hcomp.symm
          simp only [tangentCoordChange_def, mfderiv, hmd_ch, ↓reduceIte, writtenInExtChartAt,
            extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
            modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
          rfl
      have ht_src : tmkE a ∈ eT.source := mem_extChartAt_tangent_source q₀ (tmkE a) hmem
      conv_lhs => rw [← heT_q]
      exact eT.left_inv ht_src
    have hcomp_vf : ∀ (V : (q : TangentBundle (𝓡 2) HypSurf) → TangentSpace (𝓡 2).tangent q),
        IsSmoothVectorField (𝓡 2).tangent V →
        ∃ vL : E 2 × E 2 → E 2 × E 2, ContDiffAt ℝ ∞ vL (eT q₀) ∧
          ∀ᶠ a in 𝓝 (eT q₀), V (tmkE a) =
            mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE a (vL a) := by
      intro V hV
      let sV := fun q => TotalSpace.mk' (E 2 × E 2) q (V q)
      have hv_cd : ContDiffAt ℝ ∞
          (fun a : E 2 × E 2 =>
            (extChartAt (𝓡 2).tangent.tangent (sV q₀) (sV (eT.symm a))).2) (eT q₀) := by
        have h1 := (contMDiffAt_iff.mp (hV q₀)).2
        have hcd1 : ContDiffAt ℝ ∞ (extChartAt (𝓡 2).tangent.tangent (sV q₀) ∘ sV ∘ eT.symm) (eT q₀) :=
          h1.contDiffAt (by simp [modelWithCornersSelf_coe])
        exact contDiff_snd.contDiffAt.comp (eT q₀) hcd1
      refine ⟨_, hv_cd, ?_⟩
      filter_upwards [(isOpen_extChartAt_target q₀).mem_nhds hq₀_tgt] with a ha
      have ha_symm : eT.symm a = tmkE a := heT_symm_eq a ha
      have ht_src : tmkE a ∈ eT.source := by rw [← ha_symm]; exact eT.map_target ha
      have haH : a.1 ∈ H2Set := (defaultRad_spec p₀).2.1 (extChartAt_tangent_target_fst q₀ ha)
      have hev_symm : eT.symm =ᶠ[𝓝 a] tmkE := by
        filter_upwards [(isOpen_extChartAt_target q₀).mem_nhds ha] with b hb; exact heT_symm_eq b hb
      have heT_md : MDifferentiableAt (𝓡 2).tangent 𝓘(ℝ, E 2 × E 2) eT (tmkE a) :=
        contMDiffAt_extChartAt' (n := ∞) ht_src.1 |>.mdifferentiableAt (by simp)
      have hev_l : tmkE ∘ eT =ᶠ[𝓝 (tmkE a)] id := by
        filter_upwards [(isOpen_extChartAt_source q₀).mem_nhds ht_src] with q hq
        show tmkE (eT q) = q; rw [← heT_symm_eq (eT q) (eT.map_source hq), eT.left_inv hq]
      have hta_eq : eT (tmkE a) = a := by rw [← ha_symm, eT.right_inv ha]
      have ht_md : MDifferentiableAt 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (eT (tmkE a)) :=
        hta_eq.symm ▸ (tmkE_contMDiffAt haH).mdifferentiableAt (by simp)
      have hcomp := DFunLike.congr_fun
        (mfderiv_comp (tmkE a) ht_md heT_md) (V (tmkE a))
      rw [hev_l.mfderiv_eq, mfderiv_id] at hcomp
      change V (tmkE a) = mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (eT (tmkE a))
        (mfderiv (𝓡 2).tangent 𝓘(ℝ, E 2 × E 2) eT (tmkE a) (V (tmkE a))) at hcomp
      refine hcomp.trans ?_
      rw [hta_eq]
      have harg : (mfderiv (𝓡 2).tangent 𝓘(ℝ, E 2 × E 2) eT (tmkE a) (V (tmkE a)) : E 2 × E 2) =
          (extChartAt (𝓡 2).tangent.tangent (sV q₀) (sV (eT.symm a))).2 := by
        have hrng : Set.range ((𝓡 2).tangent) = Set.univ :=
          ModelWithCorners.Boundaryless.range_eq_univ
        rw [ha_symm]
        simp only [mfderiv, heT_md, ↓reduceIte, writtenInExtChartAt,
          extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
          hrng, fderivWithin_univ]
        show _ = tangentCoordChange (𝓡 2).tangent (tmkE a) q₀ (tmkE a) (V (tmkE a))
        simp only [tangentCoordChange_def, hrng, fderivWithin_univ]
        rfl
      congr 1
    obtain ⟨ξL, hξL_cd, hξL_eq⟩ := hcomp_vf Ξ hΞ
    obtain ⟨ζL, hζL_cd, hζL_eq⟩ := hcomp_vf Ζ hΖ
    let valFn : E 2 × E 2 → ℝ := fun a =>
      h2Inner a.1 (ξL a).1 (ζL a).1 +
        h2Inner a.1 ((ξL a).2 + h2Chris a.1 (ξL a).1 a.2)
                    ((ζL a).2 + h2Chris a.1 (ζL a).1 a.2)
    have hval_cd : ContDiffAt ℝ ∞ valFn (eT q₀) := by
      have ha0H : (eT q₀).1 ∈ H2Set := (defaultRad_spec p₀).2.1 (extChartAt_tangent_target_fst q₀ hq₀_tgt)
      have hin_cd : ∀ {f g : E 2 × E 2 → E 2},
          ContDiffAt ℝ ∞ f (eT q₀) → ContDiffAt ℝ ∞ g (eT q₀) →
          ContDiffAt ℝ ∞ (fun a => h2Inner a.1 (f a) (g a)) (eT q₀) := by
        intro f g hf hg
        have p0 : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        have p1 : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        exact (((p0.contDiffAt.comp (eT q₀) hf).mul (p0.contDiffAt.comp (eT q₀) hg)).add
          ((p1.contDiffAt.comp (eT q₀) hf).mul (p1.contDiffAt.comp (eT q₀) hg))).div
          ((p1.contDiffAt.comp (eT q₀) contDiffAt_fst).pow 2) (pow_ne_zero 2 ha0H.ne')
      have hch_cd : ∀ {f : E 2 × E 2 → E 2}, ContDiffAt ℝ ∞ f (eT q₀) →
          ContDiffAt ℝ ∞ (fun a => h2Chris a.1 (f a) a.2) (eT q₀) := by
        intro f hf
        have p0 : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        have p1 : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        have u0 := p0.contDiffAt.comp (eT q₀) hf; have u1 := p1.contDiffAt.comp (eT q₀) hf
        have v0 := p0.contDiffAt.comp (eT q₀) contDiffAt_snd; have v1 := p1.contDiffAt.comp (eT q₀) contDiffAt_snd
        have y1 := p1.contDiffAt.comp (eT q₀) contDiffAt_fst
        rw [contDiffAt_piLp]; intro i; fin_cases i
        · exact ((u0.mul v1).add (u1.mul v0)).neg.div y1 ha0H.ne'
        · exact ((u0.mul v0).sub (u1.mul v1)).div y1 ha0H.ne'
      exact (hin_cd (contDiffAt_fst.comp _ hξL_cd) (contDiffAt_fst.comp _ hζL_cd)).add
        (hin_cd ((contDiffAt_snd.comp _ hξL_cd).add (hch_cd (contDiffAt_fst.comp _ hξL_cd)))
                ((contDiffAt_snd.comp _ hζL_cd).add (hch_cd (contDiffAt_fst.comp _ hζL_cd))))
    have heT_sm : ContMDiffAt (𝓡 2).tangent 𝓘(ℝ, E 2 × E 2) ∞ eT q₀ :=
      contMDiffAt_extChartAt' hq₀_src.1
    refine (hval_cd.contMDiffAt.comp q₀ heT_sm).congr_of_eventuallyEq ?_
    have hev_a : ∀ᶠ a in 𝓝 (eT q₀),
        sasakiInner (tmkE a) (Ξ (tmkE a)) (Ζ (tmkE a)) = valFn a := by
      filter_upwards [(isOpen_extChartAt_target q₀).mem_nhds hq₀_tgt, hξL_eq, hζL_eq] with a ha h1 h2
      have haH : a.1 ∈ H2Set := (defaultRad_spec p₀).2.1 (extChartAt_tangent_target_fst q₀ ha)
      rw [sasakiInner_apply, h1, h2,
        proj_mfderiv_tmkE haH, proj_mfderiv_tmkE haH,
        hypK_mfderiv_tmkE haH, hypK_mfderiv_tmkE haH]
      change hypMetric.inner (qmkE a.1) _ _ + hypMetric.inner (qmkE a.1) _ _ = _
      rw [hypMetric_dproj haH, hypMetric_dproj haH]
    filter_upwards [(isOpen_extChartAt_source q₀).mem_nhds hq₀_src,
      heT_sm.continuousAt.preimage_mem_nhds hev_a] with q hq heq
    have hqt : tmkE (eT q) = q := by
      show tmkE (eT q) = q; rw [← heT_symm_eq (eT q) (eT.map_source hq), eT.left_inv hq]
    have hqt' : tmkE (eT q) = q := hqt; dsimp only [Function.comp_def]; rw [← heq, hqt']

lemma hypSasaki_isSasaki : IsSasakiMetric (𝓡 2) hypMetric hypConn hypSasaki :=
  ⟨hypK, hypK_isConnectionMapAt, fun q ξ ζ => sasakiInner_apply q ξ ζ⟩

@[local simp] lemma hypSasaki_tmkE {z : E 2} (hz : z ∈ H2Set) (v : E 2) (ξ ζ : E 2 × E 2) :
    hypSasaki.inner (tmkE (z, v))
      (mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (z, v) ξ)
      (mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (z, v) ζ) =
      h2Inner z ξ.1 ζ.1 + h2Inner z (ξ.2 + h2Chris z ξ.1 v) (ζ.2 + h2Chris z ζ.1 v) := by
  change sasakiInner _ _ _ = _
  rw [sasakiInner_apply, proj_mfderiv_tmkE hz, proj_mfderiv_tmkE hz,
    hypK_mfderiv_tmkE hz, hypK_mfderiv_tmkE hz]
  change hypMetric.inner (qmkE z) _ _ + hypMetric.inner (qmkE z) _ _ = _
  rw [hypMetric_dproj hz, hypMetric_dproj hz]

/-! ### Smooth `3`-manifold structure and induced Sasaki metric on `UnitTangentBundle` -/

abbrev UTB := UnitTangentBundle (𝓡 2) hypMetric

noncomputable def utPair (a : E 3) : E 2 × E 2 :=
  ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a 0, a 1],
   (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a 1 * Real.sin (a 2), a 1 * Real.cos (a 2)])

lemma utPair_contDiff : ContDiff ℝ ∞ utPair := by
  have p0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff (n := ∞))
  have p1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff (n := ∞))
  have p2 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff (n := ∞))
  refine ContDiff.prodMk ?_ ?_
  · rw [contDiff_piLp]; intro i; fin_cases i; exact p0; exact p1
  · rw [contDiff_piLp]; intro i; fin_cases i; exact p1.mul (Real.contDiff_sin.comp p2); exact p1.mul (Real.contDiff_cos.comp p2)

lemma utmk_mem_UTB {a : E 3} (ha : 0 < a 1) : tmkE (utPair a) ∈ UTB := by
  show hypMetric.inner (qmkE (utPair a).1) (dproj (utPair a).1 (utPair a).2)
    (dproj (utPair a).1 (utPair a).2) = 1
  have haH : (utPair a).1 ∈ H2Set := ha
  rw [hypMetric_dproj haH]
  show ((a 1 * Real.sin (a 2)) * (a 1 * Real.sin (a 2)) +
        (a 1 * Real.cos (a 2)) * (a 1 * Real.cos (a 2))) / (a 1) ^ 2 = 1
  have hne : a 1 ≠ 0 := ha.ne'
  field_simp [hne]
  linear_combination Real.sin_sq_add_cos_sq (a 2)

noncomputable def utmkSub (a : E 3) : UTB :=
  if ha : 0 < a 1 then ⟨tmkE (utPair a), utmk_mem_UTB ha⟩
  else ⟨tmkE (utPair ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0])),
        utmk_mem_UTB (show (0 : ℝ) < 1 by norm_num)⟩

lemma utmkSub_surj (x : UTB) : ∃ a : E 3, 0 < a 1 ∧ utmkSub a = x := by
  rcases x with ⟨⟨p, v⟩, hunit⟩
  set z := (Quotient.out p).1
  set vE : E 2 := v
  have hz : 0 < z 1 := (Quotient.out p).2
  change h2Inner z vE vE = 1 at hunit
  dsimp [h2Inner] at hunit
  have hsc : (vE 1 / z 1) ^ 2 + (vE 0 / z 1) ^ 2 = 1 := by
    have := (div_eq_one_iff_eq (pow_ne_zero 2 hz.ne')).mp hunit
    field_simp [hz.ne']; linarith
  let ζ : ℂ := ⟨vE 1 / z 1, vE 0 / z 1⟩
  have hnorm : ‖ζ‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [ζ, ← sq, hsc, Real.sqrt_one]
  let φ := Complex.arg ζ
  have hcos : Real.cos φ = vE 1 / z 1 := by
    have := Complex.cos_arg (show ζ ≠ 0 by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm)
    simpa [φ, ζ, hnorm] using this
  have hsin : Real.sin φ = vE 0 / z 1 := by
    have := Complex.sin_arg ζ
    simpa [φ, ζ, hnorm] using this
  let a : E 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![z 0, z 1, φ]
  have ha1 : 0 < a 1 := hz
  refine ⟨a, ha1, ?_⟩
  simp only [utmkSub, dif_pos ha1]
  apply Subtype.ext
  have hza : (utPair a).1 = z := by ext i; fin_cases i <;> rfl
  have hva : (utPair a).2 = v := by
    ext i; fin_cases i
    · show z 1 * Real.sin φ = vE 0; rw [hsin, mul_div_cancel₀ _ hz.ne']
    · show z 1 * Real.cos φ = vE 1; rw [hcos, mul_div_cancel₀ _ hz.ne']
  dsimp [tmkE]; rw [hza, hva]
  have hp : qmkE z = p := by rw [qmkE_of_mem hz]; exact Quotient.out_eq p
  exact tb_ext hp (cast_tangent_E2 hp _ _ (dproj_out_eq p v))

def IsGoodUTBall (a : E 3) (r : ℝ) : Prop :=
  0 < r ∧ r ≤ 1 ∧ IsGoodBall ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a 0, a 1]) r

lemma exists_goodUTBall {a : E 3} (ha : 0 < a 1) : ∃ r : ℝ, IsGoodUTBall a r := by
  let z : E 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a 0, a 1]
  obtain ⟨r₀, hr₀⟩ := exists_goodBall ⟨z, ha⟩
  let r := min r₀ 1
  have hr_pos : 0 < r := lt_min hr₀.1 zero_lt_one
  have hsub : Metric.ball z r ⊆ Metric.ball z r₀ := Metric.ball_subset_ball (min_le_left _ _)
  exact ⟨r, hr_pos, min_le_right _ _, hr_pos, hsub.trans hr₀.2.1,
    fun q hq hne w hw hgw => hr₀.2.2 q hq hne w (hsub hw) (hsub hgw)⟩

lemma utBall_base_mem {a b : E 3} {r : ℝ} (hb : b ∈ Metric.ball a r) :
    (utPair b).1 ∈ Metric.ball ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a 0, a 1]) r := by
  rw [Metric.mem_ball, EuclideanSpace.dist_eq] at hb ⊢
  refine lt_of_le_of_lt (Real.sqrt_le_sqrt ?_) hb
  simp only [Fin.sum_univ_two, Fin.sum_univ_three]
  have h0 : dist ((utPair b).1 0) (a 0) = dist (b 0) (a 0) := rfl
  have h1 : dist ((utPair b).1 1) (a 1) = dist (b 1) (a 1) := rfl
  have h2 := sq_nonneg (dist (b 2) (a 2))
  change dist (b 0) (a 0) ^ 2 + dist (b 1) (a 1) ^ 2 ≤ _; linarith

lemma utmkSub_injOn (a : E 3) (r : ℝ) (hr : IsGoodUTBall a r) :
    InjOn utmkSub (Metric.ball a r) := by
  intro b₁ hb₁ b₂ hb₂ heq
  have h1_ball := utBall_base_mem hb₁; have h2_ball := utBall_base_mem hb₂
  have hy1 : 0 < b₁ 1 := hr.2.2.2.1 h1_ball; have hy2 : 0 < b₂ 1 := hr.2.2.2.1 h2_ball
  simp only [utmkSub, dif_pos hy1, dif_pos hy2, Subtype.mk.injEq] at heq
  have hbase : qmkE (utPair b₁).1 = qmkE (utPair b₂).1 := congrArg TotalSpace.proj heq
  rw [qmkE_of_mem hy1, qmkE_of_mem hy2] at hbase
  have hz_eq : (utPair b₁).1 = (utPair b₂).1 := by
    rw [← surfChart_apply _ r hr.2.2 h1_ball, ← surfChart_apply _ r hr.2.2 h2_ball, hbase]
  have hx0 : b₁ 0 = b₂ 0 := congrArg (fun w : E 2 => w 0) hz_eq
  have hx1 : b₁ 1 = b₂ 1 := congrArg (fun w : E 2 => w 1) hz_eq
  have hv_eq : (utPair b₁).2 = (utPair b₂).2 := by
    have h1 : (show E 2 from dproj (utPair b₁).1 (utPair b₁).2) =
        (show E 2 from dproj (utPair b₂).1 (utPair b₂).2) :=
      congrArg (fun q : TangentBundle (𝓡 2) HypSurf => (q.snd : E 2)) heq
    have h2 : dproj (utPair b₁).1 (utPair b₁).2 = dproj (utPair b₁).1 (utPair b₂).2 := by
      have : (show E 2 from dproj (utPair b₁).1 (utPair b₁).2) =
          (show E 2 from dproj (utPair b₁).1 (utPair b₂).2) := by
        refine h1.trans ?_; rw [← hz_eq]
      exact cast_tangent_E2 rfl _ _ this
    have := congrArg (dprojInv (utPair b₁).1) h2
    rwa [dprojInv_dproj (show (utPair b₁).1 ∈ H2Set from hy1),
         dprojInv_dproj (show (utPair b₁).1 ∈ H2Set from hy1)] at this
  have hsin : Real.sin (b₁ 2) = Real.sin (b₂ 2) :=
    mul_left_cancel₀ hy1.ne' (by
      have h0 : b₁ 1 * Real.sin (b₁ 2) = b₂ 1 * Real.sin (b₂ 2) :=
        congrArg (fun w : E 2 => w 0) hv_eq
      rwa [← hx1] at h0)
  have hcos : Real.cos (b₁ 2) = Real.cos (b₂ 2) :=
    mul_left_cancel₀ hy1.ne' (by
      have h0 : b₁ 1 * Real.cos (b₁ 2) = b₂ 1 * Real.cos (b₂ 2) :=
        congrArg (fun w : E 2 => w 1) hv_eq
      rwa [← hx1] at h0)
  have hexp : Complex.exp (b₁ 2 * Complex.I) = Complex.exp (b₂ 2 * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  rcases hexp with ⟨k, hk⟩
  have hdiff : b₁ 2 - b₂ 2 = k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp [Complex.mul_im] at this; linarith
  have habs : |b₁ 2 - b₂ 2| < 2 := by
    have d1 : |b₁ 2 - a 2| < r :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b₁ - a) 2)
        (by rwa [Metric.mem_ball, dist_eq_norm] at hb₁)
    have d2 : |b₂ 2 - a 2| < r :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b₂ - a) 2)
        (by rwa [Metric.mem_ball, dist_eq_norm] at hb₂)
    have htri := abs_sub (b₁ 2 - a 2) (b₂ 2 - a 2)
    have : (b₁ 2 - a 2) - (b₂ 2 - a 2) = b₁ 2 - b₂ 2 := by ring
    rw [abs_lt] at d1 d2 ⊢; exact ⟨by linarith [hr.2.1], by linarith [hr.2.1]⟩
  have hk0 : k = 0 := by
    rw [hdiff, abs_mul, abs_of_pos two_pi_pos] at habs
    have hlt1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_gt_three]
    have hklt : (-1 : ℤ) < k ∧ k < 1 := abs_lt.mp (by exact_mod_cast hlt1)
    omega
  have hx2 : b₁ 2 = b₂ 2 := by rw [hk0] at hdiff; simp at hdiff; linarith
  ext i; fin_cases i; exact hx0; exact hx1; exact hx2

/-- Smooth angle recovery: if `(sin ∘ φ, cos ∘ φ)` is smooth and `φ` is continuous, then `φ` is
`C^∞`! -/
lemma contDiffAt_of_sin_cos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → ℝ} {x₀ : X} (hcont : ContinuousAt φ x₀)
    (hsin : ContDiffAt ℝ ∞ (fun x => Real.sin (φ x)) x₀)
    (hcos : ContDiffAt ℝ ∞ (fun x => Real.cos (φ x)) x₀) :
    ContDiffAt ℝ ∞ φ x₀ := by
  let num : X → ℝ := fun x =>
    Real.sin (φ x) * Real.cos (φ x₀) - Real.cos (φ x) * Real.sin (φ x₀)
  let den : X → ℝ := fun x =>
    Real.cos (φ x) * Real.cos (φ x₀) + Real.sin (φ x) * Real.sin (φ x₀)
  have hden0 : den x₀ ≠ 0 := by
    have h1 : den x₀ = 1 := by
      dsimp [den]; linear_combination Real.sin_sq_add_cos_sq (φ x₀)
    rw [h1]; exact one_ne_zero
  have hcd : ContDiffAt ℝ ∞ (fun x => φ x₀ + Real.arctan (num x / den x)) x₀ :=
    contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp x₀
      (((hsin.mul contDiffAt_const).sub (hcos.mul contDiffAt_const)).div
        ((hcos.mul contDiffAt_const).add (hsin.mul contDiffAt_const)) hden0))
  refine hcd.congr_of_eventuallyEq ?_
  have hpi2 : 0 < Real.pi / 2 := by positivity
  filter_upwards [hcont.preimage_mem_nhds
    (Ioo_mem_nhds (by linarith : φ x₀ - Real.pi / 2 < φ x₀)
      (by linarith : φ x₀ + Real.pi / 2 > φ x₀))] with x hx
  have htan : num x / den x = Real.tan (φ x - φ x₀) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub]
  show φ x = φ x₀ + Real.arctan (num x / den x)
  rw [htan, Real.arctan_tan (by linarith [hx.1]) (by linarith [hx.2])]; ring

lemma utChart_fib_cont (zₐ : E 2) (r : ℝ) (hrB : IsGoodBall zₐ r) (x₀ : UTB)
    (hmem : x₀.1.proj ∈ (surfChart zₐ r hrB).source) :
    ContinuousAt (fun x : UTB =>
      mfderiv (𝓡 2) (𝓡 2) (surfChart zₐ r hrB) x.1.proj x.1.snd) x₀ := by
  let eB := surfChart zₐ r hrB
  let q₀ := x₀.1
  have hproj_cont : Continuous (fun x : UTB => x.1.proj) :=
    ((contMDiff_proj (TangentSpace (𝓡 2)) : ContMDiff (𝓡 2).tangent (𝓡 2) ∞
      (Bundle.TotalSpace.proj : TangentBundle (𝓡 2) HypSurf → HypSurf))).continuous.comp
      continuous_subtype_val
  have hch_cont : ContinuousAt (fun x : UTB => extChartAt (𝓡 2).tangent q₀ x.1) x₀ :=
    (continuousAt_extChartAt (I := (𝓡 2).tangent) q₀).comp continuous_subtype_val.continuousAt
  let c₀ := chartAt (E 2) q₀.proj
  have htr : ContDiffOn ℝ ∞ (eB ∘ c₀.symm) (c₀.target ∩ c₀.symm ⁻¹' eB.source) :=
    surfChart_transition_contDiffOn _ _ (defaultRad_spec q₀.proj) zₐ r hrB
  have hx₀_dom : c₀ q₀.proj ∈ c₀.target ∩ c₀.symm ⁻¹' eB.source :=
    ⟨c₀.map_source (mem_chart_source _ _),
     by simp only [mem_preimage, c₀.left_inv (mem_chart_source _ _)]; exact hmem⟩
  have hdom_o : IsOpen (c₀.target ∩ c₀.symm ⁻¹' eB.source) :=
    c₀.continuousOn_invFun.isOpen_inter_preimage c₀.open_target eB.open_source
  have htr' : ContinuousAt (fderiv ℝ (eB ∘ c₀.symm)) (c₀ q₀.proj) :=
    (((htr _ hx₀_dom).contDiffAt (hdom_o.mem_nhds hx₀_dom)).fderiv_right
      (m := ∞) (by simp)).continuousAt
  have hfst_c : ContinuousAt (fun x : UTB => (extChartAt (𝓡 2).tangent q₀ x.1).1) x₀ :=
    continuous_fst.continuousAt.comp hch_cont
  have hsnd_c : ContinuousAt (fun x : UTB => (extChartAt (𝓡 2).tangent q₀ x.1).2) x₀ :=
    continuous_snd.continuousAt.comp hch_cont
  have htr_comp : ContinuousAt
      (fun x : UTB => fderiv ℝ (eB ∘ c₀.symm) ((extChartAt (𝓡 2).tangent q₀ x.1).1)) x₀ :=
    ContinuousAt.comp (g := fderiv ℝ (eB ∘ c₀.symm)) (by exact htr') hfst_c
  have htot : ContinuousAt
      (fun x : UTB => fderiv ℝ (eB ∘ c₀.symm)
        ((extChartAt (𝓡 2).tangent q₀ x.1).1) ((extChartAt (𝓡 2).tangent q₀ x.1).2)) x₀ :=
    htr_comp.clm_apply hsnd_c
  refine htot.congr ?_
  filter_upwards [hproj_cont.continuousAt.preimage_mem_nhds
    ((c₀.open_source.inter eB.open_source).mem_nhds
      ⟨mem_chart_source _ _, hmem⟩)] with x ⟨hxc, hxe⟩
  have hc_md := (contMDiffAt_of_mem_maximalAtlas (n := ∞)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) q₀.proj) hxc).mdifferentiableAt (by simp)
  have h1 : mfderiv (𝓡 2) (𝓡 2) eB x.1.proj =
      (fderiv ℝ (eB ∘ c₀.symm) (c₀ x.1.proj)).comp (mfderiv (𝓡 2) (𝓡 2) c₀ x.1.proj) := by
    have hdom_x : c₀ x.1.proj ∈ c₀.target ∩ c₀.symm ⁻¹' eB.source :=
      ⟨c₀.map_source hxc, by simp [c₀.left_inv hxc, hxe]⟩
    have htr_md := (((htr _ hdom_x).contDiffAt
      (hdom_o.mem_nhds hdom_x)).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    have hev : (eB ∘ c₀.symm) ∘ c₀ =ᶠ[𝓝 x.1.proj] eB := by
      filter_upwards [c₀.open_source.mem_nhds hxc] with p hp; simp [c₀.left_inv hp]
    rw [← hev.mfderiv_eq, mfderiv_comp x.1.proj htr_md.mdifferentiableAt hc_md, htr_md.mfderiv]
    rfl
  have h2 : (extChartAt (𝓡 2).tangent q₀ x.1).2 =
      (mfderiv (𝓡 2) (𝓡 2) c₀ x.1.proj x.1.snd : E 2) := by
    have hc_md' : MDifferentiableAt (𝓡 2) (𝓡 2) c₀ x.1.proj := hc_md
    show tangentCoordChange (𝓡 2) x.1.proj q₀.proj x.1.proj x.1.snd = _
    simp only [tangentCoordChange_def, mfderiv, hc_md', ↓reduceIte, writtenInExtChartAt,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
      modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, c₀]
    rfl
  change fderiv ℝ (eB ∘ c₀.symm) (c₀ x.1.proj) ((extChartAt (𝓡 2).tangent q₀ x.1).2) = _
  rw [h2]; exact (DFunLike.congr_fun h1 x.1.snd).symm

lemma utChart_recov_eq (zₐ : E 2) (r : ℝ) (hrB : IsGoodBall zₐ r) (θ₀ : ℝ) (x : UTB)
    (hxe : x.1.proj ∈ (surfChart zₐ r hrB).source) :
    let eB := surfChart zₐ r hrB
    let w := eB x.1.proj
    let v : E 2 := mfderiv (𝓡 2) (𝓡 2) eB x.1.proj x.1.snd
    let rot : ℂ := (⟨v 1 / w 1, v 0 / w 1⟩ : ℂ) * Complex.exp (-(θ₀ : ℂ) * Complex.I)
    utmkSub ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![w 0, w 1, θ₀ + Complex.arg rot]) = x := by
  intro eB w v rot
  have hw_mem : w ∈ Metric.ball zₐ r := eB.map_source hxe
  have hwH : w ∈ H2Set := hrB.2.1 hw_mem
  have hyb : (0 : ℝ) < w 1 := hwH
  have hproj_eq : qmkE w = x.1.proj := by
    rw [qmkE_of_mem hwH, ← surfChart_inv zₐ r hrB hw_mem, eB.left_inv hxe]
  have he_md := (contMDiffAt_of_mem_maximalAtlas (n := ∞) (surfChart_mem_maximalAtlas zₐ r hrB)
    hxe).mdifferentiableAt (by simp)
  have hev : eB ∘ qmkE =ᶠ[𝓝 w] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw_mem] with u hu
    show eB (qmkE u) = u; rw [qmkE_of_mem (hrB.2.1 hu), surfChart_apply zₐ r hrB hu]
  have hd_v : dproj w v = hproj_eq.symm ▸ x.1.snd := by
    have he_md' : MDifferentiableAt (𝓡 2) (𝓡 2) eB (qmkE w) := hproj_eq.symm ▸ he_md
    have hc1 := DFunLike.congr_fun
      (mfderiv_comp w he_md' ((qmkE_contMDiffAt hwH).mdifferentiableAt (by simp)))
      (dprojInv w (hproj_eq.symm ▸ x.1.snd))
    rw [hev.mfderiv_eq, mfderiv_id] at hc1
    change dprojInv w (hproj_eq.symm ▸ x.1.snd) = _ at hc1
    have hv_eq : dprojInv w (hproj_eq.symm ▸ x.1.snd) = v := by
      refine hc1.trans ?_
      change mfderiv (𝓡 2) (𝓡 2) eB (qmkE w) (dproj w (dprojInv w (hproj_eq.symm ▸ x.1.snd))) = v
      rw [dproj_dprojInv hwH]
      dsimp only [v]
      have hgen : ∀ (p₁ p₂ : HypSurf) (h : p₁ = p₂) (u : TangentSpace (𝓡 2) p₂),
          mfderiv (𝓡 2) (𝓡 2) eB p₁ (h.symm ▸ u) = mfderiv (𝓡 2) (𝓡 2) eB p₂ u := by
        rintro _ _ rfl _; rfl
      exact hgen _ _ hproj_eq x.1.snd
    rw [← hv_eq, dproj_dprojInv hwH]
  have hunit : (v 1 / w 1) ^ 2 + (v 0 / w 1) ^ 2 = 1 := by
    have hnorm : hypMetric.inner x.1.proj x.1.snd x.1.snd = 1 := x.2
    have h1 : hypMetric.inner (qmkE w) (dproj w v) (dproj w v) = 1 := by
      rw [hd_v]
      have hgen : ∀ (p₁ p₂ : HypSurf) (h : p₁ = p₂) (u : TangentSpace (𝓡 2) p₂),
          hypMetric.inner p₂ u u = 1 → hypMetric.inner p₁ (h.symm ▸ u) (h.symm ▸ u) = 1 := by
        rintro _ _ rfl _ hu; exact hu
      exact hgen _ _ hproj_eq x.1.snd hnorm
    rw [hypMetric_dproj hwH] at h1
    dsimp [h2Inner] at h1
    field_simp [hyb.ne'] at h1 ⊢; linarith
  have hrot_n : ‖rot‖ = 1 := by
    dsimp only [rot]
    rw [norm_mul, show -(θ₀ : ℂ) * Complex.I = ((-θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [Complex.norm_def, Complex.normSq_mk]; simp [← sq, hunit]
  have hcs : Complex.exp (((θ₀ + Complex.arg rot : ℝ) : ℂ) * Complex.I) =
      (⟨v 1 / w 1, v 0 / w 1⟩ : ℂ) := by
    have harg := Complex.norm_mul_exp_arg_mul_I rot
    rw [hrot_n, Complex.ofReal_one, one_mul] at harg
    push_cast; rw [add_mul, Complex.exp_add, mul_comm (Complex.exp _), harg]
    dsimp only [rot]; rw [mul_assoc, ← Complex.exp_add]; simp
  have hcos : Real.cos (θ₀ + Complex.arg rot) = v 1 / w 1 := by
    have := congrArg Complex.re hcs
    rwa [Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im, mul_zero, mul_one, sub_zero, add_zero] at this
  have hsin : Real.sin (θ₀ + Complex.arg rot) = v 0 / w 1 := by
    have := congrArg Complex.im hcs
    rwa [Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      mul_one, mul_zero, add_zero, zero_add] at this
  let b : E 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![w 0, w 1, θ₀ + Complex.arg rot]
  have hpair : utPair b = (w, v) := by
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · ext i; fin_cases i
      · show w 1 * Real.sin (θ₀ + Complex.arg rot) = v 0
        rw [hsin, mul_div_cancel₀ _ hyb.ne']
      · show w 1 * Real.cos (θ₀ + Complex.arg rot) = v 1
        rw [hcos, mul_div_cancel₀ _ hyb.ne']
  apply Subtype.ext
  have hb1 : (0 : ℝ) < b 1 := hyb
  have hub : (utmkSub b).1 = tmkE (utPair b) := by simp [utmkSub, dif_pos hb1]
  rw [hub, hpair]; dsimp only [tmkE]; rw [hd_v]
  have hgen : ∀ (p₁ p₂ : HypSurf) (h : p₁ = p₂) (u : TangentSpace (𝓡 2) p₂),
      (⟨p₁, h.symm ▸ u⟩ : TangentBundle (𝓡 2) HypSurf) = ⟨p₂, u⟩ := by
    rintro _ _ rfl _; rfl
  exact hgen _ _ hproj_eq x.1.snd

/-- Openness of `utmkSub '' V` in `UTB` (for any open `V ⊆ ball a r`). -/
lemma isOpen_utmkSub_image (a : E 3) (r : ℝ) (hr : IsGoodUTBall a r)
    {V : Set (E 3)} (hVB : V ⊆ Metric.ball a r) (hVo : IsOpen V) :
    IsOpen (utmkSub '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨b₀, hb₀V, rfl⟩
  have hb₀B : b₀ ∈ Metric.ball a r := hVB hb₀V
  have hy₀ : 0 < b₀ 1 := hr.2.2.2.1 (utBall_base_mem hb₀B)
  set zₐ : E 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a 0, a 1]
  let eB := surfChart zₐ r hr.2.2
  have hmem_src : qmkE (utPair b₀).1 ∈ eB.source := by
    rw [qmkE_of_mem hy₀]; exact surfChart_mem zₐ r hr.2.2 (utBall_base_mem hb₀B)
  obtain ⟨ε, hε0, hεV⟩ := Metric.isOpen_iff.mp hVo b₀ hb₀V
  let ε' := min (ε / 2) 1
  have hε'0 : 0 < ε' := lt_min (half_pos hε0) zero_lt_one
  have hproj_cont : Continuous (fun x : UTB => x.1.proj) :=
    tm_proj_cont.comp continuous_subtype_val
  let q₀ := (utmkSub b₀).1
  have hq₀_eq : q₀ = tmkE (utPair b₀) := by simp [q₀, utmkSub, dif_pos hy₀]
  have hw_cont : ContinuousAt (fun x : UTB => eB x.1.proj) (utmkSub b₀) :=
    (eB.continuousOn _ (by show q₀.proj ∈ eB.source; rw [hq₀_eq]; exact hmem_src)).continuousAt
      (eB.open_source.mem_nhds (by show q₀.proj ∈ eB.source; rw [hq₀_eq]; exact hmem_src))
      |>.comp hproj_cont.continuousAt
  have hfib_cont : ContinuousAt
      (fun x : UTB => mfderiv (𝓡 2) (𝓡 2) eB x.1.proj x.1.snd) (utmkSub b₀) :=
    utChart_fib_cont zₐ r hr.2.2 (utmkSub b₀)
      (by show q₀.proj ∈ eB.source; rw [hq₀_eq]; exact hmem_src)
  have hw0 : eB (utmkSub b₀).1.proj = (utPair b₀).1 := by
    show eB q₀.proj = _; rw [hq₀_eq]
    show eB (qmkE (utPair b₀).1) = _
    rw [qmkE_of_mem hy₀, surfChart_apply zₐ r hr.2.2 (utBall_base_mem hb₀B)]
  have hfib0 : mfderiv (𝓡 2) (𝓡 2) eB (utmkSub b₀).1.proj (utmkSub b₀).1.snd = (utPair b₀).2 := by
    change mfderiv (𝓡 2) (𝓡 2) eB q₀.proj q₀.snd = _
    have hev : eB ∘ qmkE =ᶠ[𝓝 (utPair b₀).1] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (utBall_base_mem hb₀B)] with w hw
      show eB (qmkE w) = w; rw [qmkE_of_mem (hr.2.2.2.1 hw), surfChart_apply zₐ r hr.2.2 hw]
    have he_md := (contMDiffAt_of_mem_maximalAtlas (n := ∞) (surfChart_mem_maximalAtlas zₐ r hr.2.2)
      hmem_src).mdifferentiableAt (by simp)
    have hcomp := DFunLike.congr_fun
      (mfderiv_comp (utPair b₀).1 he_md ((qmkE_contMDiffAt hy₀).mdifferentiableAt (by simp)))
      (utPair b₀).2
    rw [hev.mfderiv_eq, mfderiv_id] at hcomp
    have hc' : (utPair b₀).2 = mfderiv (𝓡 2) (𝓡 2) eB (qmkE (utPair b₀).1)
        (dproj (utPair b₀).1 (utPair b₀).2) := hcomp
    rw [hq₀_eq]; exact hc'.symm
  let rotC : UTB → ℂ := fun x =>
    let w := eB x.1.proj
    let v := mfderiv (𝓡 2) (𝓡 2) eB x.1.proj x.1.snd
    (⟨(show E 2 from v) 1 / w 1, (show E 2 from v) 0 / w 1⟩ : ℂ) * Complex.exp (-(b₀ 2 : ℂ) * Complex.I)
  have hrot0 : rotC (utmkSub b₀) = 1 := by
    dsimp only [rotC]; rw [hfib0, hw0]
    have h1 : (utPair b₀).2 1 / (utPair b₀).1 1 = Real.cos (b₀ 2) :=
      mul_div_cancel_left₀ _ hy₀.ne'
    have h0 : (utPair b₀).2 0 / (utPair b₀).1 1 = Real.sin (b₀ 2) :=
      mul_div_cancel_left₀ _ hy₀.ne'
    rw [h1, h0]
    have hc : (⟨Real.cos (b₀ 2), Real.sin (b₀ 2)⟩ : ℂ) = Complex.exp ((b₀ 2 : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    rw [hc, ← Complex.exp_add]; simp
  have hrot_cont : ContinuousAt rotC (utmkSub b₀) := by
    have cw1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp hw_cont
    have cv0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp hfib_cont
    have cv1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp hfib_cont
    have hw1_ne : (eB (utmkSub b₀).1.proj) 1 ≠ 0 := by rw [hw0]; exact hy₀.ne'
    have hmk : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) :=
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul
          (continuous_const (y := Complex.I)))).congr fun ⟨x, y⟩ => by
        apply Complex.ext <;> simp
    exact (hmk.continuousAt.comp ((cv1.div cw1 hw1_ne).prodMk (cv0.div cw1 hw1_ne))).mul
      continuousAt_const
  let recov : UTB → E 3 := fun x =>
    let w := eB x.1.proj
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![w 0, w 1, b₀ 2 + Complex.arg (rotC x)]
  have hrec0 : recov (utmkSub b₀) = b₀ := by
    ext i; fin_cases i
    · show (eB (utmkSub b₀).1.proj) 0 = b₀ 0; rw [hw0]; rfl
    · show (eB (utmkSub b₀).1.proj) 1 = b₀ 1; rw [hw0]; rfl
    · show b₀ 2 + Complex.arg (rotC (utmkSub b₀)) = b₀ 2; rw [hrot0, Complex.arg_one, add_zero]
  have hrec_cont : ContinuousAt recov (utmkSub b₀) := by
    have harg : ContinuousAt (fun x => Complex.arg (rotC x)) (utmkSub b₀) :=
      (Complex.continuousAt_arg (by rw [hrot0]; exact Or.inl zero_lt_one)).comp hrot_cont
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp hw_cont
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp hw_cont
    · exact continuousAt_const.add harg
  filter_upwards [hproj_cont.continuousAt.preimage_mem_nhds
      (eB.open_source.mem_nhds (by show q₀.proj ∈ eB.source; rw [hq₀_eq]; exact hmem_src)),
    hrec_cont.preimage_mem_nhds (by rw [hrec0]; exact hVo.mem_nhds hb₀V)] with x hxe hxV
  refine ⟨recov x, hxV, ?_⟩
  exact utChart_recov_eq zₐ r hr.2.2 (b₀ 2) x hxe
noncomputable def utChart (a : E 3) (r : ℝ) (hr : IsGoodUTBall a r) :
    OpenPartialHomeomorph UTB (E 3) :=
  let B := Metric.ball a r
  let toF := Function.invFunOn utmkSub B
  have hinj := utmkSub_injOn a r hr
  { toFun := toF
    invFun := utmkSub
    source := utmkSub '' B
    target := B
    map_source' := by rintro _ ⟨b, hb, rfl⟩; exact Function.invFunOn_mem ⟨b, hb, rfl⟩
    map_target' := fun b hb => ⟨b, hb, rfl⟩
    left_inv' := by rintro _ ⟨b, hb, rfl⟩; exact Function.invFunOn_eq ⟨b, hb, rfl⟩
    right_inv' := fun b hb => hinj (Function.invFunOn_mem ⟨b, hb, rfl⟩) hb
      (Function.invFunOn_eq ⟨b, hb, rfl⟩)
    open_source := isOpen_utmkSub_image a r hr Subset.rfl Metric.isOpen_ball
    open_target := Metric.isOpen_ball
    continuousOn_toFun := by
      rw [continuousOn_open_iff (isOpen_utmkSub_image a r hr Subset.rfl Metric.isOpen_ball)]
      intro V hV
      have heq : utmkSub '' B ∩ toF ⁻¹' V = utmkSub '' (B ∩ V) := by
        ext x; constructor
        · rintro ⟨⟨b, hb, rfl⟩, hxV⟩
          have : toF (utmkSub b) = b := hinj (Function.invFunOn_mem ⟨b, hb, rfl⟩) hb
            (Function.invFunOn_eq ⟨b, hb, rfl⟩)
          change toF (utmkSub b) ∈ V at hxV; rw [this] at hxV; exact ⟨b, ⟨hb, hxV⟩, rfl⟩
        · rintro ⟨b, ⟨hb, hbV⟩, rfl⟩
          have : toF (utmkSub b) = b := hinj (Function.invFunOn_mem ⟨b, hb, rfl⟩) hb
            (Function.invFunOn_eq ⟨b, hb, rfl⟩)
          exact ⟨⟨b, hb, rfl⟩, by change toF (utmkSub b) ∈ V; rwa [this]⟩
      rw [heq]; exact isOpen_utmkSub_image a r hr inter_subset_left (Metric.isOpen_ball.inter hV)
    continuousOn_invFun := fun b hb => by
      have hy : 0 < b 1 := hr.2.2.2.1 (utBall_base_mem hb)
      have hsm : ContMDiffAt (𝓡 3) (𝓡 2).tangent ∞ (tmkE ∘ utPair) b :=
        (tmkE_contMDiffAt (a := utPair b) hy).comp b utPair_contDiff.contDiffAt.contMDiffAt
      have hc : ContinuousAt utmkSub b := by
        have h1 : ContinuousAt (fun c : E 3 => (utmkSub c).1) b :=
          hsm.continuousAt.congr (by
            filter_upwards [Metric.isOpen_ball.mem_nhds hb] with c hc
            have hyc : 0 < c 1 := hr.2.2.2.1 (utBall_base_mem hc)
            simp [utmkSub, dif_pos hyc])
        exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h1
      exact hc.continuousWithinAt }

lemma utChart_transition_contDiffOn (a₁ : E 3) (r₁ : ℝ) (h₁ : IsGoodUTBall a₁ r₁)
    (a₂ : E 3) (r₂ : ℝ) (h₂ : IsGoodUTBall a₂ r₂) :
    ContDiffOn ℝ ∞ ((utChart a₂ r₂ h₂) ∘ (utChart a₁ r₁ h₁).symm)
      ((utChart a₁ r₁ h₁).target ∩
        (utChart a₁ r₁ h₁).symm ⁻¹' (utChart a₂ r₂ h₂).source) := by
  set f := (utChart a₂ r₂ h₂) ∘ (utChart a₁ r₁ h₁).symm
  have hf_cont : ContinuousOn f
      ((utChart a₁ r₁ h₁).target ∩ (utChart a₁ r₁ h₁).symm ⁻¹' (utChart a₂ r₂ h₂).source) :=
    (utChart a₂ r₂ h₂).continuousOn.comp ((utChart a₁ r₁ h₁).continuousOn_symm.mono inter_subset_left) (fun _ h => h.2)
  have hdom_open : IsOpen
      ((utChart a₁ r₁ h₁).target ∩ (utChart a₁ r₁ h₁).symm ⁻¹' (utChart a₂ r₂ h₂).source) :=
    (utChart a₁ r₁ h₁).continuousOn_invFun.isOpen_inter_preimage
      (utChart a₁ r₁ h₁).open_target (utChart a₂ r₂ h₂).open_source
  intro b₀ hb₀
  have hcont_at : ContinuousAt f b₀ := (hf_cont b₀ hb₀).continuousAt (hdom_open.mem_nhds hb₀)
  have hy₁ : 0 < b₀ 1 := h₁.2.2.2.1 (utBall_base_mem hb₀.1)
  have hc₂ : f b₀ ∈ Metric.ball a₂ r₂ := (utChart a₂ r₂ h₂).map_source hb₀.2
  have hy₂ : 0 < (f b₀) 1 := h₂.2.2.2.1 (utBall_base_mem hc₂)
  have heq0 : utmkSub (f b₀) = utmkSub b₀ := (utChart a₂ r₂ h₂).left_inv hb₀.2
  have hbase0 : qmk ⟨(utPair b₀).1, hy₁⟩ = qmk ⟨(utPair (f b₀)).1, hy₂⟩ := by
    have := congrArg (fun x : UTB => x.1.proj) heq0.symm
    simp only [utmkSub, dif_pos hy₁, dif_pos hy₂, tmkE] at this
    rwa [qmkE_of_mem (show (utPair b₀).1 ∈ H2Set from hy₁), qmkE_of_mem (show (utPair (f b₀)).1 ∈ H2Set from hy₂)] at this
  rcases Quotient.exact hbase0 with ⟨q, hq, hqb⟩
  let g := qToSL2 q hq.1
  have hgb_ball : g.act (utPair b₀).1 ∈
      Metric.ball ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a₂ 0, a₂ 1]) r₂ :=
    hqb.symm ▸ utBall_base_mem hc₂
  have hg_cont : ContinuousAt (fun b : E 3 => g.act (utPair b).1) b₀ :=
    ((g.act_contDiffOn _ hy₁).contDiffAt (isOpen_H2Set.mem_nhds hy₁)).continuousAt.comp
      (contDiff_fst.comp utPair_contDiff).continuous.continuousAt
  have hrel : ∀ᶠ b in 𝓝 b₀,
      (utPair (f b)).1 = g.act (utPair b).1 ∧
      (utPair (f b)).2 = g.dact (utPair b).1 (utPair b).2 := by
    filter_upwards [hdom_open.mem_nhds hb₀,
      hg_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hgb_ball)] with b hb hgb
    have hyb : 0 < b 1 := h₁.2.2.2.1 (utBall_base_mem hb.1)
    have hfb : f b ∈ Metric.ball a₂ r₂ := (utChart a₂ r₂ h₂).map_source hb.2
    have hyf : 0 < (f b) 1 := h₂.2.2.2.1 (utBall_base_mem hfb)
    have heq : tmkE (utPair (f b)) = tmkE (utPair b) := by
      have hli : utmkSub (f b) = utmkSub b := (utChart a₂ r₂ h₂).left_inv hb.2
      have := congrArg Subtype.val hli
      simpa [utmkSub, dif_pos hyb, dif_pos hyf] using this
    have heq' : tmkE (utPair (f b)) = tmkE (g.act (utPair b).1, g.dact (utPair b).1 (utPair b).2) :=
      heq.trans (tmkE_act q hq hyb (utPair b).2).symm
    have h1 : (utPair (f b)).1 = g.act (utPair b).1 := by
      have hp := congrArg TotalSpace.proj heq'
      dsimp [tmkE] at hp
      rw [qmkE_of_mem hyf, qmkE_of_mem (g.act_pos hyb)] at hp
      have e1 := surfChart_apply _ r₂ h₂.2.2 (utBall_base_mem hfb)
      have e2 := surfChart_apply _ r₂ h₂.2.2 hgb
      exact e1.symm.trans ((congrArg (surfChart _ r₂ h₂.2.2) hp).trans e2)
    refine ⟨h1, ?_⟩
    have hfib : (show E 2 from dproj (utPair (f b)).1 (utPair (f b)).2) =
        (show E 2 from dproj (g.act (utPair b).1) (g.dact (utPair b).1 (utPair b).2)) :=
      congrArg (fun q : TangentBundle (𝓡 2) HypSurf => (q.snd : E 2)) heq'
    rw [h1] at hfib
    have := congrArg (dprojInv (g.act (utPair b).1)) hfib
    rwa [dprojInv_dproj (g.act_pos hyb), dprojInv_dproj (g.act_pos hyb)] at this
  have hbase_cd : ContDiffAt ℝ ∞ (fun b : E 3 => g.act (utPair b).1) b₀ :=
    ((g.act_contDiffOn _ hy₁).contDiffAt (isOpen_H2Set.mem_nhds hy₁)).comp b₀
      (contDiff_fst.comp utPair_contDiff).contDiffAt
  have hfib_cd : ContDiffAt ℝ ∞ (fun b : E 3 => g.dact (utPair b).1 (utPair b).2) b₀ := by
    have p0 : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have p1 : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hu1 := (contDiff_fst.comp utPair_contDiff).contDiffAt (x := b₀)
    have hu2 := (contDiff_snd.comp utPair_contDiff).contDiffAt (x := b₀)
    have hp := (contDiffAt_const (c := g.c).mul (p0.contDiffAt.comp b₀ hu1)).add (contDiffAt_const (c := g.d))
    have hqv := contDiffAt_const (c := g.c).mul (p1.contDiffAt.comp b₀ hu1)
    have hD := ((hp.pow 2).add (hqv.pow 2)).pow 2
    have hDne : (g.denSq (utPair b₀).1) ^ 2 ≠ 0 := pow_ne_zero 2 (g.denSq_pos hy₁).ne'
    have hal := ((hp.pow 2).sub (hqv.pow 2)).div hD hDne
    have hbe := ((contDiffAt_const (c := (2 : ℝ)).mul hp).mul hqv).neg.div hD hDne
    rw [contDiffAt_piLp]; intro i; fin_cases i
    · exact (hal.mul (p0.contDiffAt.comp b₀ hu2)).sub (hbe.mul (p1.contDiffAt.comp b₀ hu2))
    · exact (hbe.mul (p0.contDiffAt.comp b₀ hu2)).add (hal.mul (p1.contDiffAt.comp b₀ hu2))
  have hf0_cd : ContDiffAt ℝ ∞ (fun b => f b 0) b₀ :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ∞)).contDiffAt.comp b₀ hbase_cd).congr_of_eventuallyEq
      (by filter_upwards [hrel] with b hb; exact congrArg (fun w : E 2 => w 0) hb.1)
  have hf1_cd : ContDiffAt ℝ ∞ (fun b => f b 1) b₀ :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := ∞)).contDiffAt.comp b₀ hbase_cd).congr_of_eventuallyEq
      (by filter_upwards [hrel] with b hb; exact congrArg (fun w : E 2 => w 1) hb.1)
  have hsin_cd : ContDiffAt ℝ ∞ (fun b => Real.sin (f b 2)) b₀ :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ∞)).contDiffAt.comp b₀ hfib_cd).div
      hf1_cd hy₂.ne').congr_of_eventuallyEq (by
        filter_upwards [hrel, hf1_cd.continuousAt.eventually (lt_mem_nhds hy₂)] with b hb hyf
        have h0 : f b 1 * Real.sin (f b 2) = (g.dact (utPair b).1 (utPair b).2) 0 :=
          congrArg (fun w : E 2 => w 0) hb.2
        change Real.sin (f b 2) = (g.dact (utPair b).1 (utPair b).2) 0 / f b 1
        rw [← h0, mul_div_cancel_left₀ _ hyf.ne'])
  have hcos_cd : ContDiffAt ℝ ∞ (fun b => Real.cos (f b 2)) b₀ :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := ∞)).contDiffAt.comp b₀ hfib_cd).div
      hf1_cd hy₂.ne').congr_of_eventuallyEq (by
        filter_upwards [hrel, hf1_cd.continuousAt.eventually (lt_mem_nhds hy₂)] with b hb hyf
        have h1 : f b 1 * Real.cos (f b 2) = (g.dact (utPair b).1 (utPair b).2) 1 :=
          congrArg (fun w : E 2 => w 1) hb.2
        change Real.cos (f b 2) = (g.dact (utPair b).1 (utPair b).2) 1 / f b 1
        rw [← h1, mul_div_cancel_left₀ _ hyf.ne'])
  have hf2_cd : ContDiffAt ℝ ∞ (fun b => f b 2) b₀ :=
    contDiffAt_of_sin_cos ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp hcont_at)
      hsin_cd hcos_cd
  exact ContDiffAt.contDiffWithinAt (by
    rw [contDiffAt_piLp]; intro i; fin_cases i; exact hf0_cd; exact hf1_cd; exact hf2_cd)

noncomputable def utCenter (x : UTB) : E 3 := (utmkSub_surj x).choose
noncomputable def utRad (x : UTB) : ℝ := (exists_goodUTBall (utmkSub_surj x).choose_spec.1).choose
lemma utRad_spec (x : UTB) : IsGoodUTBall (utCenter x) (utRad x) :=
  (exists_goodUTBall (utmkSub_surj x).choose_spec.1).choose_spec

noncomputable instance unitAtlas : ChartedSpace (E 3) UTB where
  atlas := {e | ∃ (a : E 3) (r : ℝ) (hr : IsGoodUTBall a r), e = utChart a r hr}
  chartAt x := utChart (utCenter x) (utRad x) (utRad_spec x)
  mem_chart_source x :=
    ⟨utCenter x, Metric.mem_ball_self (utRad_spec x).1, (utmkSub_surj x).choose_spec.2⟩
  chart_mem_atlas _ := ⟨_, _, _, rfl⟩

instance unitIsManifold : IsManifold (𝓡 3) ∞ UTB where
  compatible := by
    rintro _ _ ⟨a₁, r₁, h₁, rfl⟩ ⟨a₂, r₂, h₂, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    exact ⟨by simpa [contDiffPregroupoid, Function.comp_def] using
                utChart_transition_contDiffOn a₁ r₁ h₁ a₂ r₂ h₂,
           by simpa [contDiffPregroupoid, Function.comp_def] using
                utChart_transition_contDiffOn a₂ r₂ h₂ a₁ r₁ h₁⟩

lemma utmkSub_contMDiffAt {a : E 3} (ha : 0 < a 1) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ utmkSub a := by
  obtain ⟨r, hr⟩ := exists_goodUTBall ha
  exact contMDiffAt_symm_of_mem_maximalAtlas (n := ∞)
    (StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ∞ (𝓡 3))
      (show utChart a r hr ∈ unitAtlas.atlas from ⟨a, r, hr, rfl⟩))
    (Metric.mem_ball_self hr.1)

lemma unitVal_contMDiff : ContMDiff (𝓡 3) (𝓡 2).tangent ∞ (Subtype.val : UTB → _) := by
  intro x
  let e := chartAt (E 3) x
  have hxs : x ∈ e.source := mem_chart_source _ x
  have hxt : e x ∈ e.target := e.map_source hxs
  have hy : 0 < (e x) 1 := (utRad_spec x).2.2.2.1 (utBall_base_mem hxt)
  have he_sm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) _) hxs
  have hmap : ContMDiffAt (𝓡 3) (𝓡 2).tangent ∞ (tmkE ∘ utPair) (e x) :=
    (tmkE_contMDiffAt (a := utPair (e x)) hy).comp (e x) utPair_contDiff.contDiffAt.contMDiffAt
  refine (hmap.comp x he_sm).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hxs] with y hy_s
  have hyt : e y ∈ e.target := e.map_source hy_s
  have hy1 : 0 < (e y) 1 := (utRad_spec x).2.2.2.1 (utBall_base_mem hyt)
  have hleft : utmkSub (e y) = y := e.left_inv hy_s
  dsimp only [Function.comp_def]
  have := congrArg Subtype.val hleft
  simpa [utmkSub, dif_pos hy1] using this.symm

lemma unitVal_immersion (x : UTB) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 2).tangent (Subtype.val : UTB → _) x) := by
  let a := utCenter x
  have ha : 0 < a 1 := (utmkSub_surj x).choose_spec.1
  have hax : utmkSub a = x := (utmkSub_surj x).choose_spec.2
  let e := chartAt (E 3) x
  have hea : e x = a := by
    rw [← hax]; exact e.right_inv (Metric.mem_ball_self (utRad_spec x).1)
  have hev : (Subtype.val ∘ utmkSub) =ᶠ[𝓝 a] (tmkE ∘ utPair) := by
    filter_upwards [Metric.ball_mem_nhds a (utRad_spec x).1] with b hb
    have hy : 0 < b 1 := (utRad_spec x).2.2.2.1 (utBall_base_mem hb)
    simp [utmkSub, dif_pos hy]
  have hut_d : Function.Injective (fderiv ℝ utPair a) := by
    intro w₁ w₂ hw
    have hd : ∀ i : Fin 3, (fderiv ℝ utPair a w₁).1 = (fderiv ℝ utPair a w₂).1 ∧
        (fderiv ℝ utPair a w₁).2 = (fderiv ℝ utPair a w₂).2 := fun _ =>
      ⟨congrArg Prod.fst hw, congrArg Prod.snd hw⟩
    have p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := a)
    have p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := a)
    have p2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := a)
    have h0 : w₁ 0 = w₂ 0 := by
      have hf : HasFDerivAt (fun b : E 3 => (utPair b).1 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) a := p0
      have hc := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp a
        (hasFDerivAt_fst.comp a (utPair_contDiff.differentiable (by simp) a).hasFDerivAt)).fderiv
      have heq := hf.fderiv.symm.trans hc
      exact (DFunLike.congr_fun heq w₁).trans
        ((show (fderiv ℝ utPair a w₁).1 0 = (fderiv ℝ utPair a w₂).1 0 from
          congrArg (fun p : E 2 × E 2 => p.1 0) hw).trans (DFunLike.congr_fun heq w₂).symm)
    have h1 : w₁ 1 = w₂ 1 := by
      have hf : HasFDerivAt (fun b : E 3 => (utPair b).1 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) a := p1
      have hc := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp a
        (hasFDerivAt_fst.comp a (utPair_contDiff.differentiable (by simp) a).hasFDerivAt)).fderiv
      have heq := hf.fderiv.symm.trans hc
      exact (DFunLike.congr_fun heq w₁).trans
        ((show (fderiv ℝ utPair a w₁).1 1 = (fderiv ℝ utPair a w₂).1 1 from
          congrArg (fun p : E 2 × E 2 => p.1 1) hw).trans (DFunLike.congr_fun heq w₂).symm)
    have h2s : a 1 * Real.cos (a 2) * (w₁ 2 - w₂ 2) = 0 := by
      have hf := p1.mul (Real.hasDerivAt_sin (a 2) |>.comp_hasFDerivAt a p2)
      have hc := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp a
        (hasFDerivAt_snd.comp a (utPair_contDiff.differentiable (by simp) a).hasFDerivAt)).fderiv
      have e1 := DFunLike.congr_fun (hf.fderiv.symm.trans hc) w₁
      have e2 := DFunLike.congr_fun (hf.fderiv.symm.trans hc) w₂
      simp only [ContinuousLinearMap.comp_apply, add_apply,
        smul_apply,
        PiLp.proj_apply, smul_eq_mul, hw] at e1 e2
      have := e1.trans e2.symm; rw [h1] at this; linarith
    have h2c : a 1 * (-Real.sin (a 2)) * (w₁ 2 - w₂ 2) = 0 := by
      have hf := p1.mul (Real.hasDerivAt_cos (a 2) |>.comp_hasFDerivAt a p2)
      have hc := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp a
        (hasFDerivAt_snd.comp a (utPair_contDiff.differentiable (by simp) a).hasFDerivAt)).fderiv
      have e1 := DFunLike.congr_fun (hf.fderiv.symm.trans hc) w₁
      have e2 := DFunLike.congr_fun (hf.fderiv.symm.trans hc) w₂
      simp only [ContinuousLinearMap.comp_apply, add_apply,
        smul_apply,
        PiLp.proj_apply, smul_eq_mul, hw] at e1 e2
      have := e1.trans e2.symm; rw [h1] at this; linarith
    have h2 : w₁ 2 = w₂ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (a 2)
      have : (a 1) ^ 2 * (w₁ 2 - w₂ 2) ^ 2 = 0 := by
        calc (a 1) ^ 2 * (w₁ 2 - w₂ 2) ^ 2
            = (a 1) ^ 2 * (Real.sin (a 2) ^ 2 + Real.cos (a 2) ^ 2) * (w₁ 2 - w₂ 2) ^ 2 := by
                rw [hsc, mul_one]
          _ = (a 1 * (-Real.sin (a 2)) * (w₁ 2 - w₂ 2)) ^ 2 +
              (a 1 * Real.cos (a 2) * (w₁ 2 - w₂ 2)) ^ 2 := by ring
          _ = 0 := by rw [h2c, h2s]; ring
      have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 ha.ne')
      nlinarith [sq_nonneg (w₁ 2 - w₂ 2)]
    ext i; fin_cases i; exact h0; exact h1; exact h2
  have htmk_inj : Function.Injective
      (mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (utPair a)) := by
    intro ξ₁ ξ₂ h
    have haH : (utPair a).1 ∈ H2Set := ha
    have h1 : dproj (utPair a).1 ξ₁.1 = dproj (utPair a).1 ξ₂.1 :=
      (proj_mfderiv_tmkE haH (utPair a).2 ξ₁.1 ξ₁.2).symm.trans
        ((congrArg (mfderiv (𝓡 2).tangent (𝓡 2) TotalSpace.proj (tmkE (utPair a))) h).trans
          (proj_mfderiv_tmkE haH (utPair a).2 ξ₂.1 ξ₂.2))
    have hf : ξ₁.1 = ξ₂.1 := by
      simpa [dprojInv_dproj haH] using congrArg (dprojInv (utPair a).1) h1
    have h2 : dproj (utPair a).1 (ξ₁.2 + h2Chris (utPair a).1 ξ₁.1 (utPair a).2) =
        dproj (utPair a).1 (ξ₂.2 + h2Chris (utPair a).1 ξ₂.1 (utPair a).2) :=
      (hypK_mfderiv_tmkE haH (utPair a).2 ξ₁.1 ξ₁.2).symm.trans
        ((congrArg (hypK (tmkE (utPair a))) h).trans
          (hypK_mfderiv_tmkE haH (utPair a).2 ξ₂.1 ξ₂.2))
    have hs := congrArg (dprojInv (utPair a).1) h2
    simp only [dprojInv_dproj haH, hf] at hs
    exact Prod.ext hf (add_right_cancel hs)
  have hcomp_inj : Function.Injective
      (mfderiv (𝓡 3) (𝓡 2).tangent (Subtype.val ∘ utmkSub) a) := by
    rw [hev.mfderiv_eq,
      mfderiv_comp a ((tmkE_contMDiffAt (a := utPair a) ha).mdifferentiableAt (by simp))
        (utPair_contDiff.contDiffAt.contMDiffAt.mdifferentiableAt (by simp))]
    have hmf : mfderiv (𝓡 3) 𝓘(ℝ, E 2 × E 2) utPair a = fderiv ℝ utPair a :=
      (utPair_contDiff.differentiable (by simp) a).hasFDerivAt.hasMFDerivAt.mfderiv
    rw [hmf]; exact htmk_inj.comp hut_d
  have hsurj : Function.Surjective (mfderiv (𝓡 3) (𝓡 3) utmkSub a) := by
    intro v
    have hmem_a : utmkSub a ∈ e.source := by rw [hax]; exact mem_chart_source (E 3) x
    have he_md := (contMDiffAt_of_mem_maximalAtlas (n := ∞)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) x) hmem_a).mdifferentiableAt (by simp)
    refine ⟨mfderiv (𝓡 3) (𝓡 3) e (utmkSub a) v, ?_⟩
    have hev_id : utmkSub ∘ e =ᶠ[𝓝 (utmkSub a)] id := by
      filter_upwards [e.open_source.mem_nhds (hax.symm ▸ mem_chart_source (E 3) x)] with y hy
      exact e.left_inv hy
    have hea' : e (utmkSub a) = a := by rw [hax, hea]
    have hut_md : MDifferentiableAt (𝓡 3) (𝓡 3) utmkSub (e (utmkSub a)) :=
      hea'.symm ▸ (utmkSub_contMDiffAt ha).mdifferentiableAt (by simp)
    have hc := DFunLike.congr_fun (mfderiv_comp (utmkSub a) hut_md he_md) v
    rw [hev_id.mfderiv_eq, mfderiv_id] at hc
    change v = mfderiv (𝓡 3) (𝓡 3) utmkSub (e (utmkSub a))
      (mfderiv (𝓡 3) (𝓡 3) e (utmkSub a) v) at hc
    rw [hea'] at hc; exact hc.symm
  have hval_md : MDifferentiableAt (𝓡 3) (𝓡 2).tangent (Subtype.val : UTB → _) (utmkSub a) :=
    (unitVal_contMDiff (utmkSub a)).mdifferentiableAt (by simp)
  rw [mfderiv_comp a hval_md ((utmkSub_contMDiffAt ha).mdifferentiableAt (by simp))] at hcomp_inj
  rw [← hax]
  intro v₁ v₂ hv
  rcases hsurj v₁ with ⟨u₁, rfl⟩; rcases hsurj v₂ with ⟨u₂, rfl⟩
  rw [hcomp_inj (show (mfderiv (𝓡 3) (𝓡 2).tangent Subtype.val (utmkSub a))
      (mfderiv (𝓡 3) (𝓡 3) utmkSub a u₁) = _ from hv)]

lemma unitAtlas_embedded : IsEmbeddedSubmanifold (𝓡 2).tangent 3 UTB :=
  ⟨Topology.IsEmbedding.subtypeVal, unitVal_contMDiff, unitVal_immersion⟩

/-- Induced Sasaki metric `unitMetric` on `UTB = T_1 HypSurf`. -/
lemma unitMetric_formula {a : E 3} (ha : 0 < a 1) (w₁ w₂ : E 3) :
    hypSasaki.inner (utmkSub a).1
      (mfderiv (𝓡 3) (𝓡 2).tangent (Subtype.val ∘ utmkSub) a w₁)
      (mfderiv (𝓡 3) (𝓡 2).tangent (Subtype.val ∘ utmkSub) a w₂) =
      (w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1) / (a 1) ^ 2 +
        (w₁ 2 - w₁ 0 / a 1) * (w₂ 2 - w₂ 0 / a 1) := by
  obtain ⟨r, hr⟩ := exists_goodUTBall ha
  have hev : (Subtype.val ∘ utmkSub) =ᶠ[𝓝 a] (tmkE ∘ utPair) := by
    filter_upwards [Metric.ball_mem_nhds a hr.1] with b hb
    simp [utmkSub, dif_pos (show 0 < b 1 from hr.2.2.2.1 (utBall_base_mem hb))]
  have hmf : ∀ w : E 3, mfderiv (𝓡 3) (𝓡 2).tangent (Subtype.val ∘ utmkSub) a w =
      mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (utPair a) (fderiv ℝ utPair a w) := fun w => by
    rw [hev.mfderiv_eq,
      mfderiv_comp a ((tmkE_contMDiffAt (a := utPair a) ha).mdifferentiableAt (by simp))
        (utPair_contDiff.contDiffAt.contMDiffAt.mdifferentiableAt (by simp))]
    change mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (utPair a)
      (mfderiv 𝓘(ℝ, E 3) 𝓘(ℝ, E 2 × E 2) utPair a w) = _
    rw [(utPair_contDiff.differentiable (by simp) a).hasFDerivAt.hasMFDerivAt.mfderiv]; rfl
  have hsub : (utmkSub a).1 = tmkE (utPair a) := by simp [utmkSub, dif_pos ha]
  rw [hmf w₁, hmf w₂, hsub, hypSasaki_tmkE (show (utPair a).1 ∈ H2Set from ha)]
  have hdut : ∀ w : E 3, fderiv ℝ utPair a w =
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![w 0, w 1],
       (WithLp.equiv 2 (Fin 2 → ℝ)).symm
         ![w 1 * Real.sin (a 2) + a 1 * Real.cos (a 2) * w 2,
           w 1 * Real.cos (a 2) - a 1 * Real.sin (a 2) * w 2]) := fun w => by
    have p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := a)
    have p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := a)
    have p2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := a)
    have h1p : HasFDerivAt (fun b : E 3 => (![b 0, b 1] : Fin 2 → ℝ))
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          Fin.cases (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
            (fun _ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) i) a :=
      hasFDerivAt_pi.mpr fun i => by fin_cases i; exact p0; exact p1
    have h1 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp a h1p
    have ps := HasDerivAt.comp_hasFDerivAt (x := a) (Real.hasDerivAt_sin (a 2)) p2
    have pc := HasDerivAt.comp_hasFDerivAt (x := a) (Real.hasDerivAt_cos (a 2)) p2
    have ds0 : HasFDerivAt (fun b : E 3 => b 1 * Real.sin (b 2))
        (a 1 • (Real.cos (a 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) +
          Real.sin (a 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) a := p1.mul ps
    have dc0 : HasFDerivAt (fun b : E 3 => b 1 * Real.cos (b 2))
        (a 1 • (-Real.sin (a 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) +
          Real.cos (a 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) a := p1.mul pc
    have h2p : HasFDerivAt
        (fun b : E 3 => (![b 1 * Real.sin (b 2), b 1 * Real.cos (b 2)] : Fin 2 → ℝ))
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          Fin.cases
            (a 1 • (Real.cos (a 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) +
              Real.sin (a 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
            (fun _ => a 1 • (-Real.sin (a 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) +
              Real.cos (a 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) i) a :=
      hasFDerivAt_pi.mpr fun i => by fin_cases i; exact ds0; exact dc0
    have h2 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp a h2p
    have h12 : HasFDerivAt utPair _ a := h1.prodMk h2
    apply Prod.ext
    · rw [h12.fderiv]; ext i; fin_cases i <;> rfl
    · ext i; fin_cases i
      · have hl : ((fderiv ℝ utPair a w).2 : E 2) 0 =
            a 1 * (Real.cos (a 2) * w 2) + Real.sin (a 2) * w 1 := by
          rw [h12.fderiv]; rfl
        have hr : ((WithLp.equiv 2 (Fin 2 → ℝ)).symm
            ![w 1 * Real.sin (a 2) + a 1 * Real.cos (a 2) * w 2,
              w 1 * Real.cos (a 2) - a 1 * Real.sin (a 2) * w 2] : E 2) 0 =
            w 1 * Real.sin (a 2) + a 1 * Real.cos (a 2) * w 2 := rfl
        exact hl.trans ((show a 1 * (Real.cos (a 2) * w 2) + Real.sin (a 2) * w 1 =
          w 1 * Real.sin (a 2) + a 1 * Real.cos (a 2) * w 2 by ring).trans hr.symm)
      · have hl : ((fderiv ℝ utPair a w).2 : E 2) 1 =
            a 1 * (-Real.sin (a 2) * w 2) + Real.cos (a 2) * w 1 := by
          rw [h12.fderiv]; rfl
        have hr : ((WithLp.equiv 2 (Fin 2 → ℝ)).symm
            ![w 1 * Real.sin (a 2) + a 1 * Real.cos (a 2) * w 2,
              w 1 * Real.cos (a 2) - a 1 * Real.sin (a 2) * w 2] : E 2) 1 =
            w 1 * Real.cos (a 2) - a 1 * Real.sin (a 2) * w 2 := rfl
        exact hl.trans ((show a 1 * (-Real.sin (a 2) * w 2) + Real.cos (a 2) * w 1 =
          w 1 * Real.cos (a 2) - a 1 * Real.sin (a 2) * w 2 by ring).trans hr.symm)
  rw [hdut w₁, hdut w₂]
  have hy : a 1 ≠ 0 := ha.ne'
  have hsc := Real.sin_sq_add_cos_sq (a 2)
  simp only [h2Inner, h2Chris, utPair, PiLp.add_apply, WithLp.equiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hy]
  linear_combination (w₁ 0 - a 1 * w₁ 2) * (w₂ 0 - a 1 * w₂ 2) * hsc

noncomputable def unitMetric : RiemannianMetric (𝓡 3) UTB where
  inner x :=
    let dι : E 3 →L[ℝ] E 2 × E 2 :=
      mfderiv (𝓡 3) (𝓡 2).tangent (Subtype.val : UTB → _) x
    let g0 : E 2 × E 2 →L[ℝ] E 2 × E 2 →L[ℝ] ℝ := hypSasaki.inner x.1
    show TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ from
      ((ContinuousLinearMap.compL ℝ (E 3) (E 2 × E 2) ℝ).flip dι).comp (g0.comp dι)
  symm x u v := hypSasaki.symm x.1 _ _
  pos x u hu :=
    hypSasaki.pos x.1 (mfderiv (𝓡 3) (𝓡 2).tangent (Subtype.val : UTB → _) x u)
      fun h0 => hu (unitVal_immersion x (by rw [h0, map_zero]))
  smooth V W hV hW := by
    intro x₀
    let e := chartAt (E 3) x₀
    have hxs : x₀ ∈ e.source := mem_chart_source _ x₀
    have hxt : e x₀ ∈ e.target := e.map_source hxs
    have hy₀ : 0 < (e x₀) 1 := (utRad_spec x₀).2.2.2.1 (utBall_base_mem hxt)
    have hsec : ∀ (U : (x : UTB) → TangentSpace (𝓡 3) x), IsSmoothVectorField (𝓡 3) U →
        ∃ uL : E 3 → E 3, ContDiffAt ℝ ∞ uL (e x₀) ∧
          ∀ᶠ a in 𝓝 (e x₀), U (utmkSub a) = mfderiv (𝓡 3) (𝓡 3) utmkSub a (uL a) := by
      intro U hU
      have h1 := (contMDiffAt_totalSpace.mp (hU x₀)).2
      have he_symm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e.symm (e x₀) :=
        contMDiffAt_symm_of_mem_maximalAtlas (n := ∞)
          (IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) x₀) hxt
      let uL : E 3 → E 3 := fun a =>
        (trivializationAt (E 3) (TangentSpace (𝓡 3)) x₀
          (TotalSpace.mk' (E 3) (e.symm a) (U (e.symm a)))).2
      have h1' : ContMDiffAt (𝓡 3) (𝓡 3) ∞
          (fun y => (trivializationAt (E 3) (TangentSpace (𝓡 3)) x₀
            (TotalSpace.mk' (E 3) y (U y))).2) (e.symm (e x₀)) := by
        rw [e.left_inv hxs]; exact h1
      have huL : ContDiffAt ℝ ∞ uL (e x₀) := (h1'.comp (e x₀) he_symm).contDiffAt
      refine ⟨uL, huL, ?_⟩
      filter_upwards [e.open_target.mem_nhds hxt] with a ha
      have hya : 0 < a 1 := (utRad_spec x₀).2.2.2.1 (utBall_base_mem ha)
      have hus : utmkSub a ∈ e.source := e.map_target ha
      have heu : e (utmkSub a) = a := e.right_inv ha
      have hev_id : utmkSub ∘ e =ᶠ[𝓝 (utmkSub a)] id := by
        filter_upwards [e.open_source.mem_nhds hus] with y hy; exact e.left_inv hy
      have he_md := (contMDiffAt_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) _)
        hus).mdifferentiableAt (by simp)
      have hut_md : MDifferentiableAt (𝓡 3) (𝓡 3) utmkSub (e (utmkSub a)) :=
        heu.symm ▸ (utmkSub_contMDiffAt hya).mdifferentiableAt (by simp)
      have hc := DFunLike.congr_fun (mfderiv_comp (utmkSub a) hut_md he_md) (U (utmkSub a))
      rw [hev_id.mfderiv_eq, mfderiv_id] at hc
      have hc' : U (utmkSub a) = mfderiv (𝓡 3) (𝓡 3) utmkSub a
          (mfderiv (𝓡 3) (𝓡 3) e (utmkSub a) (U (utmkSub a))) := by
        have h0 : U (utmkSub a) = mfderiv (𝓡 3) (𝓡 3) utmkSub (e (utmkSub a))
            (mfderiv (𝓡 3) (𝓡 3) e (utmkSub a) (U (utmkSub a))) := hc
        rwa [heu] at h0
      refine hc'.trans ?_
      have harg : (mfderiv (𝓡 3) (𝓡 3) e (utmkSub a) (U (utmkSub a)) : E 3) = uL a := by
        have hes : e.symm a = utmkSub a := rfl
        dsimp only [uL]; rw [hes]
        show _ = tangentCoordChange (𝓡 3) (utmkSub a) x₀ (utmkSub a) (U (utmkSub a))
        simp only [tangentCoordChange_def, mfderiv, he_md, ↓reduceIte, writtenInExtChartAt,
          extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
          modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, e]
        rfl
      congr 1
    obtain ⟨vL, hvL, hv_eq⟩ := hsec V hV
    obtain ⟨wL, hwL, hw_eq⟩ := hsec W hW
    let valFn : E 3 → ℝ := fun a =>
      (vL a 0 * wL a 0 + vL a 1 * wL a 1) / (a 1) ^ 2 +
        (vL a 2 - vL a 0 / a 1) * (wL a 2 - wL a 0 / a 1)
    have hval_cd : ContDiffAt ℝ ∞ valFn (e x₀) := by
      have q0c : ContDiff ℝ ∞ (fun b : E 3 => b 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
      have q1c : ContDiff ℝ ∞ (fun b : E 3 => b 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
      have q2c : ContDiff ℝ ∞ (fun b : E 3 => b 2) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
      have v0 := q0c.contDiffAt.comp (e x₀) hvL
      have v1 := q1c.contDiffAt.comp (e x₀) hvL
      have v2 := q2c.contDiffAt.comp (e x₀) hvL
      have w0 := q0c.contDiffAt.comp (e x₀) hwL
      have w1 := q1c.contDiffAt.comp (e x₀) hwL
      have w2 := q2c.contDiffAt.comp (e x₀) hwL
      have a1 : ContDiffAt ℝ ∞ (fun b : E 3 => b 1) (e x₀) := q1c.contDiffAt
      exact (((v0.mul w0).add (v1.mul w1)).div (a1.pow 2) (pow_ne_zero 2 hy₀.ne')).add
        ((v2.sub (v0.div a1 hy₀.ne')).mul (w2.sub (w0.div a1 hy₀.ne')))
    have he_sm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e x₀ :=
      contMDiffAt_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) _) hxs
    refine (hval_cd.contMDiffAt.comp x₀ he_sm).congr_of_eventuallyEq ?_
    have hev_a : ∀ᶠ a in 𝓝 (e x₀),
        hypSasaki.inner (utmkSub a).1
          (mfderiv (𝓡 3) (𝓡 2).tangent Subtype.val (utmkSub a) (V (utmkSub a)))
          (mfderiv (𝓡 3) (𝓡 2).tangent Subtype.val (utmkSub a) (W (utmkSub a))) = valFn a := by
      filter_upwards [e.open_target.mem_nhds hxt, hv_eq, hw_eq] with a ha hv hw
      have hya : 0 < a 1 := (utRad_spec x₀).2.2.2.1 (utBall_base_mem ha)
      have hcomp := mfderiv_comp a
        ((unitVal_contMDiff (utmkSub a)).mdifferentiableAt (by simp))
        ((utmkSub_contMDiffAt hya).mdifferentiableAt (by simp))
      change hypSasaki.inner (utmkSub a).1
        (mfderiv (𝓡 3) (𝓡 2).tangent Subtype.val (utmkSub a) (V (utmkSub a)))
        (mfderiv (𝓡 3) (𝓡 2).tangent Subtype.val (utmkSub a) (W (utmkSub a))) = valFn a
      have hc1 : ∀ w, mfderiv (𝓡 3) (𝓡 2).tangent Subtype.val (utmkSub a)
          (mfderiv (𝓡 3) (𝓡 3) utmkSub a w) =
          mfderiv (𝓡 3) (𝓡 2).tangent (Subtype.val ∘ utmkSub) a w := fun w =>
        (DFunLike.congr_fun hcomp w).symm
      rw [hv, hw, hc1 (vL a), hc1 (wL a)]; exact unitMetric_formula hya (vL a) (wL a)
    filter_upwards [e.open_source.mem_nhds hxs,
      he_sm.continuousAt.preimage_mem_nhds hev_a] with x hx heq
    have hux : utmkSub (e x) = x := e.left_inv hx
    dsimp only [Function.comp_def]; rw [← heq, hux]; rfl

lemma unitMetric_isInduced :
    IsInducedSubmanifoldMetric (𝓡 2).tangent hypSasaki 3 UTB unitMetric :=
  fun _ _ _ => rfl

/-! ### Explicit non-bumpy family of parallel-lift closed geodesics along `q0 = (577, 408, 0, 0)` -/

noncomputable def lam0 : ℝ := 577 + 408 * Real.sqrt 2

lemma lam0_gt_one : 1 < lam0 := by
  dsimp [lam0]; have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith

noncomputable def omega0 : ℝ := Real.log (lam0 ^ 2) / (2 * Real.pi)

lemma omega0_pos : 0 < omega0 :=
  div_pos (Real.log_pos (by nlinarith [lam0_gt_one])) two_pi_pos

lemma exp_omega0_two_pi : Real.exp (omega0 * (2 * Real.pi)) = lam0 ^ 2 := by
  dsimp [omega0]; rw [div_mul_cancel₀ _ two_pi_pos.ne', Real.exp_log (by nlinarith [lam0_gt_one])]

lemma q0_act (z : E 2) : (qToSL2 q0 inGamma_q0.1).act z = (lam0 ^ 2) • z := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let g := qToSL2 q0 inGamma_q0.1
  have hga : g.a = lam0 := by simp [g, qToSL2, q0, lam0]
  have hgb : g.b = 0 := by simp [g, qToSL2, q0]
  have hgc : g.c = 0 := by simp [g, qToSL2, q0]
  have hgd : g.d = 577 - 408 * Real.sqrt 2 := by simp [g, qToSL2, q0]
  have hprod : lam0 * g.d = 1 := by
    rw [hgd]; dsimp [lam0]
    calc (577 + 408 * Real.sqrt 2) * (577 - 408 * Real.sqrt 2)
        = 577 ^ 2 - 408 ^ 2 * Real.sqrt 2 ^ 2 := by ring
      _ = 1 := by rw [h2]; norm_num
  have hgd_pos : 0 < g.d := by nlinarith [lam0_gt_one]
  have hden : g.denSq z = g.d ^ 2 := by simp [SL2.denSq, hgc]
  have hlam_ne : lam0 ≠ 0 := by linarith [lam0_gt_one]
  have hgd_eq : g.d = lam0⁻¹ := eq_inv_of_mul_eq_one_right hprod
  have h0 : g.act z 0 = lam0 ^ 2 * z 0 := by
    rw [SL2.act_re, hden, hga, hgb, hgc, hgd_eq]; field_simp [hlam_ne]; ring
  have h1 : g.act z 1 = lam0 ^ 2 * z 1 := by
    rw [SL2.act_im, hden, hgd_eq]; field_simp [hlam_ne]
  ext i; fin_cases i
  · exact h0
  · exact h1

lemma q0_dact {z : E 2} (hz : z ∈ H2Set) (v : E 2) :
    (qToSL2 q0 inGamma_q0.1).dact z v = (lam0 ^ 2) • v := by
  have h1 := (qToSL2 q0 inGamma_q0.1).hasFDerivAt_act hz
  rw [funext q0_act] at h1
  have h2 : HasFDerivAt (fun w : E 2 => (lam0 ^ 2) • w)
      ((lam0 ^ 2) • ContinuousLinearMap.id ℝ (E 2)) z :=
    (hasFDerivAt_id z).const_smul (lam0 ^ 2)
  exact DFunLike.congr_fun (h1.unique h2) v

/-- Explicit parallel-lift family `ΣU s θ ∈ T_1 HypSurf` and `Σ s θ ∈ T HypSurf`. -/
noncomputable def sigmaCoord (s θ : ℝ) : E 3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, Real.exp (omega0 * θ), s]

noncomputable def sigmaU (s θ : ℝ) : UTB := utmkSub (sigmaCoord s θ)

noncomputable def sigmaT (s θ : ℝ) : TangentBundle (𝓡 2) HypSurf := (sigmaU s θ).1

lemma sigmaT_eq (s θ : ℝ) :
    sigmaT s θ = tmkE (utPair (sigmaCoord s θ)) := by
  have hy : 0 < (sigmaCoord s θ) 1 := Real.exp_pos _
  simp [sigmaT, sigmaU, utmkSub, dif_pos hy]

lemma sigmaU_periodic (s : ℝ) : Function.Periodic (sigmaU s) (2 * Real.pi) := fun θ => by
  have hy1 : 0 < (sigmaCoord s (θ + 2 * Real.pi)) 1 := Real.exp_pos _
  have hy0 : 0 < (sigmaCoord s θ) 1 := Real.exp_pos _
  apply Subtype.ext
  simp only [sigmaU, utmkSub, dif_pos hy1, dif_pos hy0]
  have hexp : Real.exp (omega0 * (θ + 2 * Real.pi)) = lam0 ^ 2 * Real.exp (omega0 * θ) := by
    rw [mul_add, Real.exp_add, exp_omega0_two_pi, mul_comm]
  have h1 : (utPair (sigmaCoord s (θ + 2 * Real.pi))).1 =
      (qToSL2 q0 inGamma_q0.1).act (utPair (sigmaCoord s θ)).1 := by
    rw [q0_act]; ext i; fin_cases i
    · change (0 : ℝ) = lam0 ^ 2 * 0; ring
    · change Real.exp (omega0 * (θ + 2 * Real.pi)) = lam0 ^ 2 * Real.exp (omega0 * θ); exact hexp
  have h2 : (utPair (sigmaCoord s (θ + 2 * Real.pi))).2 =
      (qToSL2 q0 inGamma_q0.1).dact (utPair (sigmaCoord s θ)).1 (utPair (sigmaCoord s θ)).2 := by
    rw [q0_dact (show (utPair (sigmaCoord s θ)).1 ∈ H2Set from Real.exp_pos _)]
    ext i; fin_cases i
    · show Real.exp (omega0 * (θ + 2 * Real.pi)) * Real.sin s =
        lam0 ^ 2 * (Real.exp (omega0 * θ) * Real.sin s); rw [hexp]; ring
    · show Real.exp (omega0 * (θ + 2 * Real.pi)) * Real.cos s =
        lam0 ^ 2 * (Real.exp (omega0 * θ) * Real.cos s); rw [hexp]; ring
  conv_lhs => rw [show utPair (sigmaCoord s (θ + 2 * Real.pi)) =
    ((utPair (sigmaCoord s (θ + 2 * Real.pi))).1, (utPair (sigmaCoord s (θ + 2 * Real.pi))).2) from rfl,
    h1, h2]
  exact tmkE_act q0 inGamma_q0 (show (utPair (sigmaCoord s θ)).1 ∈ H2Set from Real.exp_pos _) _

lemma sigmaCoord_contDiff : ContDiff ℝ ∞ (fun p : ℝ × ℝ => sigmaCoord p.1 p.2) := by
  rw [contDiff_piLp]; intro i; fin_cases i
  · exact contDiff_const
  · exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
  · exact contDiff_fst

lemma sigmaU_contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun p : ℝ × ℝ => sigmaU p.1 p.2) :=
  fun p => (utmkSub_contMDiffAt (show 0 < (sigmaCoord p.1 p.2) 1 from Real.exp_pos _)).comp p
    sigmaCoord_contDiff.contDiffAt.contMDiffAt

lemma sigmaT_contMDiff :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2).tangent ∞ (fun p : ℝ × ℝ => sigmaT p.1 p.2) :=
  unitVal_contMDiff.comp sigmaU_contMDiff

/-- Local `2`-parameter lift of any smooth variation of `sigmaT 0` into `H2Set × E 2` on
`(-ε, ε)² × [0, 2π]` matching `utPair (sigmaCoord 0 θ)` at `(0, 0, θ)`! -/
lemma lift_twoParam_per {Γ : ℝ → ℝ → ℝ → TangentBundle (𝓡 2) HypSurf}
    (hper : ∀ s t θ, Γ s t (θ + 2 * Real.pi) = Γ s t θ)
    {ε : ℝ} (_hε0 : 0 < ε) (C V : ℝ → ℝ → ℝ → E 2)
    (hreg : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => C p.1.1 p.1.2 p.2) ((s, t), θ) ∧
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => V p.1.1 p.1.2 p.2) ((s, t), θ) ∧
      C s t θ ∈ H2Set ∧ Γ s t θ = tmkE (C s t θ, V s t θ))
    (h00 : ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      C 0 0 θ = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, Real.exp (omega0 * θ)] ∧
      V 0 0 θ = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, Real.exp (omega0 * θ)]) :
    ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε,
      C s t (2 * Real.pi) = (lam0 ^ 2) • C s t 0 ∧
      V s t (2 * Real.pi) = (lam0 ^ 2) • V s t 0 := by
  intro s hs t ht
  have h0m : (0 : ℝ) ∈ Icc (-1 : ℝ) (2 * Real.pi + 1) := ⟨by norm_num, by positivity⟩
  have h2m : 2 * Real.pi ∈ Icc (-1 : ℝ) (2 * Real.pi + 1) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have huI : ∀ u ∈ Icc (0 : ℝ) 1, u * s ∈ Ioo (-ε) ε ∧ u * t ∈ Ioo (-ε) ε := fun u hu =>
    ⟨abs_lt.mp (by rw [abs_mul, abs_of_nonneg hu.1]; exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg s) hu.2) (abs_lt.mpr hs)),
     abs_lt.mp (by rw [abs_mul, abs_of_nonneg hu.1]; exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg t) hu.2) (abs_lt.mpr ht))⟩
  have hcont_C : ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      ContinuousOn (fun u : ℝ => C (u * s) (u * t) θ) (Icc 0 1) := fun θ hθ u hu => by
    have emb : ContDiff ℝ ∞ (fun r : ℝ => ((r * s, r * t), θ)) :=
      ((contDiff_id.mul contDiff_const).prodMk (contDiff_id.mul contDiff_const)).prodMk contDiff_const
    exact ((hreg _ (huI u hu).1 _ (huI u hu).2 θ hθ).1.comp u
      emb.contDiffAt).continuousAt.continuousWithinAt
  have hlam2_pos : (0 : ℝ) < lam0 ^ 2 := sq_pos_of_pos (by linarith [lam0_gt_one])
  have hC_per : C s t (2 * Real.pi) = (lam0 ^ 2) • C s t 0 := by
    have h1 := lift_unique_on_preconnected isPreconnected_Icc
      (hcont_C (2 * Real.pi) h2m)
      ((continuousOn_const (c := lam0 ^ 2)).smul (hcont_C 0 h0m))
      (fun u hu => (hreg _ (huI u hu).1 _ (huI u hu).2 _ h2m).2.2.1)
      (fun u hu => mul_pos hlam2_pos
        (show (0 : ℝ) < (C (u * s) (u * t) 0) 1 from (hreg _ (huI u hu).1 _ (huI u hu).2 0 h0m).2.2.1))
      (fun u hu => by
        have r0 := (hreg _ (huI u hu).1 _ (huI u hu).2 0 h0m).2.2
        have r2 := (hreg _ (huI u hu).1 _ (huI u hu).2 _ h2m).2.2
        have hp : (Γ (u * s) (u * t) (2 * Real.pi)).proj = (Γ (u * s) (u * t) 0).proj := by
          simpa using congrArg Bundle.TotalSpace.proj (hper (u * s) (u * t) 0)
        rw [r2.2, r0.2] at hp
        have hact := qmkE_act q0 inGamma_q0 r0.1
        rw [q0_act] at hact
        exact hp.trans hact.symm)
      (left_mem_Icc.mpr zero_le_one)
      (by change C (0 * s) (0 * t) (2 * Real.pi) = lam0 ^ 2 • C (0 * s) (0 * t) 0
          rw [zero_mul, zero_mul, (h00 (2 * Real.pi) h2m).1, (h00 0 h0m).1]
          ext i; fin_cases i
          · simp
          · change Real.exp (omega0 * (2 * Real.pi)) = lam0 ^ 2 * Real.exp (omega0 * 0)
            rw [exp_omega0_two_pi, mul_zero, Real.exp_zero, mul_one])
      1 (right_mem_Icc.mpr zero_le_one)
    have h1' : C (1 * s) (1 * t) (2 * Real.pi) = lam0 ^ 2 • C (1 * s) (1 * t) 0 := h1
    rwa [one_mul, one_mul] at h1'
  refine ⟨hC_per, ?_⟩
  have r0 := (hreg s hs t ht 0 h0m).2.2
  have r2 := (hreg s hs t ht _ h2m).2.2
  have hgt : tmkE (C s t (2 * Real.pi), V s t (2 * Real.pi)) =
      tmkE ((lam0 ^ 2) • C s t 0, (lam0 ^ 2) • V s t 0) := by
    have hact := tmkE_act q0 inGamma_q0 r0.1 (V s t 0)
    rw [q0_act, q0_dact r0.1] at hact
    have hp : Γ s t (2 * Real.pi) = Γ s t 0 := by simpa using hper s t 0
    rw [r2.2, r0.2] at hp
    exact hp.trans hact.symm
  rw [hC_per] at hgt
  have h2H : (lam0 ^ 2) • C s t 0 ∈ H2Set := hC_per ▸ r2.1
  have hfib : dproj ((lam0 ^ 2) • C s t 0) (V s t (2 * Real.pi)) =
      dproj ((lam0 ^ 2) • C s t 0) ((lam0 ^ 2) • V s t 0) := by
    have := congrArg (fun q : TangentBundle (𝓡 2) HypSurf => (q.snd : E 2)) hgt
    exact cast_tangent_E2 rfl _ _ this
  have hinv := congrArg (dprojInv ((lam0 ^ 2) • C s t 0)) hfib
  rwa [dprojInv_dproj h2H, dprojInv_dproj h2H] at hinv

lemma surfChart_fib_cd {Γ : ℝ → ℝ → ℝ → TangentBundle (𝓡 2) HypSurf}
    (hΓ : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 2).tangent ∞
      (fun p : (ℝ × ℝ) × ℝ => Γ p.1.1 p.1.2 p.2))
    (z₀ : E 2) (r : ℝ) (hr : IsGoodBall z₀ r) (s t θ : ℝ)
    (hpm : (Γ s t θ).proj ∈ (surfChart z₀ r hr).source) :
    ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ =>
      (mfderiv (𝓡 2) (𝓡 2) (surfChart z₀ r hr) (Γ p.1.1 p.1.2 p.2).proj
        (Γ p.1.1 p.1.2 p.2).snd : E 2)) ((s, t), θ) := by
  let e := surfChart z₀ r hr
  let q₀ := Γ s t θ
  let ch₀ := chartAt (E 2) q₀.proj
  have htr := surfChart_transition_contDiffOn _ _ (defaultRad_spec q₀.proj) z₀ r hr
  have hdom_o : IsOpen (ch₀.target ∩ ch₀.symm ⁻¹' e.source) :=
    ch₀.continuousOn_invFun.isOpen_inter_preimage ch₀.open_target e.open_source
  have hdom_0 : ch₀ q₀.proj ∈ ch₀.target ∩ ch₀.symm ⁻¹' e.source :=
    ⟨ch₀.map_source (mem_chart_source _ _), by
      show ch₀.symm (ch₀ q₀.proj) ∈ e.source
      rw [ch₀.left_inv (mem_chart_source _ _)]; exact hpm⟩
  have htr' : ContDiffAt ℝ ∞ (fderiv ℝ (e ∘ ch₀.symm)) (ch₀ q₀.proj) :=
    ((htr _ hdom_0).contDiffAt (hdom_o.mem_nhds hdom_0)).fderiv_right (m := ∞) (by simp)
  have hΓ_ch : ContDiffAt ℝ ∞
      (fun p : (ℝ × ℝ) × ℝ => extChartAt (𝓡 2).tangent q₀ (Γ p.1.1 p.1.2 p.2)) ((s, t), θ) :=
    ((contMDiffAt_extChartAt' (I := (𝓡 2).tangent) (x := q₀)
      (show Γ s t θ ∈ (chartAt _ q₀).source from mem_chart_source _ q₀)).comp ((s, t), θ)
      (hΓ ((s, t), θ))).contDiffAt
  have hfst : ContDiffAt ℝ ∞
      (fun p : (ℝ × ℝ) × ℝ => (extChartAt (𝓡 2).tangent q₀ (Γ p.1.1 p.1.2 p.2)).1) ((s, t), θ) :=
    contDiff_fst.contDiffAt.comp ((s, t), θ) hΓ_ch
  have hsnd : ContDiffAt ℝ ∞
      (fun p : (ℝ × ℝ) × ℝ => (extChartAt (𝓡 2).tangent q₀ (Γ p.1.1 p.1.2 p.2)).2) ((s, t), θ) :=
    contDiff_snd.contDiffAt.comp ((s, t), θ) hΓ_ch
  have hbase : ContDiffAt ℝ ∞
      (fun p : (ℝ × ℝ) × ℝ => fderiv ℝ (e ∘ ch₀.symm)
        ((extChartAt (𝓡 2).tangent q₀ (Γ p.1.1 p.1.2 p.2)).1)
        ((extChartAt (𝓡 2).tangent q₀ (Γ p.1.1 p.1.2 p.2)).2)) ((s, t), θ) :=
    (ContDiffAt.comp (g := fderiv ℝ (e ∘ ch₀.symm)) ((s, t), θ) htr' hfst).clm_apply hsnd
  have hp_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => (Γ p.1.1 p.1.2 p.2).proj) :=
    ((contMDiff_proj (TangentSpace (𝓡 2)) : ContMDiff (𝓡 2).tangent (𝓡 2) ∞
      (Bundle.TotalSpace.proj : TangentBundle (𝓡 2) HypSurf → HypSurf))).continuous.comp
      hΓ.continuous
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [hp_cont.continuousAt.preimage_mem_nhds
    ((ch₀.open_source.inter e.open_source).mem_nhds ⟨mem_chart_source _ _, hpm⟩)]
    with p ⟨hpc, hpe⟩
  set x := (Γ p.1.1 p.1.2 p.2).proj
  have hc_md : MDifferentiableAt (𝓡 2) (𝓡 2) ch₀ x :=
    (contMDiffAt_of_mem_maximalAtlas (n := ∞)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) q₀.proj) hpc).mdifferentiableAt (by simp)
  have hdom_x : ch₀ x ∈ ch₀.target ∩ ch₀.symm ⁻¹' e.source :=
    ⟨ch₀.map_source hpc, by show ch₀.symm (ch₀ x) ∈ e.source; rw [ch₀.left_inv hpc]; exact hpe⟩
  have htr_md := (((htr _ hdom_x).contDiffAt (hdom_o.mem_nhds hdom_x)).differentiableAt
    (by simp)).hasFDerivAt.hasMFDerivAt
  have hev : (e ∘ ch₀.symm) ∘ ch₀ =ᶠ[𝓝 x] e := by
    filter_upwards [ch₀.open_source.mem_nhds hpc] with y hy; simp [ch₀.left_inv hy]
  have h1 := DFunLike.congr_fun
    (hev.mfderiv_eq.symm.trans (mfderiv_comp x htr_md.mdifferentiableAt hc_md))
    (Γ p.1.1 p.1.2 p.2).snd
  have h1' : (mfderiv (𝓡 2) (𝓡 2) e x (Γ p.1.1 p.1.2 p.2).snd : E 2) =
      fderiv ℝ (e ∘ ch₀.symm) (ch₀ x) (mfderiv (𝓡 2) (𝓡 2) ch₀ x (Γ p.1.1 p.1.2 p.2).snd : E 2) := by
    refine h1.trans ?_
    exact DFunLike.congr_fun htr_md.mfderiv
      (mfderiv (𝓡 2) (𝓡 2) ch₀ x (Γ p.1.1 p.1.2 p.2).snd : E 2)
  have h2 : (extChartAt (𝓡 2).tangent q₀ (Γ p.1.1 p.1.2 p.2)).2 =
      (mfderiv (𝓡 2) (𝓡 2) ch₀ x (Γ p.1.1 p.1.2 p.2).snd : E 2) := by
    show tangentCoordChange (𝓡 2) x q₀.proj x (Γ p.1.1 p.1.2 p.2).snd = _
    simp only [tangentCoordChange_def, mfderiv, hc_md, ↓reduceIte, writtenInExtChartAt,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
      modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, ch₀]
    rfl
  change (mfderiv (𝓡 2) (𝓡 2) e x (Γ p.1.1 p.1.2 p.2).snd : E 2) =
    fderiv ℝ (e ∘ ch₀.symm) (ch₀ x) (extChartAt (𝓡 2).tangent q₀ (Γ p.1.1 p.1.2 p.2)).2
  rw [h2, h1']

lemma tmkE_eq_of_surfChart {z₀ : E 2} {r₀ : ℝ} (hr₀ : IsGoodBall z₀ r₀)
    {q₀ : TangentBundle (𝓡 2) HypSurf} (hpm : q₀.proj ∈ (surfChart z₀ r₀ hr₀).source)
    {c v : E 2} (hc : c = surfChart z₀ r₀ hr₀ q₀.proj)
    (hv : v = mfderiv (𝓡 2) (𝓡 2) (surfChart z₀ r₀ hr₀) q₀.proj q₀.snd) :
    q₀ = tmkE (c, v) := by
  set e := surfChart z₀ r₀ hr₀
  have hbt : e q₀.proj ∈ Metric.ball z₀ r₀ := e.map_source hpm
  have hwH : c ∈ H2Set := by rw [hc]; exact hr₀.2.1 hbt
  have hp_eq : qmkE c = q₀.proj := by
    rw [hc, qmkE_of_mem (hr₀.2.1 hbt), ← surfChart_inv z₀ r₀ hr₀ hbt, e.left_inv hpm]
  have hev_id : e ∘ qmkE =ᶠ[𝓝 c] id := by
    rw [hc]; filter_upwards [Metric.isOpen_ball.mem_nhds hbt] with w hw
    show e (qmkE w) = w; rw [qmkE_of_mem (hr₀.2.1 hw), surfChart_apply z₀ r₀ hr₀ hw]
  have he_md : MDifferentiableAt (𝓡 2) (𝓡 2) e (qmkE c) :=
    hp_eq.symm ▸ (contMDiffAt_of_mem_maximalAtlas (n := ∞)
      (surfChart_mem_maximalAtlas z₀ r₀ hr₀) hpm).mdifferentiableAt (by simp)
  have hv_eq : dprojInv c (hp_eq.symm ▸ q₀.snd) = v := by
    have hc2 := DFunLike.congr_fun
      (mfderiv_comp c he_md ((qmkE_contMDiffAt hwH).mdifferentiableAt (by simp)))
      (dprojInv c (hp_eq.symm ▸ q₀.snd))
    rw [hev_id.mfderiv_eq, mfderiv_id] at hc2
    refine (show dprojInv c (hp_eq.symm ▸ q₀.snd) = _ from hc2).trans ?_
    change mfderiv (𝓡 2) (𝓡 2) e (qmkE c) (dproj c (dprojInv c (hp_eq.symm ▸ q₀.snd))) = v
    rw [dproj_dprojInv hwH, hv]
    have hgen : ∀ (p₁ p₂ : HypSurf) (h : p₁ = p₂) (u : TangentSpace (𝓡 2) p₂),
        mfderiv (𝓡 2) (𝓡 2) e p₁ (h.symm ▸ u) = mfderiv (𝓡 2) (𝓡 2) e p₂ u := by
      rintro _ _ rfl _; rfl
    exact hgen _ _ hp_eq q₀.snd
  have hd_eq : (dproj c v : E 2) = (q₀.snd : E 2) := by
    have h1 : dproj c v = hp_eq.symm ▸ q₀.snd := by rw [← hv_eq, dproj_dprojInv hwH]
    rw [h1]; exact cast_tangent_E2_val hp_eq.symm q₀.snd
  have hgen : ∀ (p₁ p₂ : HypSurf) (h : p₁ = p₂) (u : TangentSpace (𝓡 2) p₁)
      (w : TangentSpace (𝓡 2) p₂), (u : E 2) = (w : E 2) →
      TotalSpace.mk' (E 2) p₂ w = TotalSpace.mk' (E 2) p₁ u := by
    rintro _ _ rfl u w hu
    have huw : w = u := hu.symm
    rw [huw]
  exact hgen _ _ hp_eq (dproj c v) q₀.snd hd_eq

lemma qmkE_surfChart {z₀ : E 2} {r₀ : ℝ} (hr₀ : IsGoodBall z₀ r₀) {p : HypSurf}
    (hp : p ∈ (surfChart z₀ r₀ hr₀).source) :
    qmkE (surfChart z₀ r₀ hr₀ p) = p := by
  have b := (surfChart z₀ r₀ hr₀).map_source hp
  rw [qmkE_of_mem (hr₀.2.1 b), ← surfChart_inv z₀ r₀ hr₀ b, (surfChart z₀ r₀ hr₀).left_inv hp]

lemma surfChart_qmkE_self {z₀ : E 2} {r₀ : ℝ} (hr₀ : IsGoodBall z₀ r₀) (hz : z₀ ∈ H2Set) :
    surfChart z₀ r₀ hr₀ (qmkE z₀) = z₀ := by
  rw [qmkE_of_mem hz]; exact surfChart_apply z₀ r₀ hr₀ (Metric.mem_ball_self hr₀.1)

lemma dprojInv_cast_eq {a₁ a₂ : E 2} {q : HypSurf} (ea : a₁ = a₂)
    (e₁ : qmkE a₁ = q) (e₂ : qmkE a₂ = q) (w : TangentSpace (𝓡 2) q) :
    dprojInv a₁ (e₁.symm ▸ w) = dprojInv a₂ (e₂.symm ▸ w) := by
  subst ea; subst e₁; cases Subsingleton.elim e₂ rfl; rfl

lemma mfderiv_of_eq_tmkE (e : OpenPartialHomeomorph HypSurf (E 2))
    {q : TangentBundle (𝓡 2) HypSurf} {z : E 2} (hq : q = tmkE (z, z)) :
    mfderiv (𝓡 2) (𝓡 2) e q.proj q.snd = mfderiv (𝓡 2) (𝓡 2) e (qmkE z) (dproj z z) := by
  subst hq; rfl

lemma surfChart_mfderiv_dproj {z₀ z : E 2} {r₀ : ℝ} (hr₀ : IsGoodBall z₀ r₀)
    (hbt : z ∈ Metric.ball z₀ r₀) (u : E 2) :
    mfderiv (𝓡 2) (𝓡 2) (surfChart z₀ r₀ hr₀) (qmkE z) (dproj z u) = u := by
  have hz : z ∈ H2Set := hr₀.2.1 hbt
  have hmem : qmkE z ∈ (surfChart z₀ r₀ hr₀).source := by
    rw [qmkE_of_mem hz]; exact surfChart_mem z₀ r₀ hr₀ hbt
  have hev : surfChart z₀ r₀ hr₀ ∘ qmkE =ᶠ[𝓝 z] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hbt] with w hw
    show surfChart z₀ r₀ hr₀ (qmkE w) = w
    rw [qmkE_of_mem (hr₀.2.1 hw), surfChart_apply z₀ r₀ hr₀ hw]
  have he_md : MDifferentiableAt (𝓡 2) (𝓡 2) (surfChart z₀ r₀ hr₀) (qmkE z) :=
    (contMDiffAt_of_mem_maximalAtlas (n := ∞)
      (surfChart_mem_maximalAtlas z₀ r₀ hr₀) hmem).mdifferentiableAt (by simp)
  have hc1 := DFunLike.congr_fun
    (mfderiv_comp z he_md ((qmkE_contMDiffAt hz).mdifferentiableAt (by simp))) u
  rw [hev.mfderiv_eq, mfderiv_id] at hc1
  exact hc1.symm

lemma surfChart_mfderiv_eq_dprojInv {z₀ : E 2} {r₀ : ℝ} (hr₀ : IsGoodBall z₀ r₀)
    {p : HypSurf} (hp : p ∈ (surfChart z₀ r₀ hr₀).source) (v : TangentSpace (𝓡 2) p) :
    @Eq (E 2) (mfderiv (𝓡 2) (𝓡 2) (surfChart z₀ r₀ hr₀) p v)
      (dprojInv (surfChart z₀ r₀ hr₀ p) ((qmkE_surfChart hr₀ hp).symm ▸ v)) := by
  have hbt : surfChart z₀ r₀ hr₀ p ∈ Metric.ball z₀ r₀ := (surfChart z₀ r₀ hr₀).map_source hp
  have hz : surfChart z₀ r₀ hr₀ p ∈ H2Set := hr₀.2.1 hbt
  let u : E 2 := dprojInv (surfChart z₀ r₀ hr₀ p) ((qmkE_surfChart hr₀ hp).symm ▸ v)
  have hu : @Eq (E 2) (mfderiv (𝓡 2) (𝓡 2) (surfChart z₀ r₀ hr₀) (qmkE (surfChart z₀ r₀ hr₀ p))
      (dproj (surfChart z₀ r₀ hr₀ p) u)) u := surfChart_mfderiv_dproj hr₀ hbt u
  rw [dproj_dprojInv hz] at hu
  have hgen : ∀ {q₁ q₂ : HypSurf} (e : q₁ = q₂) (f : HypSurf → E 2) (w : TangentSpace (𝓡 2) q₂),
      @Eq (E 2) (mfderiv (𝓡 2) (𝓡 2) f q₁ (e.symm ▸ w)) (mfderiv (𝓡 2) (𝓡 2) f q₂ w) := by
    rintro _ _ rfl _ _; rfl
  exact (hgen (qmkE_surfChart hr₀ hp) (surfChart z₀ r₀ hr₀) v).symm.trans hu

lemma openPartial_mfderiv_eq_of_eq {f₁ f₂ : HypSurf → E 2} {p : HypSurf} {a₁ a₂ : E 2}
    (hq₁ : qmkE a₁ = p) (hq₂ : qmkE a₂ = p) (ha : a₁ = a₂) (v : TangentSpace (𝓡 2) p)
    (hd₁ : @Eq (E 2) (mfderiv (𝓡 2) (𝓡 2) f₁ p v) (dprojInv a₁ (hq₁.symm ▸ v)))
    (hd₂ : @Eq (E 2) (mfderiv (𝓡 2) (𝓡 2) f₂ p v) (dprojInv a₂ (hq₂.symm ▸ v))) :
    @Eq (E 2) (mfderiv (𝓡 2) (𝓡 2) f₁ p v) (mfderiv (𝓡 2) (𝓡 2) f₂ p v) :=
  hd₁.trans ((dprojInv_cast_eq ha hq₁ hq₂ v).trans hd₂.symm)

lemma openPartial_c0_eq (e : OpenPartialHomeomorph HypSurf (E 2))
    (he_H : ∀ p ∈ e.source, e p ∈ H2Set) (he_q : ∀ p ∈ e.source, qmkE (e p) = p)
    {Γ : ℝ → ℝ → ℝ → TangentBundle (𝓡 2) HypSurf}
    (hΓc : Continuous (fun p : (ℝ × ℝ) × ℝ => Γ p.1.1 p.1.2 p.2))
    {c0 : ℝ → E 2} (hc0_cont : Continuous c0) (hc0_H : ∀ θ, c0 θ ∈ H2Set)
    (hΓ0 : ∀ θ, (Γ 0 0 θ).proj = qmkE (c0 θ))
    {θ₀ θ : ℝ} (he0 : e (qmkE (c0 θ₀)) = c0 θ₀)
    (hlm : ∀ v ∈ Icc (0 : ℝ) 1, (Γ 0 0 (θ₀ + v * (θ - θ₀))).proj ∈ e.source) :
    e (Γ 0 0 θ).proj = c0 θ := by
  have hlc : ContinuousOn (fun v => e (Γ 0 0 (θ₀ + v * (θ - θ₀))).proj) (Icc 0 1) :=
    e.continuousOn.comp
      ((tm_proj_cont.comp hΓc).comp ((continuous_const.prodMk continuous_const).prodMk
        (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn hlm
  have hrc : ContinuousOn (fun v => c0 (θ₀ + v * (θ - θ₀))) (Icc 0 1) :=
    (hc0_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
  have h1 : e (Γ 0 0 (θ₀ + 1 * (θ - θ₀))).proj = c0 (θ₀ + 1 * (θ - θ₀)) :=
    lift_unique_on_preconnected isPreconnected_Icc hlc hrc
      (fun v hv => he_H _ (hlm v hv))
      (fun _ _ => hc0_H _)
      (fun v hv => (he_q _ (hlm v hv)).trans (hΓ0 _))
      (left_mem_Icc.mpr zero_le_one)
      (by
        show e (Γ 0 0 (θ₀ + 0 * (θ - θ₀))).proj = c0 (θ₀ + 0 * (θ - θ₀))
        have hz : θ₀ + 0 * (θ - θ₀) = θ₀ := by ring
        rw [hz, hΓ0 θ₀]; exact he0)
      1 (right_mem_Icc.mpr zero_le_one)
  have h11 : θ₀ + 1 * (θ - θ₀) = θ := by ring
  rwa [h11] at h1

lemma openPartial_overlap_agree (eOf : ℝ → OpenPartialHomeomorph HypSurf (E 2))
    (he_H : ∀ θ₀ p, p ∈ (eOf θ₀).source → eOf θ₀ p ∈ H2Set)
    (he_q : ∀ θ₀ p, p ∈ (eOf θ₀).source → qmkE (eOf θ₀ p) = p)
    (he_mfd : ∀ θ₁ θ₂ p, p ∈ (eOf θ₁).source → p ∈ (eOf θ₂).source →
      eOf θ₁ p = eOf θ₂ p → ∀ v : TangentSpace (𝓡 2) p,
      @Eq (E 2) (mfderiv (𝓡 2) (𝓡 2) (eOf θ₁) p v) (mfderiv (𝓡 2) (𝓡 2) (eOf θ₂) p v))
    {Γ : ℝ → ℝ → ℝ → TangentBundle (𝓡 2) HypSurf}
    (hΓc : Continuous (fun p : (ℝ × ℝ) × ℝ => Γ p.1.1 p.1.2 p.2))
    {c0 : ℝ → E 2} (hc0_cont : Continuous c0) (hc0_H : ∀ θ, c0 θ ∈ H2Set)
    (hΓ0 : ∀ θ, (Γ 0 0 θ).proj = qmkE (c0 θ))
    (he0 : ∀ θ₀, eOf θ₀ (qmkE (c0 θ₀)) = c0 θ₀)
    {δFn : ℝ → ℝ} (hδFn : ∀ θ₀, 0 < δFn θ₀)
    (hmemFn : ∀ θ₀ s t θ, |s| < δFn θ₀ → |t| < δFn θ₀ → |θ - θ₀| < δFn θ₀ →
      (Γ s t θ).proj ∈ (eOf θ₀).source)
    (θ₁ θ₂ s t θ : ℝ)
    (hs1 : |s| < δFn θ₁) (ht1 : |t| < δFn θ₁) (hθ1 : |θ - θ₁| < δFn θ₁)
    (hs2 : |s| < δFn θ₂) (ht2 : |t| < δFn θ₂) (hθ2 : |θ - θ₂| < δFn θ₂) :
    eOf θ₁ (Γ s t θ).proj = eOf θ₂ (Γ s t θ).proj ∧
    @Eq (E 2) (mfderiv (𝓡 2) (𝓡 2) (eOf θ₁) (Γ s t θ).proj (Γ s t θ).snd)
      (mfderiv (𝓡 2) (𝓡 2) (eOf θ₂) (Γ s t θ).proj (Γ s t θ).snd) := by
  have hmul_lt : ∀ {u a d : ℝ}, u ∈ Icc (0 : ℝ) 1 → |a| < d → |u * a| < d := fun hu ha => by
    rw [abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt ha
  have hm1 : ∀ u ∈ Icc (0 : ℝ) 1, (Γ (u * s) (u * t) θ).proj ∈ (eOf θ₁).source :=
    fun u hu => hmemFn θ₁ _ _ _ (hmul_lt hu hs1) (hmul_lt hu ht1) hθ1
  have hm2 : ∀ u ∈ Icc (0 : ℝ) 1, (Γ (u * s) (u * t) θ).proj ∈ (eOf θ₂).source :=
    fun u hu => hmemFn θ₂ _ _ _ (hmul_lt hu hs2) (hmul_lt hu ht2) hθ2
  have hγu : Continuous (fun u : ℝ => (Γ (u * s) (u * t) θ).proj) :=
    (tm_proj_cont.comp hΓc).comp (((continuous_id.mul continuous_const).prodMk
      (continuous_id.mul continuous_const)).prodMk continuous_const)
  have h01 : eOf θ₁ (Γ 0 0 θ).proj = c0 θ :=
    openPartial_c0_eq (eOf θ₁) (he_H θ₁) (he_q θ₁) hΓc hc0_cont hc0_H hΓ0 (he0 θ₁) fun v hv =>
      hmemFn θ₁ 0 0 _ (by rw [abs_zero]; exact hδFn θ₁) (by rw [abs_zero]; exact hδFn θ₁)
        (by rw [add_sub_cancel_left]; exact hmul_lt hv hθ1)
  have h02 : eOf θ₂ (Γ 0 0 θ).proj = c0 θ :=
    openPartial_c0_eq (eOf θ₂) (he_H θ₂) (he_q θ₂) hΓc hc0_cont hc0_H hΓ0 (he0 θ₂) fun v hv =>
      hmemFn θ₂ 0 0 _ (by rw [abs_zero]; exact hδFn θ₂) (by rw [abs_zero]; exact hδFn θ₂)
        (by rw [add_sub_cancel_left]; exact hmul_lt hv hθ2)
  have hc1 : ContinuousOn (fun u : ℝ => eOf θ₁ (Γ (u * s) (u * t) θ).proj) (Icc 0 1) :=
    (eOf θ₁).continuousOn.comp hγu.continuousOn hm1
  have hc2 : ContinuousOn (fun u : ℝ => eOf θ₂ (Γ (u * s) (u * t) θ).proj) (Icc 0 1) :=
    (eOf θ₂).continuousOn.comp hγu.continuousOn hm2
  have hceq : eOf θ₁ (Γ s t θ).proj = eOf θ₂ (Γ s t θ).proj := by
    have h1 : eOf θ₁ (Γ (1 * s) (1 * t) θ).proj = eOf θ₂ (Γ (1 * s) (1 * t) θ).proj :=
      lift_unique_on_preconnected isPreconnected_Icc hc1 hc2
        (fun u hu => he_H θ₁ _ (hm1 u hu))
        (fun u hu => he_H θ₂ _ (hm2 u hu))
        (fun u hu => (he_q θ₁ _ (hm1 u hu)).trans (he_q θ₂ _ (hm2 u hu)).symm)
        (left_mem_Icc.mpr zero_le_one)
        (by
          show eOf θ₁ (Γ (0 * s) (0 * t) θ).proj = eOf θ₂ (Γ (0 * s) (0 * t) θ).proj
          rw [zero_mul, zero_mul]; exact h01.trans h02.symm)
        1 (right_mem_Icc.mpr zero_le_one)
    rwa [one_mul, one_mul] at h1
  exact ⟨hceq, he_mfd θ₁ θ₂ (Γ s t θ).proj
    (hmemFn θ₁ s t θ hs1 ht1 hθ1) (hmemFn θ₂ s t θ hs2 ht2 hθ2) hceq (Γ s t θ).snd⟩

lemma lift_twoParam_glue (eOf : ℝ → OpenPartialHomeomorph HypSurf (E 2))
    (he_cd : ∀ θ₀ p, p ∈ (eOf θ₀).source → ContMDiffAt (𝓡 2) (𝓡 2) ∞ (eOf θ₀) p)
    (he_H : ∀ θ₀ p, p ∈ (eOf θ₀).source → eOf θ₀ p ∈ H2Set)
    (he_q : ∀ θ₀ p, p ∈ (eOf θ₀).source → qmkE (eOf θ₀ p) = p)
    (he_mfd : ∀ θ₁ θ₂ p, p ∈ (eOf θ₁).source → p ∈ (eOf θ₂).source →
      eOf θ₁ p = eOf θ₂ p → ∀ v : TangentSpace (𝓡 2) p,
      @Eq (E 2) (mfderiv (𝓡 2) (𝓡 2) (eOf θ₁) p v) (mfderiv (𝓡 2) (𝓡 2) (eOf θ₂) p v))
    (he_tmk : ∀ θ₀ (q₀ : TangentBundle (𝓡 2) HypSurf) (c v : E 2),
      q₀.proj ∈ (eOf θ₀).source → c = eOf θ₀ q₀.proj →
      v = mfderiv (𝓡 2) (𝓡 2) (eOf θ₀) q₀.proj q₀.snd → q₀ = tmkE (c, v))
    {Γ : ℝ → ℝ → ℝ → TangentBundle (𝓡 2) HypSurf}
    (hΓ : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 2).tangent ∞
      (fun p : (ℝ × ℝ) × ℝ => Γ p.1.1 p.1.2 p.2))
    (he_fib : ∀ θ₀ s t θ, (Γ s t θ).proj ∈ (eOf θ₀).source →
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ =>
        (mfderiv (𝓡 2) (𝓡 2) (eOf θ₀) (Γ p.1.1 p.1.2 p.2).proj
          (Γ p.1.1 p.1.2 p.2).snd : E 2)) ((s, t), θ))
    {c0 : ℝ → E 2} (hc0_cont : Continuous c0) (hc0_H : ∀ θ, c0 θ ∈ H2Set)
    (hp0 : ∀ θ, (Γ 0 0 θ).proj = qmkE (c0 θ))
    (he0 : ∀ θ₀, eOf θ₀ (qmkE (c0 θ₀)) = c0 θ₀)
    (hmfd0 : ∀ θ₀ θ, (Γ 0 0 θ).proj ∈ (eOf θ₀).source →
      eOf θ₀ (Γ 0 0 θ).proj = c0 θ →
      mfderiv (𝓡 2) (𝓡 2) (eOf θ₀) (Γ 0 0 θ).proj (Γ 0 0 θ).snd = c0 θ)
    {δFn : ℝ → ℝ} (hδFn : ∀ θ₀, 0 < δFn θ₀)
    (hmemFn : ∀ θ₀ s t θ, |s| < δFn θ₀ → |t| < δFn θ₀ → |θ - θ₀| < δFn θ₀ →
      (Γ s t θ).proj ∈ (eOf θ₀).source) :
    ∃ (ε : ℝ) (C V : ℝ → ℝ → ℝ → E 2),
      0 < ε ∧
      (∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
        ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => C p.1.1 p.1.2 p.2) ((s, t), θ) ∧
        ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => V p.1.1 p.1.2 p.2) ((s, t), θ) ∧
        C s t θ ∈ H2Set ∧
        Γ s t θ = tmkE (C s t θ, V s t θ)) ∧
      (∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
        C 0 0 θ = c0 θ ∧ V 0 0 θ = c0 θ) := by
  let Ibig : Set ℝ := Icc (-1 : ℝ) (2 * Real.pi + 1)
  obtain ⟨F, hF_cov⟩ := isCompact_Icc (a := (-1 : ℝ)) (b := 2 * Real.pi + 1)
    |>.elim_finite_subcover (fun θ₀ => Metric.ball θ₀ (δFn θ₀))
      (fun _ => Metric.isOpen_ball)
      (fun θ _ => mem_iUnion.mpr ⟨θ, Metric.mem_ball_self (hδFn θ)⟩)
  have hFne : F.Nonempty := by
    have h0 := hF_cov (show (0 : ℝ) ∈ Ibig from ⟨by norm_num, by positivity⟩)
    rw [mem_iUnion₂] at h0; rcases h0 with ⟨θ₀, hθ₀, _⟩; exact ⟨θ₀, hθ₀⟩
  let ε : ℝ := F.inf' hFne δFn
  have hε0 : 0 < ε := (Finset.lt_inf'_iff hFne).mpr fun θ₀ _ => hδFn θ₀
  let C : ℝ → ℝ → ℝ → E 2 := fun s t θ =>
    if h : ∃ θ₀ ∈ F, |θ - θ₀| < δFn θ₀ then eOf h.choose (Γ s t θ).proj else c0 θ
  let V : ℝ → ℝ → ℝ → E 2 := fun s t θ =>
    if h : ∃ θ₀ ∈ F, |θ - θ₀| < δFn θ₀ then
      mfderiv (𝓡 2) (𝓡 2) (eOf h.choose) (Γ s t θ).proj (Γ s t θ).snd
    else c0 θ
  have hCV_indep := openPartial_overlap_agree eOf he_H he_q he_mfd hΓ.continuous
    hc0_cont hc0_H hp0 he0 hδFn hmemFn
  have hex_F : ∀ θ ∈ Ibig, ∃ θ₀ ∈ F, |θ - θ₀| < δFn θ₀ := fun θ hθ => by
    have := hF_cov hθ; rw [mem_iUnion₂] at this
    rcases this with ⟨θ₀, hθ₀, hd⟩
    exact ⟨θ₀, hθ₀, by rwa [Metric.mem_ball, Real.dist_eq] at hd⟩
  have hCV_eq : ∀ θ₀ ∈ F, ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ, |θ - θ₀| < δFn θ₀ →
      C s t θ = eOf θ₀ (Γ s t θ).proj ∧
      V s t θ = (mfderiv (𝓡 2) (𝓡 2) (eOf θ₀) (Γ s t θ).proj (Γ s t θ).snd : E 2) := by
    intro θ₀ hθ₀F s hs t ht θ hθ
    have hex : ∃ θ₁ ∈ F, |θ - θ₁| < δFn θ₁ := ⟨θ₀, hθ₀F, hθ⟩
    set θ₁ := hex.choose
    have hθ₁F : θ₁ ∈ F := hex.choose_spec.1
    have hθ₁ : |θ - θ₁| < δFn θ₁ := hex.choose_spec.2
    have hle0 : ε ≤ δFn θ₀ := Finset.inf'_le δFn hθ₀F
    have hle1 : ε ≤ δFn θ₁ := Finset.inf'_le δFn hθ₁F
    have hCe : C s t θ = eOf θ₁ (Γ s t θ).proj := dif_pos hex
    have hVe : V s t θ = mfderiv (𝓡 2) (𝓡 2) (eOf θ₁) (Γ s t θ).proj (Γ s t θ).snd := dif_pos hex
    rw [hCe, hVe]
    exact hCV_indep θ₁ θ₀ s t θ
      ((abs_lt.mpr hs).trans_le hle1) ((abs_lt.mpr ht).trans_le hle1) hθ₁
      ((abs_lt.mpr hs).trans_le hle0) ((abs_lt.mpr ht).trans_le hle0) hθ
  refine ⟨ε, C, V, hε0, ?_, ?_⟩
  · intro s hs t ht θ hθ
    obtain ⟨θ₀, hθ₀F, hθ₀⟩ := hex_F θ hθ
    have hle0 : ε ≤ δFn θ₀ := Finset.inf'_le δFn hθ₀F
    have hnb : (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) ×ˢ Metric.ball θ₀ (δFn θ₀) ∈ 𝓝 ((s, t), θ) :=
      prod_mem_nhds (prod_mem_nhds (isOpen_Ioo.mem_nhds hs) (isOpen_Ioo.mem_nhds ht))
        (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, Real.dist_eq]))
    have hpm : (Γ s t θ).proj ∈ (eOf θ₀).source :=
      hmemFn θ₀ s t θ ((abs_lt.mpr hs).trans_le hle0) ((abs_lt.mpr ht).trans_le hle0) hθ₀
    have hC_cd : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => eOf θ₀ (Γ p.1.1 p.1.2 p.2).proj)
        ((s, t), θ) :=
      ((he_cd θ₀ _ hpm).comp ((s, t), θ)
        ((tm_proj_contMDiff (Γ s t θ)).comp ((s, t), θ) (hΓ ((s, t), θ)))).contDiffAt
    have hV_cd := he_fib θ₀ s t θ hpm
    have hCV0 := hCV_eq θ₀ hθ₀F s hs t ht θ hθ₀
    have hwH : C s t θ ∈ H2Set := by
      rw [hCV0.1]; exact he_H θ₀ _ hpm
    refine ⟨hC_cd.congr_of_eventuallyEq (by
        filter_upwards [hnb] with ⟨⟨s', t'⟩, θ'⟩ ⟨⟨hs', ht'⟩, hθ'⟩
        exact (hCV_eq θ₀ hθ₀F s' hs' t' ht' θ'
          (by rwa [Metric.mem_ball, Real.dist_eq] at hθ')).1),
      hV_cd.congr_of_eventuallyEq (by
        filter_upwards [hnb] with ⟨⟨s', t'⟩, θ'⟩ ⟨⟨hs', ht'⟩, hθ'⟩
        exact (hCV_eq θ₀ hθ₀F s' hs' t' ht' θ'
          (by rwa [Metric.mem_ball, Real.dist_eq] at hθ')).2),
      hwH, he_tmk θ₀ (Γ s t θ) (C s t θ) (V s t θ) hpm hCV0.1 hCV0.2⟩
  · intro θ hθ
    obtain ⟨θ₀, hθ₀F, hθ₀⟩ := hex_F θ hθ
    have h0I : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε0, hε0⟩
    have hCV0 := hCV_eq θ₀ hθ₀F 0 h0I 0 h0I θ hθ₀
    have h0lt : |(0 : ℝ)| < δFn θ₀ := by rw [abs_zero]; exact hδFn θ₀
    have hpm0 : (Γ 0 0 θ).proj ∈ (eOf θ₀).source := hmemFn θ₀ 0 0 θ h0lt h0lt hθ₀
    have hsc0 : eOf θ₀ (Γ 0 0 θ).proj = c0 θ :=
      openPartial_c0_eq (eOf θ₀) (he_H θ₀) (he_q θ₀) hΓ.continuous
        hc0_cont hc0_H hp0 (he0 θ₀) fun v hv =>
          hmemFn θ₀ 0 0 _ h0lt h0lt (by
            rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hv.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) hv.2).trans_lt hθ₀)
    exact ⟨hCV0.1.trans hsc0, hCV0.2.trans (hmfd0 θ₀ θ hpm0 hsc0)⟩

lemma lift_twoParam_sigmaT {Γ : ℝ → ℝ → ℝ → TangentBundle (𝓡 2) HypSurf}
    (hΓ : IsSmoothTwoParamVariation (𝓡 2).tangent (sigmaT 0) Γ) :
    ∃ (ε : ℝ) (C V : ℝ → ℝ → ℝ → E 2),
      0 < ε ∧
      (∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
        ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => C p.1.1 p.1.2 p.2) ((s, t), θ) ∧
        ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => V p.1.1 p.1.2 p.2) ((s, t), θ) ∧
        C s t θ ∈ H2Set ∧
        Γ s t θ = tmkE (C s t θ, V s t θ)) ∧
      (∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
        C 0 0 θ = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, Real.exp (omega0 * θ)] ∧
        V 0 0 θ = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, Real.exp (omega0 * θ)]) ∧
      (∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε,
        C s t (2 * Real.pi) = (lam0 ^ 2) • C s t 0 ∧
        V s t (2 * Real.pi) = (lam0 ^ 2) • V s t 0) := by
  let c0 : ℝ → E 2 := fun θ => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, Real.exp (omega0 * θ)]
  have hc0_cont : Continuous c0 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp
      (continuous_pi fun i => by
        fin_cases i; exact continuous_const
        exact Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hc0_H : ∀ θ, c0 θ ∈ H2Set := fun θ => Real.exp_pos _
  have hΓ0 : ∀ θ, Γ 0 0 θ = tmkE (c0 θ, c0 θ) := fun θ => by
    rw [hΓ.2.2, sigmaT_eq]; simp [utPair, sigmaCoord, c0]
  have hp0 : ∀ θ, (Γ 0 0 θ).proj = qmkE (c0 θ) := fun θ =>
    (congrArg Bundle.TotalSpace.proj (hΓ0 θ)).trans (tmkE_proj (c0 θ, c0 θ))
  have hcont : Continuous (fun p : (ℝ × ℝ) × ℝ => (Γ p.1.1 p.1.2 p.2).proj) :=
    tm_proj_cont.comp hΓ.1.continuous
  have hloc : ∀ θ₀ : ℝ, ∃ (r δ : ℝ) (hr : IsGoodBall (c0 θ₀) r), 0 < δ ∧
      ∀ s t θ, |s| < δ → |t| < δ → |θ - θ₀| < δ →
        (Γ s t θ).proj ∈ (surfChart (c0 θ₀) r hr).source := by
    intro θ₀
    obtain ⟨r, hr⟩ := exists_goodBall ⟨c0 θ₀, hc0_H θ₀⟩
    have hm0 : (Γ 0 0 θ₀).proj ∈ (surfChart (c0 θ₀) r hr).source := by
      rw [hp0 θ₀, qmkE_of_mem (hc0_H θ₀)]
      exact surfChart_mem (c0 θ₀) r hr (Metric.mem_ball_self hr.1)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp
      ((hcont.continuousAt (x := ((0, 0), θ₀))).preimage_mem_nhds
        ((surfChart (c0 θ₀) r hr).open_source.mem_nhds hm0))
    refine ⟨r, δ, hr, hδ0, fun s t θ hs ht hθ =>
      show ((s, t), θ) ∈ (fun p : (ℝ × ℝ) × ℝ => (Γ p.1.1 p.1.2 p.2).proj) ⁻¹'
        (surfChart (c0 θ₀) r hr).source from hδ ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt (max_lt (by rwa [Real.dist_eq, sub_zero]) (by rwa [Real.dist_eq, sub_zero]))
      (by rwa [Real.dist_eq])
  choose rFn δFn hrFn hδFn hmemFn using hloc
  obtain ⟨ε, C, V, hε0, hreg, h00⟩ := lift_twoParam_glue
    (fun θ₀ => surfChart (c0 θ₀) (rFn θ₀) (hrFn θ₀))
    (fun θ₀ _ hpm => contMDiffAt_of_mem_maximalAtlas (n := ∞)
      (surfChart_mem_maximalAtlas (c0 θ₀) (rFn θ₀) (hrFn θ₀)) hpm)
    (fun θ₀ _ hp => (hrFn θ₀).2.1 ((surfChart (c0 θ₀) (rFn θ₀) (hrFn θ₀)).map_source hp))
    (fun θ₀ _ hp => qmkE_surfChart (hrFn θ₀) hp)
    (fun θ₁ θ₂ _ hp₁ hp₂ hceq v => openPartial_mfderiv_eq_of_eq
      (qmkE_surfChart (hrFn θ₁) hp₁) (qmkE_surfChart (hrFn θ₂) hp₂) hceq v
      (surfChart_mfderiv_eq_dprojInv (hrFn θ₁) hp₁ v)
      (surfChart_mfderiv_eq_dprojInv (hrFn θ₂) hp₂ v))
    (fun θ₀ _ _ _ hpm hc hv => tmkE_eq_of_surfChart (hrFn θ₀) hpm hc hv)
    hΓ.1
    (fun θ₀ s t θ hpm => surfChart_fib_cd hΓ.1 (c0 θ₀) (rFn θ₀) (hrFn θ₀) s t θ hpm)
    hc0_cont hc0_H hp0
    (fun θ₀ => surfChart_qmkE_self (hrFn θ₀) (hc0_H θ₀))
    (fun θ₀ θ hpm hsc =>
      (mfderiv_of_eq_tmkE (surfChart (c0 θ₀) (rFn θ₀) (hrFn θ₀)) (hΓ0 θ)).trans
        (surfChart_mfderiv_dproj (hrFn θ₀)
          (hsc ▸ (surfChart (c0 θ₀) (rFn θ₀) (hrFn θ₀)).map_source hpm) (c0 θ)))
    hδFn hmemFn
  exact ⟨ε, C, V, hε0, hreg, h00, lift_twoParam_per hΓ.2.1 hε0 C V hreg h00⟩

/-- First derivative of `t ↦ loopEnergy hypSasaki (Γ s t)` at `t = 0` in lifted coordinates! -/
lemma sasaki_energy_in_lift {C V : ℝ → E 2}
    (hC : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ContDiffAt ℝ ∞ C θ)
    (hV : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ContDiffAt ℝ ∞ V θ)
    (hH : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), C θ ∈ H2Set) :
    loopEnergy (𝓡 2).tangent hypSasaki (fun θ => tmkE (C θ, V θ)) =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (h2Inner (C θ) (deriv C θ) (deriv C θ) +
         h2Inner (C θ) (deriv V θ + h2Chris (C θ) (deriv C θ) (V θ))
                       (deriv V θ + h2Chris (C θ) (deriv C θ) (V θ))) := by
  dsimp [loopEnergy]; congr 1
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le two_pi_pos.le] at hθ
  have hdC := ((hC θ hθ).differentiableAt (by simp)).hasDerivAt
  have hdV := ((hV θ hθ).differentiableAt (by simp)).hasDerivAt
  have hvel : loopVel (𝓡 2).tangent (fun u => tmkE (C u, V u)) θ =
      mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (C θ, V θ) (deriv C θ, deriv V θ) := by
    dsimp [loopVel]
    have hcomp := DFunLike.congr_fun
      (mfderiv_comp θ ((tmkE_contMDiffAt (a := (C θ, V θ)) (hH θ hθ)).mdifferentiableAt (by simp))
        ((hdC.prodMk hdV).hasFDerivAt.hasMFDerivAt.mdifferentiableAt)) (1 : ℝ)
    refine hcomp.trans ?_
    change mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (C θ, V θ)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, E 2 × E 2) (fun u => (C u, V u)) θ (1 : ℝ)) = _
    rw [(hdC.prodMk hdV).hasFDerivAt.hasMFDerivAt.mfderiv]
    congr 1; exact one_smul ℝ _
  rw [hvel, hypSasaki_tmkE (hH θ hθ)]

/-- `sigmaT 0` is a closed geodesic of `(T HypSurf, hypSasaki)`. -/
lemma sigmaT_isClosedGeodesic : IsClosedGeodesic (𝓡 2).tangent hypSasaki (sigmaT 0) := by
  refine ⟨⟨fun θ => congrArg Subtype.val (sigmaU_periodic 0 θ),
    show ContMDiff 𝓘(ℝ) (𝓡 2).tangent ∞ ((fun p : ℝ × ℝ => sigmaT p.1 p.2) ∘ fun θ => (0, θ)) from
      sigmaT_contMDiff.comp ((contDiff_const.prodMk contDiff_id).contMDiff)⟩, ?_, ?_⟩
  · -- Nonzero velocity at `θ = 0` (`om₀ > 0`)
    refine ⟨0, fun h0 => ?_⟩
    have hc : ContDiff ℝ ∞ (fun θ : ℝ => utPair (sigmaCoord 0 θ)) :=
      utPair_contDiff.comp (sigmaCoord_contDiff.comp (ContDiff.prodMk contDiff_const contDiff_id))
    have hfn : sigmaT 0 = tmkE ∘ fun θ => utPair (sigmaCoord 0 θ) := funext (sigmaT_eq 0)
    have hvel : loopVel (𝓡 2).tangent (sigmaT 0) 0 =
        mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (utPair (sigmaCoord 0 0))
          (deriv (fun θ => (utPair (sigmaCoord 0 θ)).1) 0,
           deriv (fun θ => (utPair (sigmaCoord 0 θ)).2) 0) := by
      rw [hfn]; dsimp [loopVel]
      have hd1 : HasDerivAt (fun θ => (utPair (sigmaCoord 0 θ)).1) _ 0 :=
        ((contDiff_fst.comp hc).contDiffAt.differentiableAt (by simp)).hasDerivAt
      have hd2 : HasDerivAt (fun θ => (utPair (sigmaCoord 0 θ)).2) _ 0 :=
        ((contDiff_snd.comp hc).contDiffAt.differentiableAt (by simp)).hasDerivAt
      have hd12 : HasDerivAt (fun θ => utPair (sigmaCoord 0 θ)) _ 0 := hd1.prodMk hd2
      have hcp := DFunLike.congr_fun (mfderiv_comp (0 : ℝ)
        ((tmkE_contMDiffAt (a := utPair (sigmaCoord 0 0))
          (show (0 : ℝ) < Real.exp _ from Real.exp_pos _)).mdifferentiableAt (by simp))
        hd12.hasFDerivAt.hasMFDerivAt.mdifferentiableAt) (1 : ℝ)
      refine hcp.trans ?_
      change mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (utPair (sigmaCoord 0 0))
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, E 2 × E 2) (fun θ => utPair (sigmaCoord 0 θ)) 0 (1 : ℝ)) = _
      rw [hd12.hasFDerivAt.hasMFDerivAt.mfderiv]; congr 1; exact one_smul ℝ _
    have hp := congrArg (mfderiv (𝓡 2).tangent (𝓡 2) TotalSpace.proj (sigmaT 0 0)) h0
    rw [map_zero] at hp
    rw [sigmaT_eq 0 0] at hvel
    have hp2 : dproj (utPair (sigmaCoord 0 0)).1
        (deriv (fun θ => (utPair (sigmaCoord 0 θ)).1) 0) = 0 := by
      rw [← proj_mfderiv_tmkE (show (utPair (sigmaCoord 0 0)).1 ∈ H2Set from Real.exp_pos _)
        (utPair (sigmaCoord 0 0)).2 _ (deriv (fun θ => (utPair (sigmaCoord 0 θ)).2) 0)]
      have hsq := sigmaT_eq 0 0
      revert hvel hp; rw [← hsq]; intro hvel hp; rwa [← hvel]
    have hd0 := congrArg (dprojInv (utPair (sigmaCoord 0 0)).1) hp2
    rw [dprojInv_dproj (show (utPair (sigmaCoord 0 0)).1 ∈ H2Set from Real.exp_pos _), map_zero] at hd0
    have hd1 : deriv (fun θ : ℝ => Real.exp (omega0 * θ)) 0 = omega0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul omega0).exp).deriv
    have hcoord : (deriv (fun θ => (utPair (sigmaCoord 0 θ)).1) 0) 1 = omega0 := by
      rw [← hd1]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0
        ((contDiff_fst.comp hc).contDiffAt.differentiableAt (by simp)).hasDerivAt).deriv).symm
    have : (0 : ℝ) = omega0 := by rw [← hcoord, hd0]; rfl
    exact omega0_pos.ne' this.symm
  · -- Vanishing first variation: `E_{g_S}(Γ s) = E_base(s) + E_vert(s)`!
    intro Γ hΓ
    let Γ2 : ℝ → ℝ → ℝ → TangentBundle (𝓡 2) HypSurf := fun s _ θ => Γ s θ
    have hΓ2 : IsSmoothTwoParamVariation (𝓡 2).tangent (sigmaT 0) Γ2 :=
      ⟨hΓ.1.comp (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contMDiff),
       fun s _ => hΓ.2.1 s, hΓ.2.2⟩
    obtain ⟨ε, C, V, hε0, hreg, h00, hper⟩ := lift_twoParam_sigmaT hΓ2
    let Eb : ℝ → ℝ := fun s =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi), h2Inner (C s 0 θ) (deriv (C s 0) θ) (deriv (C s 0) θ)
    let Ev : ℝ → ℝ := fun s =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        h2Inner (C s 0 θ) (deriv (V s 0) θ + h2Chris (C s 0 θ) (deriv (C s 0) θ) (V s 0 θ))
                          (deriv (V s 0) θ + h2Chris (C s 0 θ) (deriv (C s 0) θ) (V s 0 θ))
    have h0I : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε0, hε0⟩
    have hIsub : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1) :=
      fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hE_split : (fun s => loopEnergy (𝓡 2).tangent hypSasaki (Γ s)) =ᶠ[𝓝 0]
        (fun s => (1 / (2 * Real.pi)) * (Eb s + Ev s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0I] with s hs
      have hfn : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Γ s θ = tmkE (C s 0 θ, V s 0 θ) :=
        fun θ hθ => (hreg s hs 0 h0I θ (hIsub θ hθ)).2.2.2
      have hC_s : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ContDiffAt ℝ ∞ (C s 0) θ := fun θ hθ =>
        (hreg s hs 0 h0I θ (hIsub θ hθ)).1.comp θ
          ((contDiff_const.prodMk contDiff_const).prodMk contDiff_id).contDiffAt
      have hV_s : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ContDiffAt ℝ ∞ (V s 0) θ := fun θ hθ =>
        (hreg s hs 0 h0I θ (hIsub θ hθ)).2.1.comp θ
          ((contDiff_const.prodMk contDiff_const).prodMk contDiff_id).contDiffAt
      have hE1 : loopEnergy (𝓡 2).tangent hypSasaki (Γ s) =
          loopEnergy (𝓡 2).tangent hypSasaki (fun θ => tmkE (C s 0 θ, V s 0 θ)) := by
        dsimp [loopEnergy]; congr 1
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le two_pi_pos.le] at hθ
        have hev : Γ s =ᶠ[𝓝 θ] fun u => tmkE (C s 0 u, V s 0 u) := by
          filter_upwards [Icc_mem_nhds (by linarith [hθ.1] : -1 < θ)
            (by linarith [hθ.2] : θ < 2 * Real.pi + 1)] with u hu
          exact (hreg s hs 0 h0I u hu).2.2.2
        have hv : loopVel (𝓡 2).tangent (Γ s) θ =
            loopVel (𝓡 2).tangent (fun u => tmkE (C s 0 u, V s 0 u)) θ := by
          dsimp [loopVel]; rw [hev.mfderiv_eq]; rfl
        have hp := hev.self_of_nhds
        revert hv; rw [hp]; intro hv; rw [hv]
      rw [hE1, sasaki_energy_in_lift hC_s hV_s
        (fun θ hθ => (hreg s hs 0 h0I θ (hIsub θ hθ)).2.2.1)]
      have hcont_b : ContinuousOn (fun θ => h2Inner (C s 0 θ) (deriv (C s 0) θ) (deriv (C s 0) θ))
          (Icc 0 (2 * Real.pi)) := fun θ hθ => by
        have hc := hC_s θ hθ
        have hd : ContDiffAt ℝ ∞ (deriv (C s 0)) θ :=
          ((hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).congr_of_eventuallyEq
            (by filter_upwards [(ev_diff hc)] with u hu
                exact (DFunLike.congr_fun hu.hasDerivAt.hasFDerivAt.fderiv 1).trans (one_smul ℝ _))
        have p0 : Continuous (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        have p1 : Continuous (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
        exact ((((p0.continuousAt.comp hd.continuousAt).mul (p0.continuousAt.comp hd.continuousAt)).add
          ((p1.continuousAt.comp hd.continuousAt).mul (p1.continuousAt.comp hd.continuousAt))).div
          ((p1.continuousAt.comp hc.continuousAt).pow 2)
          (pow_ne_zero 2 (show 0 < C s 0 θ 1 from (hreg s hs 0 h0I θ (hIsub θ hθ)).2.2.1).ne')).continuousWithinAt
      have hcont_v : ContinuousOn (fun θ =>
          h2Inner (C s 0 θ) (deriv (V s 0) θ + h2Chris (C s 0 θ) (deriv (C s 0) θ) (V s 0 θ))
                            (deriv (V s 0) θ + h2Chris (C s 0 θ) (deriv (C s 0) θ) (V s 0 θ)))
          (Icc 0 (2 * Real.pi)) := fun θ hθ => by
        have hc := hC_s θ hθ; have hv := hV_s θ hθ
        have hdc : ContinuousAt (deriv (C s 0)) θ :=
          (((hc.fderiv_right (m := ∞) (by simp)).clm_apply
            (contDiffAt_const (c := (1 : ℝ)))).continuousAt).congr
            (by filter_upwards [ev_diff hc] with u hu
                exact (DFunLike.congr_fun hu.hasDerivAt.hasFDerivAt.fderiv 1).trans
                  (one_smul ℝ _))
        have hdv : ContinuousAt (deriv (V s 0)) θ :=
          (((hv.fderiv_right (m := ∞) (by simp)).clm_apply
            (contDiffAt_const (c := (1 : ℝ)))).continuousAt).congr
            (by filter_upwards [ev_diff hv] with u hu
                exact (DFunLike.congr_fun hu.hasDerivAt.hasFDerivAt.fderiv 1).trans
                  (one_smul ℝ _))
        have hy_ne : C s 0 θ 1 ≠ 0 := (show 0 < C s 0 θ 1 from (hreg s hs 0 h0I θ (hIsub θ hθ)).2.2.1).ne'
        have p0 : Continuous (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        have p1 : Continuous (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
        have k0 : ContinuousAt (fun u => deriv (V s 0) u 0 -
            (deriv (C s 0) u 0 * V s 0 u 1 + deriv (C s 0) u 1 * V s 0 u 0) / C s 0 u 1) θ :=
          (p0.continuousAt.comp hdv).sub ((((p0.continuousAt.comp hdc).mul (p1.continuousAt.comp hv.continuousAt)).add
            ((p1.continuousAt.comp hdc).mul (p0.continuousAt.comp hv.continuousAt))).div (p1.continuousAt.comp hc.continuousAt) hy_ne)
        have k1 : ContinuousAt (fun u => deriv (V s 0) u 1 +
            (deriv (C s 0) u 0 * V s 0 u 0 - deriv (C s 0) u 1 * V s 0 u 1) / C s 0 u 1) θ :=
          (p1.continuousAt.comp hdv).add ((((p0.continuousAt.comp hdc).mul (p0.continuousAt.comp hv.continuousAt)).sub
            ((p1.continuousAt.comp hdc).mul (p1.continuousAt.comp hv.continuousAt))).div (p1.continuousAt.comp hc.continuousAt) hy_ne)
        have htot := ((k0.mul k0).add (k1.mul k1)).div ((p1.continuousAt.comp hc.continuousAt).pow 2)
          (pow_ne_zero 2 hy_ne)
        refine htot.continuousWithinAt.congr (fun u _ => ?_) ?_
        · simp [h2Inner, h2Chris]; ring
        · simp [h2Inner, h2Chris]; ring
      rw [intervalIntegral.integral_add
        (hcont_b.intervalIntegrable_of_Icc two_pi_pos.le)
        (hcont_v.intervalIntegrable_of_Icc two_pi_pos.le)]
    have hEb_d : HasDerivAt Eb 0 0 := by
      let xF : ℝ → ℝ → ℝ := fun s θ => C s 0 θ 0
      let yF : ℝ → ℝ → ℝ := fun s θ => C s 0 θ 1
      have hxy_cd : ∀ s ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
          ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => xF p.1 p.2) (s, θ) ∧
          ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => yF p.1 p.2) (s, θ) := fun s hs θ hθ => by
        have hc := (hreg s hs 0 h0I θ hθ).1.comp (s, θ)
          ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffAt
        exact ⟨((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ∞)).contDiffAt.comp (s, θ) hc,
               ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := ∞)).contDiffAt.comp (s, θ) hc⟩
      let r := ε / 2
      have hr0 : 0 < r := half_pos hε0
      have hrI : ∀ s ∈ Icc (-r) r, s ∈ Ioo (-ε) ε := fun s hs =>
        ⟨by linarith [show -(ε / 2) ≤ s from hs.1, hε0], by linarith [show s ≤ ε / 2 from hs.2, hε0]⟩
      let dF : ℝ → ℝ → ℝ := fun s θ =>
        let ux := deriv (xF s) θ; let uy := deriv (yF s) θ; let yv := yF s θ
        let dux := deriv (fun u => deriv (xF u) θ) s
        let duy := deriv (fun u => deriv (yF u) θ) s
        let dyv := deriv (fun u => yF u θ) s
        ((2 * ux * dux + 2 * uy * duy) * yv ^ 2 - (ux ^ 2 + uy ^ 2) * (2 * yv * dyv)) / yv ^ 4
      have hpart_cont : ∀ (G : ℝ → ℝ → ℝ),
          (∀ s ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
            ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2) (s, θ)) →
          ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc (-r) r ×ˢ Icc 0 (2 * Real.pi)) ∧
          ContinuousOn (fun p : ℝ × ℝ => deriv (G p.1) p.2) (Icc (-r) r ×ˢ Icc 0 (2 * Real.pi)) ∧
          ContinuousOn (fun p : ℝ × ℝ => deriv (fun u => G u p.2) p.1)
            (Icc (-r) r ×ˢ Icc 0 (2 * Real.pi)) ∧
          ContinuousOn (fun p : ℝ × ℝ => deriv (fun u => deriv (G u) p.2) p.1)
            (Icc (-r) r ×ˢ Icc 0 (2 * Real.pi)) := by
        intro G hG
        have hGθ : ∀ s ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
            ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => deriv (G p.1) p.2) (s, θ) := fun s hs θ hθ => by
          have hc := hG s hs θ hθ
          refine ((hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const (g := fun _ => ((0 : ℝ), (1 : ℝ)))).congr_of_eventuallyEq ?_
          filter_upwards [(ev_diff hc)] with p hp
          exact ((DifferentiableAt.hasFDerivAt hp).comp_hasDerivAt p.2
            ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
        have hGs : ∀ (H : ℝ → ℝ → ℝ),
            (∀ s ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
              ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => H p.1 p.2) (s, θ)) →
            ∀ s ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
              ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => deriv (fun u => H u p.2) p.1) (s, θ) := by
          intro H hH s hs θ hθ
          have hc := hH s hs θ hθ
          refine ((hc.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := ((1 : ℝ), (0 : ℝ))))).congr_of_eventuallyEq ?_
          filter_upwards [(ev_diff hc)] with p hp
          exact ((DifferentiableAt.hasFDerivAt hp).comp_hasDerivAt p.1
            ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
        exact ⟨fun p hp => (hG p.1 (hrI p.1 hp.1) p.2 (hIsub p.2 hp.2)).continuousAt.continuousWithinAt,
               fun p hp => (hGθ p.1 (hrI p.1 hp.1) p.2 (hIsub p.2 hp.2)).continuousAt.continuousWithinAt,
               fun p hp => (hGs G hG p.1 (hrI p.1 hp.1) p.2 (hIsub p.2 hp.2)).continuousAt.continuousWithinAt,
               fun p hp => (hGs _ hGθ p.1 (hrI p.1 hp.1) p.2 (hIsub p.2 hp.2)).continuousAt.continuousWithinAt⟩
      obtain ⟨_, hux_c, _, hdux_c⟩ := hpart_cont xF fun s hs θ hθ => (hxy_cd s hs θ hθ).1
      obtain ⟨hyv_c, huy_c, hdyv_c, hduy_c⟩ := hpart_cont yF fun s hs θ hθ => (hxy_cd s hs θ hθ).2
      have hdF_c : ContinuousOn (fun p : ℝ × ℝ => dF p.1 p.2)
          (Icc (-r) r ×ˢ Set.uIcc 0 (2 * Real.pi)) := by
        rw [Set.uIcc_of_le two_pi_pos.le]
        exact (((((continuousOn_const.mul hux_c).mul hdux_c).add
          ((continuousOn_const.mul huy_c).mul hduy_c)).mul (hyv_c.pow 2)).sub
          (((hux_c.pow 2).add (huy_c.pow 2)).mul
            ((continuousOn_const.mul hyv_c).mul hdyv_c))).div (hyv_c.pow 4)
          (fun p hp => pow_ne_zero 4 (show 0 < yF p.1 p.2 from
            (hreg p.1 (hrI p.1 hp.1) 0 h0I p.2 (hIsub p.2 hp.2)).2.2.1).ne')
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hdF_c
      have hEb_eq : ∀ s ∈ Metric.ball (0 : ℝ) r, Eb s =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (deriv (xF s) θ ^ 2 + deriv (yF s) θ ^ 2) / (yF s θ) ^ 2 := fun s hs => by
        have hs' : s ∈ Ioo (-ε) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs
          exact ⟨by linarith [show -(ε / 2) < s from hs.1, hε0], by linarith [show s < ε / 2 from hs.2, hε0]⟩
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le two_pi_pos.le] at hθ
        have hc := ((hreg s hs' 0 h0I θ (hIsub θ hθ)).1.comp θ
          ((contDiff_const.prodMk contDiff_const).prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
        have e0 : deriv (C s 0) θ 0 = deriv (xF s) θ :=
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt θ hc.hasDerivAt).deriv).symm
        have e1 : deriv (C s 0) θ 1 = deriv (yF s) θ :=
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt θ hc.hasDerivAt).deriv).symm
        simp [h2Inner, e0, e1, sq, yF]
      have hhd : HasDerivAt Eb (∫ θ in (0 : ℝ)..(2 * Real.pi), dF 0 θ) 0 := by
        refine ((intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun s θ => (deriv (xF s) θ ^ 2 + deriv (yF s) θ ^ 2) / (yF s θ) ^ 2)
          (F' := dF) (s := Metric.ball 0 r) (bound := fun _ => B)
          (Metric.ball_mem_nhds 0 hr0) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2).congr_of_eventuallyEq
          (by filter_upwards [Metric.ball_mem_nhds 0 hr0] with s hs; exact hEb_eq s hs)
        · filter_upwards [Metric.ball_mem_nhds 0 hr0] with s hs
          have hsI : s ∈ Icc (-r) r := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs; exact ⟨hs.1.le, hs.2.le⟩
          have hc : ContinuousOn (fun θ => (deriv (xF s) θ ^ 2 + deriv (yF s) θ ^ 2) / (yF s θ) ^ 2)
              (Set.uIcc 0 (2 * Real.pi)) := by
            rw [Set.uIcc_of_le two_pi_pos.le]
            exact (((hux_c.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ => ⟨hsI, hθ⟩).pow 2).add
              ((huy_c.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ => ⟨hsI, hθ⟩).pow 2)).div
              ((hyv_c.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ => ⟨hsI, hθ⟩).pow 2)
              (fun θ hθ => pow_ne_zero 2 (show 0 < yF s θ from
                (hreg s (hrI s hsI) 0 h0I θ (hIsub θ hθ)).2.2.1).ne')
          exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
        · have hsI : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le two_pi_pos.le]
          exact (((hux_c.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ => ⟨hsI, hθ⟩).pow 2).add
            ((huy_c.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ => ⟨hsI, hθ⟩).pow 2)).div
            ((hyv_c.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ => ⟨hsI, hθ⟩).pow 2)
            (fun θ hθ => pow_ne_zero 2 (show 0 < yF 0 θ from
              (hreg 0 h0I 0 h0I θ (hIsub θ hθ)).2.2.1).ne')
        · have hsI : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
          exact ((hdF_c.comp (continuousOn_const.prodMk continuousOn_id)
            fun θ hθ => ⟨hsI, hθ⟩).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
        · refine Filter.Eventually.of_forall fun θ hθ s hs => hB (s, θ) ⟨?_, Set.uIoc_subset_uIcc hθ⟩
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs; exact ⟨hs.1.le, hs.2.le⟩
        · refine Filter.Eventually.of_forall fun θ hθ s hs => ?_
          rw [Set.uIoc_of_le two_pi_pos.le] at hθ
          have hs' : s ∈ Ioo (-ε) ε := hrI s (by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs; exact ⟨hs.1.le, hs.2.le⟩)
          have hθ' := hIsub θ ⟨hθ.1.le, hθ.2⟩
          rcases hxy_cd s hs' θ hθ' with ⟨hxc, hyc⟩
          have hd_ux : DifferentiableAt ℝ (fun u => deriv (xF u) θ) s := by
            have h1 : ContDiffAt ℝ ∞ (fun u => fderiv ℝ (fun p : ℝ × ℝ => xF p.1 p.2) (u, θ) (0, 1)) s :=
              ((hxc.fderiv_right (m := ∞) (by simp)).comp s (contDiff_id.prodMk contDiff_const).contDiffAt).clm_apply contDiffAt_const
            exact (h1.congr_of_eventuallyEq (by
              filter_upwards [((continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => θ)).continuousAt).preimage_mem_nhds
                ((ev_diff hxc))] with u hu
              exact ((DifferentiableAt.hasFDerivAt hu).comp_hasDerivAt θ
                ((hasDerivAt_const θ u).prodMk (hasDerivAt_id θ))).deriv)).differentiableAt (by simp)
          have hd_uy : DifferentiableAt ℝ (fun u => deriv (yF u) θ) s := by
            have h1 : ContDiffAt ℝ ∞ (fun u => fderiv ℝ (fun p : ℝ × ℝ => yF p.1 p.2) (u, θ) (0, 1)) s :=
              ((hyc.fderiv_right (m := ∞) (by simp)).comp s (contDiff_id.prodMk contDiff_const).contDiffAt).clm_apply contDiffAt_const
            exact (h1.congr_of_eventuallyEq (by
              filter_upwards [((continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => θ)).continuousAt).preimage_mem_nhds
                ((ev_diff hyc))] with u hu
              exact ((DifferentiableAt.hasFDerivAt hu).comp_hasDerivAt θ
                ((hasDerivAt_const θ u).prodMk (hasDerivAt_id θ))).deriv)).differentiableAt (by simp)
          have hd_yv : DifferentiableAt ℝ (fun u => yF u θ) s :=
            (hyc.comp s (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
          have hyv_ne : yF s θ ≠ 0 := (show 0 < yF s θ from (hreg s hs' 0 h0I θ hθ').2.2.1).ne'
          refine (((hd_ux.hasDerivAt.pow 2).add (hd_uy.hasDerivAt.pow 2)).div
            (hd_yv.hasDerivAt.pow 2) (pow_ne_zero 2 hyv_ne)).congr_deriv ?_
          simp only [dF, Pi.pow_apply, Pi.add_apply, Nat.add_one_sub_one, pow_one]
          push_cast; ring
      convert hhd using 1
      let ys : ℝ → ℝ := fun θ => deriv (fun u => yF u θ) 0
      have htele : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t => 2 * omega0 * (ys t / Real.exp (omega0 * t))) (dF 0 θ) θ := by
        intro θ hθ
        have hθ' := hIsub θ hθ
        have hyc := (hxy_cd 0 h0I θ hθ').2
        have hsch : HasDerivAt ys (deriv (fun u => deriv (yF u) θ) 0) θ := by
          have hf' := hyc.fderiv_right (m := ∞) (by simp)
          have h1 : ContDiffAt ℝ ∞
              (fun t => fderiv ℝ (fun p : ℝ × ℝ => yF p.1 p.2) (0, t) (1, 0)) θ :=
            (hf'.comp θ (contDiff_const.prodMk contDiff_id).contDiffAt).clm_apply contDiffAt_const
          let G : ℝ × ℝ → ℝ := fun p => yF p.1 p.2
          have hf'd : DifferentiableAt ℝ (fderiv ℝ G) (0, θ) := hf'.differentiableAt (by simp)
          have h0 : HasDerivAt (fun t : ℝ => fderiv ℝ G (0, t) (1, 0))
              (fderiv ℝ (fderiv ℝ G) (0, θ) (0, 1) (1, 0)) θ :=
            (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt θ
              (hf'd.hasFDerivAt.comp_hasDerivAt θ
                ((hasDerivAt_const θ (0 : ℝ)).prodMk (hasDerivAt_id θ)))
          have he1 : ys =ᶠ[𝓝 θ] fun t => fderiv ℝ G (0, t) (1, 0) := by
            have hcc : ContinuousAt (fun t : ℝ => ((0 : ℝ), t)) θ :=
              (continuous_const.prodMk continuous_id).continuousAt
            filter_upwards [hcc.preimage_mem_nhds (ev_diff hyc)] with t ht
            exact ((DifferentiableAt.hasFDerivAt ht).comp_hasDerivAt (0 : ℝ)
              ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))).deriv
          have hd_lhs := h0.congr_of_eventuallyEq he1
          have h1 : HasDerivAt (fun u : ℝ => fderiv ℝ G (u, θ) (0, 1))
              (fderiv ℝ (fderiv ℝ G) (0, θ) (1, 0) (0, 1)) 0 :=
            (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
              (hf'd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
                ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) θ)))
          have he2 : (fun u => deriv (yF u) θ) =ᶠ[𝓝 0] fun u => fderiv ℝ G (u, θ) (0, 1) := by
            have hcc : ContinuousAt (fun u : ℝ => (u, θ)) 0 :=
              (continuous_id.prodMk continuous_const).continuousAt
            filter_upwards [hcc.preimage_mem_nhds (ev_diff hyc)] with u hu
            exact ((DifferentiableAt.hasFDerivAt hu).comp_hasDerivAt θ
              ((hasDerivAt_const θ u).prodMk (hasDerivAt_id θ))).deriv
          have hd_rhs := (h1.congr_of_eventuallyEq he2).deriv
          have h2le : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
            rw [minSmoothness_of_isRCLikeNormedField]
            exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
          have hsym := hyc.isSymmSndFDerivAt h2le ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
          rw [hd_rhs, hsym]; exact hd_lhs
        have hx0 : deriv (xF 0) θ = 0 := by
          have : xF 0 =ᶠ[𝓝 θ] fun _ => 0 := by
            filter_upwards [Icc_mem_nhds (by linarith [hθ.1] : -1 < θ)
              (by linarith [hθ.2] : θ < 2 * Real.pi + 1)] with t ht
            exact congrArg (fun w : E 2 => w 0) (h00 t ht).1
          rw [this.deriv_eq, deriv_const]
        have hy0_v : yF 0 θ = Real.exp (omega0 * θ) :=
          congrArg (fun w : E 2 => w 1) (h00 θ hθ').1
        have hy0_d : deriv (yF 0) θ = omega0 * Real.exp (omega0 * θ) := by
          have : yF 0 =ᶠ[𝓝 θ] fun t => Real.exp (omega0 * t) := by
            filter_upwards [Icc_mem_nhds (by linarith [hθ.1] : -1 < θ)
              (by linarith [hθ.2] : θ < 2 * Real.pi + 1)] with t ht
            exact congrArg (fun w : E 2 => w 1) (h00 t ht).1
          rw [this.deriv_eq]
          have hd := (((hasDerivAt_id θ).const_mul omega0).exp).deriv
          rw [mul_one, mul_comm] at hd; exact hd
        have he_ne : Real.exp (omega0 * θ) ≠ 0 := (Real.exp_pos _).ne'
        have hexp : HasDerivAt (fun t => Real.exp (omega0 * t))
            (omega0 * Real.exp (omega0 * θ)) θ := by
          have hh := ((hasDerivAt_id θ).const_mul omega0).exp
          rw [mul_one, mul_comm] at hh; exact hh
        refine ((hsch.div hexp he_ne).const_mul (2 * omega0)).congr_deriv ?_
        dsimp only [dF, ys]; rw [hx0, hy0_v, hy0_d]
        field_simp [he_ne]; ring
      have hs0I : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
      have hint_dF : IntervalIntegrable (dF 0) volume 0 (2 * Real.pi) :=
        (hdF_c.comp (continuousOn_const.prodMk continuousOn_id)
          fun θ hθ => ⟨hs0I, hθ⟩).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ hθ => htele θ (by rwa [Set.uIcc_of_le two_pi_pos.le] at hθ)) hint_dF]
      have hys_per : ys (2 * Real.pi) = lam0 ^ 2 * ys 0 := by
        have hev : (fun s => yF s (2 * Real.pi)) =ᶠ[𝓝 0] fun s => lam0 ^ 2 * yF s 0 := by
          filter_upwards [isOpen_Ioo.mem_nhds h0I] with s hs
          exact congrArg (fun w : E 2 => w 1) (hper s hs 0 h0I).1
        dsimp only [ys]; rw [hev.deriv_eq, deriv_const_mul]
        have emb : ContDiff ℝ ∞ (fun s : ℝ => ((s, (0 : ℝ)), (0 : ℝ))) :=
          (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
        exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := ∞)).contDiffAt.comp
          (0 : ℝ) (ContDiffAt.comp (f := fun s : ℝ => ((s, (0 : ℝ)), (0 : ℝ))) (0 : ℝ)
            (hreg 0 h0I 0 h0I 0 ⟨by norm_num, by positivity⟩).1 emb.contDiffAt)).differentiableAt
          (by simp)
      rw [hys_per, exp_omega0_two_pi, mul_zero, Real.exp_zero, div_one,
        mul_div_cancel_left₀ _ (by nlinarith [lam0_gt_one]), sub_self]
    have hEv_d : HasDerivAt Ev 0 0 := by
      let Kvec : ℝ → ℝ → E 2 := fun s θ =>
        deriv (V s 0) θ + h2Chris (C s 0 θ) (deriv (C s 0) θ) (V s 0 θ)
      have hK0 : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Kvec 0 θ = 0 := fun θ hθ => by
        have hnb : Icc (-1 : ℝ) (2 * Real.pi + 1) ∈ 𝓝 θ :=
          Icc_mem_nhds (by linarith [hθ.1]) (by linarith [hθ.2])
        have hθ' : θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        have hd0 : deriv (fun u => (WithLp.equiv 2 (Fin 2 → ℝ)).symm
            (![0, Real.exp (omega0 * u)] : Fin 2 → ℝ)) θ =
            (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, omega0 * Real.exp (omega0 * θ)] := by
          have hp : HasDerivAt (fun u : ℝ => (![0, Real.exp (omega0 * u)] : Fin 2 → ℝ))
              ![0, omega0 * Real.exp (omega0 * θ)] θ :=
            hasDerivAt_pi.mpr fun i => by
              fin_cases i; exact hasDerivAt_const θ 0
              have hh := ((hasDerivAt_id θ).const_mul omega0).exp
              rw [mul_one, mul_comm] at hh; exact hh
          exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
            θ hp).deriv
        let cBase : ℝ → E 2 :=
          fun u => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, Real.exp (omega0 * u)]
        have eC : C 0 0 =ᶠ[𝓝 θ] cBase := by filter_upwards [hnb] with u hu; exact (h00 u hu).1
        have eV : V 0 0 =ᶠ[𝓝 θ] cBase := by filter_upwards [hnb] with u hu; exact (h00 u hu).2
        have he_ne : Real.exp (omega0 * θ) ≠ 0 := (Real.exp_pos _).ne'
        dsimp only [Kvec]
        rw [eC.deriv_eq, eV.deriv_eq, hd0, (h00 θ hθ').1, (h00 θ hθ').2]
        ext i; fin_cases i
        · simp [h2Chris]
        · change omega0 * Real.exp (omega0 * θ) +
            (0 * 0 - omega0 * Real.exp (omega0 * θ) * Real.exp (omega0 * θ)) /
              Real.exp (omega0 * θ) = 0
          field_simp [he_ne]; ring
      have hK_cd : ∀ s ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
          ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Kvec p.1 p.2) (s, θ) := fun s hs θ hθ => by
        have emb : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((p.1, (0 : ℝ)), p.2)) :=
          (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
        have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => C p.1 0 p.2) (s, θ) :=
          ContDiffAt.comp (g := fun q : (ℝ × ℝ) × ℝ => C q.1.1 q.1.2 q.2)
            (f := fun p : ℝ × ℝ => ((p.1, (0 : ℝ)), p.2)) (s, θ)
            (hreg s hs 0 h0I θ hθ).1 emb.contDiffAt
        have hv : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => V p.1 0 p.2) (s, θ) :=
          ContDiffAt.comp (g := fun q : (ℝ × ℝ) × ℝ => V q.1.1 q.1.2 q.2)
            (f := fun p : ℝ × ℝ => ((p.1, (0 : ℝ)), p.2)) (s, θ)
            (hreg s hs 0 h0I θ hθ).2.1 emb.contDiffAt
        have hdc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => deriv (C p.1 0) p.2) (s, θ) :=
          ((hc.fderiv_right (m := ∞) (by simp)).clm_apply
            (contDiffAt_const (c := ((0 : ℝ), (1 : ℝ))))).congr_of_eventuallyEq
            (by filter_upwards [ev_diff hc] with p hp
                exact ((DifferentiableAt.hasFDerivAt hp).comp_hasDerivAt p.2
                  ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv)
        have hdv : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => deriv (V p.1 0) p.2) (s, θ) :=
          ((hv.fderiv_right (m := ∞) (by simp)).clm_apply
            (contDiffAt_const (c := ((0 : ℝ), (1 : ℝ))))).congr_of_eventuallyEq
            (by filter_upwards [ev_diff hv] with p hp
                exact ((DifferentiableAt.hasFDerivAt hp).comp_hasDerivAt p.2
                  ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv)
        have q0 : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        have q1 : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        have cy_inv : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (C p.1 0 p.2 1)⁻¹) (s, θ) :=
          (q1.contDiffAt.comp (s, θ) hc).inv (show (0 : ℝ) < C s 0 θ 1 from (hreg s hs 0 h0I θ hθ).2.2.1).ne'
        refine hdv.add ?_
        rw [contDiffAt_piLp]; intro i; fin_cases i
        · exact ((((q0.contDiffAt.comp (s, θ) hdc).mul (q1.contDiffAt.comp (s, θ) hv)).add
            ((q1.contDiffAt.comp (s, θ) hdc).mul (q0.contDiffAt.comp (s, θ) hv))).neg.mul
            cy_inv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => by
              show _ = -(deriv (C p.1 0) p.2 0 * V p.1 0 p.2 1 +
                deriv (C p.1 0) p.2 1 * V p.1 0 p.2 0) / C p.1 0 p.2 1
              rw [div_eq_mul_inv]; rfl)
        · exact ((((q0.contDiffAt.comp (s, θ) hdc).mul (q0.contDiffAt.comp (s, θ) hv)).sub
            ((q1.contDiffAt.comp (s, θ) hdc).mul (q1.contDiffAt.comp (s, θ) hv))).mul
            cy_inv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => by
              show _ = (deriv (C p.1 0) p.2 0 * V p.1 0 p.2 0 -
                deriv (C p.1 0) p.2 1 * V p.1 0 p.2 1) / C p.1 0 p.2 1
              rw [div_eq_mul_inv]; rfl)
      have hr0 : 0 < ε / 2 := half_pos hε0
      have hrI : ∀ s ∈ Icc (-(ε / 2)) (ε / 2), s ∈ Ioo (-ε) ε :=
        fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hIsub : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1) :=
        fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hKs_c : ContinuousOn (fun p : ℝ × ℝ => deriv (fun s => Kvec s p.2) p.1)
          (Icc (-(ε / 2)) (ε / 2) ×ˢ Icc 0 (2 * Real.pi)) := fun p hp => by
        have hc := hK_cd p.1 (hrI p.1 hp.1) p.2 (hIsub p.2 hp.2)
        have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => deriv (fun s => Kvec s q.2) q.1) p :=
          ((hc.fderiv_right (m := ∞) (by simp)).clm_apply
            (contDiffAt_const (c := ((1 : ℝ), (0 : ℝ))))).congr_of_eventuallyEq
            (by filter_upwards [ev_diff hc] with q hq
                exact ((DifferentiableAt.hasFDerivAt hq).comp_hasDerivAt q.1
                  ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv)
        exact hd.continuousAt.continuousWithinAt
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hKs_c
      have hy_inv_c : ContinuousOn (fun p : ℝ × ℝ => (C p.1 0 p.2 1) ^ (-2 : ℤ))
          (Icc (-(ε / 2)) (ε / 2) ×ˢ Icc 0 (2 * Real.pi)) := fun p hp => by
        have emb : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((q.1, (0 : ℝ)), q.2)) :=
          (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
        have cy := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp
          ((hreg p.1 (hrI p.1 hp.1) 0 h0I p.2 (hIsub p.2 hp.2)).1.comp p
            emb.contDiffAt).continuousAt))
        have hy_ne : C p.1 0 p.2 1 ≠ 0 :=
          (show (0 : ℝ) < C p.1 0 p.2 1 from (hreg p.1 (hrI p.1 hp.1) 0 h0I p.2 (hIsub p.2 hp.2)).2.2.1).ne'
        exact ((cy.pow 2).inv₀ (pow_ne_zero 2 hy_ne)).continuousWithinAt.congr
          (fun q _ => by simp [zpow_neg]) (by simp [zpow_neg])
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hy_inv_c
      have hM0 : 0 ≤ M := le_trans (norm_nonneg _)
        (hM (0, 0) ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, two_pi_pos.le⟩⟩)
      have hB0 : 0 ≤ B := le_trans (norm_nonneg _)
        (hB (0, 0) ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, two_pi_pos.le⟩⟩)
      have hEv0 : Ev 0 = 0 := by
        dsimp only [Ev]
        rw [intervalIntegral.integral_congr fun θ hθ => by
          have hθ' : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by rwa [Set.uIcc_of_le two_pi_pos.le] at hθ
          change h2Inner (C 0 0 θ) (Kvec 0 θ) (Kvec 0 θ) = 0
          rw [hK0 θ hθ']; simp [h2Inner], intervalIntegral.integral_zero]
      have hEv_bd : ∀ s ∈ Icc (-(ε / 2)) (ε / 2),
          0 ≤ Ev s ∧ Ev s ≤ (2 * Real.pi * B * M ^ 2) * s ^ 2 := fun s hs => by
        have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
            0 ≤ h2Inner (C s 0 θ) (Kvec s θ) (Kvec s θ) ∧
            h2Inner (C s 0 θ) (Kvec s θ) (Kvec s θ) ≤ (B * M ^ 2) * s ^ 2 := fun θ hθ => by
          have hnn : 0 ≤ h2Inner (C s 0 θ) (Kvec s θ) (Kvec s θ) :=
            div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (sq_nonneg _)
          refine ⟨hnn, ?_⟩
          have hseg : ∀ x ∈ segment ℝ (0 : ℝ) s, x ∈ Icc (-(ε / 2)) (ε / 2) := fun x hx =>
            (convex_Icc (-(ε / 2)) (ε / 2)).segment_subset ⟨by linarith [hr0], by linarith [hr0]⟩ hs hx
          have hKnorm : ‖Kvec s θ - Kvec 0 θ‖ ≤ M * ‖s - 0‖ :=
            Convex.norm_image_sub_le_of_norm_deriv_le
              (fun x hx => ((hK_cd x (hrI x (hseg x hx)) θ (hIsub θ hθ)).comp x
                (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp))
              (fun x hx => hM (x, θ) ⟨hseg x hx, hθ⟩)
              (convex_segment (0 : ℝ) s) (left_mem_segment ℝ 0 s) (right_mem_segment ℝ 0 s)
          rw [hK0 θ hθ, sub_zero, sub_zero, Real.norm_eq_abs] at hKnorm
          have hsq_K : Kvec s θ 0 ^ 2 + Kvec s θ 1 ^ 2 ≤ (M * |s|) ^ 2 := by
            have hn2 : Kvec s θ 0 ^ 2 + Kvec s θ 1 ^ 2 = ‖Kvec s θ‖ ^ 2 := by
              rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
                Fin.sum_univ_two]; simp
            rw [hn2]
            exact pow_le_pow_left₀ (norm_nonneg _) hKnorm 2
          have hy_b : ((C s 0 θ 1) ^ 2)⁻¹ ≤ B := by
            have := hB (s, θ) ⟨hs, hθ⟩
            rw [Real.norm_of_nonneg (by positivity)] at this
            simpa [zpow_neg] using this
          calc h2Inner (C s 0 θ) (Kvec s θ) (Kvec s θ)
              = (Kvec s θ 0 ^ 2 + Kvec s θ 1 ^ 2) * ((C s 0 θ 1) ^ 2)⁻¹ := by
                dsimp [h2Inner]; rw [div_eq_mul_inv]; ring
            _ ≤ (M * |s|) ^ 2 * B := mul_le_mul hsq_K hy_b (by positivity) (by positivity)
            _ = (B * M ^ 2) * s ^ 2 := by rw [mul_pow, sq_abs]; ring
        have hint : IntervalIntegrable (fun θ => h2Inner (C s 0 θ) (Kvec s θ) (Kvec s θ))
            volume 0 (2 * Real.pi) := by
          refine ContinuousOn.intervalIntegrable_of_Icc two_pi_pos.le fun θ hθ => ?_
          have emb : ContDiff ℝ ∞ (fun u : ℝ => ((s, (0 : ℝ)), u)) :=
            (contDiff_const.prodMk contDiff_const).prodMk contDiff_id
          have hk := ((hK_cd s (hrI s hs) θ (hIsub θ hθ)).comp θ
            (contDiff_const.prodMk contDiff_id).contDiffAt).continuousAt
          have cy := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp
            ((hreg s (hrI s hs) 0 h0I θ (hIsub θ hθ)).1.comp θ emb.contDiffAt).continuousAt
          have k0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp hk
          have k1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp hk
          have hy_ne : C s 0 θ 1 ≠ 0 :=
            (show (0 : ℝ) < C s 0 θ 1 from (hreg s (hrI s hs) 0 h0I θ (hIsub θ hθ)).2.2.1).ne'
          exact (((k0.mul k0).add (k1.mul k1)).div (cy.pow 2) (pow_ne_zero 2 hy_ne)).continuousWithinAt
        constructor
        · exact intervalIntegral.integral_nonneg two_pi_pos.le fun θ hθ => (hpt θ hθ).1
        · calc Ev s ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (B * M ^ 2) * s ^ 2 :=
                intervalIntegral.integral_mono_on two_pi_pos.le hint intervalIntegrable_const
                  fun θ hθ => (hpt θ hθ).2
            _ = (2 * Real.pi * B * M ^ 2) * s ^ 2 := by simp; ring
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm' (a := fun s : ℝ => (2 * Real.pi * B * M ^ 2) * |s|) ?_ ?_
      · filter_upwards [Filter.mem_inf_of_left (Icc_mem_nhds (neg_lt_zero.mpr hr0) hr0)] with s hs
        rw [hEv0, sub_zero, zero_add, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_inv, abs_of_nonneg (hEv_bd s hs).1]
        by_cases hs0 : s = 0
        · subst hs0; simp
        · have habs : 0 < |s| := abs_pos.mpr hs0
          calc |s|⁻¹ * Ev s ≤ |s|⁻¹ * ((2 * Real.pi * B * M ^ 2) * |s| ^ 2) := by
                rw [sq_abs]
                exact mul_le_mul_of_nonneg_left (hEv_bd s hs).2 (inv_nonneg.mpr habs.le)
            _ = (2 * Real.pi * B * M ^ 2) * |s| := by field_simp [habs.ne']
      · have hcf : Continuous (fun s : ℝ => (2 * Real.pi * B * M ^ 2) * |s|) :=
          continuous_const.mul continuous_abs
        have htc : Filter.Tendsto (fun s : ℝ => (2 * Real.pi * B * M ^ 2) * |s|) (𝓝 0) (𝓝 0) := by
          simpa using hcf.tendsto 0
        exact htc.mono_left inf_le_left
    rw [hE_split.deriv_eq]
    simpa using ((hEb_d.add hEv_d).const_mul (1 / (2 * Real.pi))).deriv

/-- Vertical rotation variation field `JU` (on `T_1 HypSurf`) and `JT` (on `T HypSurf`). -/
noncomputable def jacU (θ : ℝ) : TangentSpace (𝓡 3) (sigmaU 0 θ) :=
  mfderiv 𝓘(ℝ) (𝓡 3) (fun s => sigmaU s θ) 0 (1 : ℝ)

noncomputable def jacT (θ : ℝ) : TangentSpace (𝓡 2).tangent (sigmaT 0 θ) :=
  mfderiv 𝓘(ℝ) (𝓡 2).tangent (fun s => sigmaT s θ) 0 (1 : ℝ)

lemma jacT_eq_val_jacU (θ : ℝ) :
    jacT θ = mfderiv (𝓡 3) (𝓡 2).tangent (Subtype.val : UTB → _) (sigmaU 0 θ) (jacU θ) := by
  dsimp [jacT, jacU]
  have hs : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (fun s => sigmaU s θ) :=
    show ContMDiff 𝓘(ℝ) (𝓡 3) ∞ ((fun p : ℝ × ℝ => sigmaU p.1 p.2) ∘ fun s => (s, θ)) from
      sigmaU_contMDiff.comp ((contDiff_id.prodMk contDiff_const).contMDiff)
  exact DFunLike.congr_fun
    (mfderiv_comp (0 : ℝ) ((unitVal_contMDiff (sigmaU 0 θ)).mdifferentiableAt (by simp))
      ((hs 0).mdifferentiableAt (by simp))) (1 : ℝ)

lemma jacT_eq_tmkE (θ : ℝ) :
    jacT θ = (sigmaT_eq 0 θ).symm ▸
      mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (utPair (sigmaCoord 0 θ))
        (0, (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.exp (omega0 * θ), 0]) := by
  have hfn : (fun s => sigmaT s θ) = tmkE ∘ fun s => utPair (sigmaCoord s θ) :=
    funext fun s => sigmaT_eq s θ
  have hd : HasDerivAt (fun s => utPair (sigmaCoord s θ))
      (0, (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.exp (omega0 * θ), 0]) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (utPair (sigmaCoord s θ)).1) 0 0 :=
      hasDerivAt_const (0 : ℝ) ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, Real.exp (omega0 * θ)])
    have h2 : HasDerivAt (fun s : ℝ => (![Real.exp (omega0 * θ) * Real.sin s,
        Real.exp (omega0 * θ) * Real.cos s] : Fin 2 → ℝ))
        ![Real.exp (omega0 * θ), 0] 0 :=
      hasDerivAt_pi.mpr fun i => by
        fin_cases i
        · simpa using (Real.hasDerivAt_sin 0).const_mul (Real.exp (omega0 * θ))
        · simpa using (Real.hasDerivAt_cos 0).const_mul (Real.exp (omega0 * θ))
    exact h1.prodMk
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt 0 h2)
  have hcomp := DFunLike.congr_fun
    (mfderiv_comp (0 : ℝ)
      ((tmkE_contMDiffAt (a := utPair (sigmaCoord 0 θ))
        (show (0 : ℝ) < Real.exp _ from Real.exp_pos _)).mdifferentiableAt (by simp))
      hd.hasFDerivAt.hasMFDerivAt.mdifferentiableAt) (1 : ℝ)
  change _ = mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (utPair (sigmaCoord 0 θ)) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E 2 × E 2) (fun s => utPair (sigmaCoord s θ)) 0 (1 : ℝ)) at hcomp
  rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv] at hcomp
  have h1 : mfderiv 𝓘(ℝ) (𝓡 2).tangent (tmkE ∘ fun s => utPair (sigmaCoord s θ)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (utPair (sigmaCoord 0 θ))
        (0, (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.exp (omega0 * θ), 0]) := by
    refine hcomp.trans ?_; congr 1; exact one_smul ℝ _
  dsimp [jacT]
  have hgen : ∀ (f g : ℝ → TangentBundle (𝓡 2) HypSurf) (h : f = g) (h0 : f 0 = g 0)
      (w : TangentSpace (𝓡 2).tangent (g 0)),
      mfderiv 𝓘(ℝ) (𝓡 2).tangent g 0 (1 : ℝ) = w →
      mfderiv 𝓘(ℝ) (𝓡 2).tangent f 0 (1 : ℝ) = h0.symm ▸ w := by
    rintro _ _ rfl _ _ hw; exact hw
  exact hgen _ _ hfn (sigmaT_eq 0 θ) _ h1

/-- `jacT` lies in the Hessian kernel of `loopEnergy hypSasaki` at `sigmaT 0`! -/
lemma comm_mixed_deriv (F : ℝ → ℝ → ℝ) (θ : ℝ)
    (hF : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) (0, θ)) :
    deriv (fun s => deriv (F s) θ) 0 = deriv (fun u => deriv (fun s => F s u) 0) θ := by
  let G : ℝ × ℝ → ℝ := fun p => F p.1 p.2
  have hf'd : DifferentiableAt ℝ (fderiv ℝ G) (0, θ) :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hd1 : HasDerivAt (fun s : ℝ => deriv (F s) θ)
      (fderiv ℝ (fderiv ℝ G) (0, θ) (1, 0) (0, 1)) 0 := by
    have h0 : HasDerivAt (fun s : ℝ => fderiv ℝ G (s, θ) (0, 1))
        (fderiv ℝ (fderiv ℝ G) (0, θ) (1, 0) (0, 1)) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hf'd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) θ)))
    refine h0.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun s : ℝ => (s, θ)) 0 :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hc.preimage_mem_nhds (ev_diff hF)] with s hs
    exact ((DifferentiableAt.hasFDerivAt hs).comp_hasDerivAt θ
      ((hasDerivAt_const θ s).prodMk (hasDerivAt_id θ))).deriv
  have hd2 : HasDerivAt (fun u : ℝ => deriv (fun s => F s u) 0)
      (fderiv ℝ (fderiv ℝ G) (0, θ) (0, 1) (1, 0)) θ := by
    have h0 : HasDerivAt (fun u : ℝ => fderiv ℝ G (0, u) (1, 0))
        (fderiv ℝ (fderiv ℝ G) (0, θ) (0, 1) (1, 0)) θ :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt θ
        (hf'd.hasFDerivAt.comp_hasDerivAt θ
          ((hasDerivAt_const θ (0 : ℝ)).prodMk (hasDerivAt_id θ)))
    refine h0.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun u : ℝ => ((0 : ℝ), u)) θ :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hc.preimage_mem_nhds (ev_diff hF)] with u hu
    exact ((DifferentiableAt.hasFDerivAt hu).comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) u))).deriv
  rw [hd1.deriv, hd2.deriv]
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  exact hF.isSymmSndFDerivAt h2 ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))

lemma sasaki_leib2 {ε : ℝ} (hε0 : 0 < ε) (yF aF bF : ℝ → ℝ → ℝ → ℝ)
    (hy_cd : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => yF p.1.1 p.1.2 p.2) ((s, t), θ))
    (hy_pos : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      0 < yF s t θ)
    (hab : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => aF p.1.1 p.1.2 p.2) ((s, t), θ) ∧
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => bF p.1.1 p.1.2 p.2) ((s, t), θ)) :
    let Q : ℝ → ℝ → ℝ := fun s t =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (aF s t θ ^ 2 + bF s t θ ^ 2) / (yF s t θ) ^ 2
    let Qt : ℝ → ℝ → ℝ := fun s θ =>
      let a := aF s 0 θ; let b := bF s 0 θ; let y := yF s 0 θ
      let at_ := deriv (fun t => aF s t θ) 0
      let bt_ := deriv (fun t => bF s t θ) 0
      let yt_ := deriv (fun t => yF s t θ) 0
      ((2 * a * at_ + 2 * b * bt_) * y ^ 2 - (a ^ 2 + b ^ 2) * (2 * y * yt_)) / y ^ 4
    (∀ s ∈ Ioo (-ε / 2) (ε / 2),
      HasDerivAt (fun t => Q s t) (∫ θ in (0 : ℝ)..(2 * Real.pi), Qt s θ) 0) ∧
    HasDerivAt (fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi), Qt s θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun s => Qt s θ) 0) 0 := by
  intro Q Qt
  have two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h0I : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε0, hε0⟩
  have hIsub : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1) :=
    fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hrI : ∀ u ∈ Icc (-(ε / 2)) (ε / 2), u ∈ Ioo (-ε) ε :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hdt_cd : ∀ (G : ℝ → ℝ → ℝ → ℝ),
      (∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
        ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2) ((s, t), θ)) →
      ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
        ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => deriv (fun u => G p.1.1 u p.2) p.1.2)
          ((s, t), θ) := by
    intro G hG s hs t ht θ hθ
    have hc := hG s hs t ht θ hθ
    refine ((hc.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := (((0 : ℝ), (1 : ℝ)), (0 : ℝ))))).congr_of_eventuallyEq ?_
    filter_upwards [ev_diff hc] with p hp
    exact ((DifferentiableAt.hasFDerivAt hp).comp_hasDerivAt p.1.2
      (((hasDerivAt_const p.1.2 p.1.1).prodMk (hasDerivAt_id p.1.2)).prodMk
        (hasDerivAt_const p.1.2 p.2))).deriv
  let Qt3 : ℝ → ℝ → ℝ → ℝ := fun s t θ =>
    let a := aF s t θ; let b := bF s t θ; let y := yF s t θ
    let at_ := deriv (fun u => aF s u θ) t
    let bt_ := deriv (fun u => bF s u θ) t
    let yt_ := deriv (fun u => yF s u θ) t
    ((2 * a * at_ + 2 * b * bt_) * y ^ 2 - (a ^ 2 + b ^ 2) * (2 * y * yt_)) / y ^ 4
  have hQt3_cd : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => Qt3 p.1.1 p.1.2 p.2) ((s, t), θ) := by
    intro s hs t ht θ hθ
    have ca := (hab s hs t ht θ hθ).1; have cb := (hab s hs t ht θ hθ).2
    have cy := hy_cd s hs t ht θ hθ
    have cat := hdt_cd aF (fun s hs t ht θ hθ => (hab s hs t ht θ hθ).1) s hs t ht θ hθ
    have cbt := hdt_cd bF (fun s hs t ht θ hθ => (hab s hs t ht θ hθ).2) s hs t ht θ hθ
    have cyt := hdt_cd yF hy_cd s hs t ht θ hθ
    exact (((((contDiffAt_const.mul ca).mul cat).add
      ((contDiffAt_const.mul cb).mul cbt)).mul (cy.pow 2)).sub
      (((ca.pow 2).add (cb.pow 2)).mul ((contDiffAt_const.mul cy).mul cyt))).div
      (cy.pow 4) (pow_ne_zero 4 (hy_pos s hs t ht θ hθ).ne')
  have hr0 : 0 < ε / 2 := half_pos hε0
  refine ⟨?_, ?_⟩
  · intro s hs
    have hs' : s ∈ Ioo (-ε) ε := ⟨by linarith [hs.1, hε0], by linarith [hs.2, hε0]⟩
    have hQt_c : ContinuousOn (fun p : ℝ × ℝ => Qt3 s p.1 p.2)
        (Icc (-(ε / 2)) (ε / 2) ×ˢ Set.uIcc 0 (2 * Real.pi)) := fun p hp => by
      rw [Set.uIcc_of_le two_pi_pos.le] at hp
      have hc1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Qt3 s q.1 q.2) p :=
        (hQt3_cd s hs' p.1 (hrI p.1 hp.1) p.2 (hIsub p.2 hp.2)).comp p
          ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffAt
      exact hc1.continuousAt.continuousWithinAt
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hQt_c
    have hF_c : ∀ t ∈ Icc (-(ε / 2)) (ε / 2), ContinuousOn
        (fun θ => (aF s t θ ^ 2 + bF s t θ ^ 2) / (yF s t θ) ^ 2)
        (Set.uIcc 0 (2 * Real.pi)) := fun t ht θ hθ => by
      rw [Set.uIcc_of_le two_pi_pos.le] at hθ
      have emb : ContDiff ℝ ∞ (fun u : ℝ => ((s, t), u)) :=
        (contDiff_const.prodMk contDiff_const).prodMk contDiff_id
      have ca := ((hab s hs' t (hrI t ht) θ (hIsub θ hθ)).1.comp θ emb.contDiffAt).continuousAt
      have cb := ((hab s hs' t (hrI t ht) θ (hIsub θ hθ)).2.comp θ emb.contDiffAt).continuousAt
      have cy := ((hy_cd s hs' t (hrI t ht) θ (hIsub θ hθ)).comp θ emb.contDiffAt).continuousAt
      exact (((ca.pow 2).add (cb.pow 2)).div (cy.pow 2)
        (pow_ne_zero 2 (hy_pos s hs' t (hrI t ht) θ (hIsub θ hθ)).ne')).continuousWithinAt
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t θ => (aF s t θ ^ 2 + bF s t θ ^ 2) / (yF s t θ) ^ 2)
      (F' := fun t θ => Qt3 s t θ) (bound := fun _ => B)
      (Icc_mem_nhds (neg_lt_zero.mpr hr0) hr0)
      (Filter.eventually_of_mem (Icc_mem_nhds (neg_lt_zero.mpr hr0) hr0) fun t ht =>
        ((hF_c t ht).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      ((hF_c 0 ⟨by linarith [hr0], by linarith [hr0]⟩).intervalIntegrable)
      (((hQt_c.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ hθ => (⟨⟨by linarith [hr0], hr0.le⟩, hθ⟩ :
          ((0 : ℝ), θ) ∈ Icc (-(ε / 2)) (ε / 2) ×ˢ Set.uIcc 0 (2 * Real.pi)))).mono
        Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (ae_of_all _ fun θ hθ t ht =>
        hB (t, θ) ⟨ht, Set.uIoc_subset_uIcc hθ⟩)
      intervalIntegrable_const
      (ae_of_all _ fun θ hθ t ht => ?_)).2
    have hθ' := hIsub θ (by
      have := Set.uIoc_subset_uIcc hθ; rwa [Set.uIcc_of_le two_pi_pos.le] at this)
    have ht' := hrI t ht
    have emb : ContDiff ℝ ∞ (fun u : ℝ => ((s, u), θ)) :=
      (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
    have da := (((hab s hs' t ht' θ hθ').1.comp t emb.contDiffAt).differentiableAt
      (by simp)).hasDerivAt
    have db := (((hab s hs' t ht' θ hθ').2.comp t emb.contDiffAt).differentiableAt
      (by simp)).hasDerivAt
    have dy := (((hy_cd s hs' t ht' θ hθ').comp t emb.contDiffAt).differentiableAt
      (by simp)).hasDerivAt
    have hyne : yF s t θ ≠ 0 := (hy_pos s hs' t ht' θ hθ').ne'
    refine (((da.pow 2).add (db.pow 2)).div (dy.pow 2) (pow_ne_zero 2 hyne)).congr_deriv ?_
    have hda : deriv ((fun p : (ℝ × ℝ) × ℝ => aF p.1.1 p.1.2 p.2) ∘ fun u => ((s, u), θ)) t =
        deriv (fun u => aF s u θ) t := rfl
    have hdb : deriv ((fun p : (ℝ × ℝ) × ℝ => bF p.1.1 p.1.2 p.2) ∘ fun u => ((s, u), θ)) t =
        deriv (fun u => bF s u θ) t := rfl
    have hdy : deriv ((fun p : (ℝ × ℝ) × ℝ => yF p.1.1 p.1.2 p.2) ∘ fun u => ((s, u), θ)) t =
        deriv (fun u => yF s u θ) t := rfl
    simp only [Qt3, Pi.pow_apply, Pi.add_apply, Nat.add_one_sub_one, pow_one, hda, hdb, hdy,
      Function.comp_apply]
    field_simp [hyne]; ring
  · have hQt_cd : ∀ s ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
        ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Qt p.1 p.2) (s, θ) := fun s hs θ hθ =>
      (hQt3_cd s hs 0 h0I θ hθ).comp (s, θ)
        ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffAt
    have hQts_c : ContinuousOn (fun p : ℝ × ℝ => deriv (fun s => Qt s p.2) p.1)
        (Icc (-(ε / 2)) (ε / 2) ×ˢ Set.uIcc 0 (2 * Real.pi)) := fun p hp => by
      rw [Set.uIcc_of_le two_pi_pos.le] at hp
      have hc := hQt_cd p.1 (hrI p.1 hp.1) p.2 (hIsub p.2 hp.2)
      have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => deriv (fun s => Qt s q.2) q.1) p :=
        ((hc.fderiv_right (m := ∞) (by simp)).clm_apply
          (contDiffAt_const (c := ((1 : ℝ), (0 : ℝ))))).congr_of_eventuallyEq
          (by filter_upwards [ev_diff hc] with q hq
              exact ((DifferentiableAt.hasFDerivAt hq).comp_hasDerivAt q.1
                ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv)
      exact hd.continuousAt.continuousWithinAt
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hQts_c
    have hQt_c : ∀ s ∈ Icc (-(ε / 2)) (ε / 2),
        ContinuousOn (Qt s) (Set.uIcc 0 (2 * Real.pi)) := fun s hs θ hθ => by
      rw [Set.uIcc_of_le two_pi_pos.le] at hθ
      exact ((hQt_cd s (hrI s hs) θ (hIsub θ hθ)).comp θ
        (contDiff_const.prodMk contDiff_id).contDiffAt).continuousAt.continuousWithinAt
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := Qt) (F' := fun s θ => deriv (fun u => Qt u θ) s) (bound := fun _ => B)
      (Icc_mem_nhds (neg_lt_zero.mpr hr0) hr0)
      (Filter.eventually_of_mem (Icc_mem_nhds (neg_lt_zero.mpr hr0) hr0) fun s hs =>
        ((hQt_c s hs).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      ((hQt_c 0 ⟨by linarith [hr0], by linarith [hr0]⟩).intervalIntegrable)
      (((hQts_c.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ hθ => (⟨⟨by linarith [hr0], hr0.le⟩, hθ⟩ :
          ((0 : ℝ), θ) ∈ Icc (-(ε / 2)) (ε / 2) ×ˢ Set.uIcc 0 (2 * Real.pi)))).mono
        Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (ae_of_all _ fun θ hθ s hs =>
        hB (s, θ) ⟨hs, Set.uIoc_subset_uIcc hθ⟩)
      intervalIntegrable_const
      (ae_of_all _ fun θ hθ s hs => by
        have hθ' := hIsub θ (by
          have := Set.uIoc_subset_uIcc hθ; rwa [Set.uIcc_of_le two_pi_pos.le] at this)
        exact (((hQt_cd s (hrI s hs) θ hθ').comp s
          (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt
          (by simp)).hasDerivAt)).2

lemma sasaki_qbt_int0 {ε : ℝ} (hε0 : 0 < ε) (xF yF : ℝ → ℝ → ℝ → ℝ)
    (hx_cd : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => xF p.1.1 p.1.2 p.2) ((s, t), θ))
    (hy_cd : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => yF p.1.1 p.1.2 p.2) ((s, t), θ))
    (hy_pos : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      0 < yF s t θ)
    (huxy_cd : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => deriv (xF p.1.1 p.1.2) p.2) ((s, t), θ) ∧
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => deriv (yF p.1.1 p.1.2) p.2) ((s, t), θ))
    (hx00 : ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1), xF 0 0 θ = 0)
    (hy00 : ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1), yF 0 0 θ = Real.exp (omega0 * θ))
    (hxs0 : ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1), deriv (fun s => xF s 0 θ) 0 = 0)
    (hys0 : ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1), deriv (fun s => yF s 0 θ) 0 = 0)
    (hy_per : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, yF s t (2 * Real.pi) = lam0 ^ 2 * yF s t 0) :
    let uxF : ℝ → ℝ → ℝ → ℝ := fun s t θ => deriv (xF s t) θ
    let uyF : ℝ → ℝ → ℝ → ℝ := fun s t θ => deriv (yF s t) θ
    let Qbt : ℝ → ℝ → ℝ := fun s θ =>
      ((2 * uxF s 0 θ * deriv (fun t => uxF s t θ) 0 +
        2 * uyF s 0 θ * deriv (fun t => uyF s t θ) 0) * yF s 0 θ ^ 2 -
       (uxF s 0 θ ^ 2 + uyF s 0 θ ^ 2) * (2 * yF s 0 θ * deriv (fun t => yF s t θ) 0)) /
      yF s 0 θ ^ 4
    ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun s => Qbt s θ) 0 = 0 := by
  intro uxF uyF Qbt
  have two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h0I : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε0, hε0⟩
  have hIsub : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1) :=
    fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hsθ_zero : ∀ (F : ℝ → ℝ → ℝ) (θ : ℝ),
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) (0, θ) →
      (∀ᶠ u in 𝓝 θ, deriv (fun s => F s u) 0 = 0) →
      HasDerivAt (fun s => deriv (F s) θ) 0 0 := fun F θ hF hev => by
    have hd : ContDiffAt ℝ ∞ (fun s => deriv (F s) θ) 0 :=
      (((hF.fderiv_right (m := ∞) (by simp)).comp 0
        (contDiff_id.prodMk contDiff_const).contDiffAt).clm_apply
        (contDiffAt_const (c := ((0 : ℝ), (1 : ℝ))))).congr_of_eventuallyEq
        (by have hc : ContinuousAt (fun s : ℝ => (s, θ)) 0 :=
              (continuous_id.prodMk continuous_const).continuousAt
            filter_upwards [hc.preimage_mem_nhds (ev_diff hF)] with s hs
            exact ((DifferentiableAt.hasFDerivAt hs).comp_hasDerivAt θ
              ((hasDerivAt_const θ s).prodMk (hasDerivAt_id θ))).deriv)
    have hh := (hd.differentiableAt (by simp)).hasDerivAt
    have hv : deriv (fun s => deriv (F s) θ) 0 = 0 := by
      have hev' : (fun u => deriv (fun s => F s u) 0) =ᶠ[𝓝 θ] fun _ => (0 : ℝ) := hev
      rw [comm_mixed_deriv F θ hF, hev'.deriv_eq, deriv_const]
    rwa [hv] at hh
  let yst : ℝ → ℝ := fun θ => deriv (fun s => deriv (fun t => yF s t θ) 0) 0
  have htele : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun u => 2 * omega0 * (yst u / Real.exp (omega0 * u)))
        (deriv (fun s => Qbt s θ) 0) θ := by
    intro θ hθ
    have hθ' := hIsub θ hθ
    have hnb_I : Icc (-1 : ℝ) (2 * Real.pi + 1) ∈ 𝓝 θ :=
      Icc_mem_nhds (by linarith [hθ.1]) (by linarith [hθ.2])
    have hy3 := hy_cd 0 h0I 0 h0I θ hθ'
    have hx3 := hx_cd 0 h0I 0 h0I θ hθ'
    let yt : ℝ → ℝ → ℝ := fun s u => deriv (fun t => yF s t u) 0
    have hyt_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => yt p.1 p.2) (0, θ) :=
      (((hy3.fderiv_right (m := ∞) (by simp)).comp (0, θ)
        ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffAt).clm_apply
        (contDiffAt_const (c := (((0 : ℝ), (1 : ℝ)), (0 : ℝ))))).congr_of_eventuallyEq
        (by have hc : ContinuousAt (fun p : ℝ × ℝ => ((p.1, (0 : ℝ)), p.2)) (0, θ) :=
              ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousAt
            filter_upwards [hc.preimage_mem_nhds (ev_diff hy3)] with p hp
            exact ((DifferentiableAt.hasFDerivAt hp).comp_hasDerivAt (0 : ℝ)
              (((hasDerivAt_const (0 : ℝ) p.1).prodMk (hasDerivAt_id (0 : ℝ))).prodMk
                (hasDerivAt_const (0 : ℝ) p.2))).deriv)
    have hyt_θ_eq : ∀ᶠ s in 𝓝 (0 : ℝ), deriv (yt s) θ = deriv (fun t => uyF s t θ) 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds h0I] with s hs
      have hys : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => yF s p.1 p.2) (0, θ) :=
        (hy_cd s hs 0 h0I θ hθ').comp (0, θ)
          ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffAt
      exact (comm_mixed_deriv (fun t u => yF s t u) θ hys).symm
    have hyst_d : HasDerivAt yst (deriv (fun s => deriv (fun t => uyF s t θ) 0) 0) θ := by
      have hc : ContDiffAt ℝ ∞ yst θ :=
        (((hyt_cd.fderiv_right (m := ∞) (by simp)).comp θ
          (contDiff_const.prodMk contDiff_id).contDiffAt).clm_apply
          (contDiffAt_const (c := ((1 : ℝ), (0 : ℝ))))).congr_of_eventuallyEq
          (by have hc : ContinuousAt (fun u : ℝ => ((0 : ℝ), u)) θ :=
                (continuous_const.prodMk continuous_id).continuousAt
              filter_upwards [hc.preimage_mem_nhds (ev_diff hyt_cd)] with u hu
              exact ((DifferentiableAt.hasFDerivAt hu).comp_hasDerivAt (0 : ℝ)
                ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) u))).deriv)
      have hh := (hc.differentiableAt (by simp)).hasDerivAt
      have hv : deriv yst θ = deriv (fun s => deriv (fun t => uyF s t θ) 0) 0 := by
        have heq' : (fun s => deriv (yt s) θ) =ᶠ[𝓝 0]
            fun s => deriv (fun t => uyF s t θ) 0 := hyt_θ_eq
        dsimp only [yst]; rw [← comm_mixed_deriv yt θ hyt_cd, heq'.deriv_eq]
      rwa [hv] at hh
    have emb2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((p.1, (0 : ℝ)), p.2)) :=
      (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
    have hux_s : HasDerivAt (fun s => uxF s 0 θ) 0 0 :=
      hsθ_zero (fun s u => xF s 0 u) θ
        (ContDiffAt.comp (g := fun q : (ℝ × ℝ) × ℝ => xF q.1.1 q.1.2 q.2)
          (f := fun p : ℝ × ℝ => ((p.1, (0 : ℝ)), p.2)) ((0 : ℝ), θ) hx3 emb2.contDiffAt)
        (by filter_upwards [hnb_I] with u hu; exact hxs0 u hu)
    have huy_s : HasDerivAt (fun s => uyF s 0 θ) 0 0 :=
      hsθ_zero (fun s u => yF s 0 u) θ
        (ContDiffAt.comp (g := fun q : (ℝ × ℝ) × ℝ => yF q.1.1 q.1.2 q.2)
          (f := fun p : ℝ × ℝ => ((p.1, (0 : ℝ)), p.2)) ((0 : ℝ), θ) hy3 emb2.contDiffAt)
        (by filter_upwards [hnb_I] with u hu; exact hys0 u hu)
    have hy_s : HasDerivAt (fun s => yF s 0 θ) 0 0 := by
      have hh := ((hy3.comp 0
        ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffAt).differentiableAt
        (by simp)).hasDerivAt
      change HasDerivAt (fun s => yF s 0 θ) (deriv (fun s => yF s 0 θ) 0) 0 at hh
      rwa [hys0 θ hθ'] at hh
    have hdG : ∀ (G : ℝ → ℝ → ℝ → ℝ),
        ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2) ((0, 0), θ) →
        HasDerivAt (fun s => deriv (fun t => G s t θ) 0)
          (deriv (fun s => deriv (fun t => G s t θ) 0) 0) 0 := fun G hG =>
      ((((hG.fderiv_right (m := ∞) (by simp)).comp 0
        ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffAt).clm_apply
        (contDiffAt_const (c := (((0 : ℝ), (1 : ℝ)), (0 : ℝ))))).congr_of_eventuallyEq
        (by have hc : ContinuousAt (fun s : ℝ => ((s, (0 : ℝ)), θ)) 0 :=
              ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt
            filter_upwards [hc.preimage_mem_nhds (ev_diff hG)] with s hs
            exact ((DifferentiableAt.hasFDerivAt hs).comp_hasDerivAt (0 : ℝ)
              (((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))).prodMk
                (hasDerivAt_const (0 : ℝ) θ))).deriv)
        |>.differentiableAt (by simp)).hasDerivAt
    have duxt := hdG uxF (huxy_cd 0 h0I 0 h0I θ hθ').1
    have duyt := hdG uyF (huxy_cd 0 h0I 0 h0I θ hθ').2
    have dyt := hdG yF hy3
    have hux0 : uxF 0 0 θ = 0 := by
      have e : xF 0 0 =ᶠ[𝓝 θ] fun _ => 0 := by filter_upwards [hnb_I] with u hu; exact hx00 u hu
      dsimp [uxF]; rw [e.deriv_eq, deriv_const]
    have hy0_v : yF 0 0 θ = Real.exp (omega0 * θ) := hy00 θ hθ'
    have huy0 : uyF 0 0 θ = omega0 * Real.exp (omega0 * θ) := by
      have e : yF 0 0 =ᶠ[𝓝 θ] fun u => Real.exp (omega0 * u) := by
        filter_upwards [hnb_I] with u hu; exact hy00 u hu
      dsimp [uyF]; rw [e.deriv_eq]
      have hd := (((hasDerivAt_id θ).const_mul omega0).exp).deriv
      rw [mul_one, mul_comm] at hd; exact hd
    have he_ne : Real.exp (omega0 * θ) ≠ 0 := (Real.exp_pos _).ne'
    have hy0_ne : yF 0 0 θ ≠ 0 := by rw [hy0_v]; exact he_ne
    have hQbt_d := ((((((hux_s.const_mul 2).mul duxt).add ((huy_s.const_mul 2).mul duyt)).mul
      (hy_s.pow 2)).sub (((hux_s.pow 2).add (huy_s.pow 2)).mul
      ((hy_s.const_mul 2).mul dyt))).div (hy_s.pow 4) (pow_ne_zero 4 hy0_ne)).deriv
    have hexp_d : HasDerivAt (fun u => Real.exp (omega0 * u))
        (omega0 * Real.exp (omega0 * θ)) θ := by
      simpa [mul_comm] using ((hasDerivAt_id θ).const_mul omega0).exp
    have htele_d := (hyst_d.div hexp_d he_ne).const_mul (2 * omega0)
    have hval_eq : 2 * omega0 *
        ((deriv (fun s => deriv (fun t => uyF s t θ) 0) 0 * Real.exp (omega0 * θ) -
          yst θ * (omega0 * Real.exp (omega0 * θ))) / Real.exp (omega0 * θ) ^ 2) =
        deriv (fun s => Qbt s θ) 0 := by
      refine Eq.trans ?_ hQbt_d.symm
      simp only [Pi.pow_apply, Pi.add_apply, Nat.add_one_sub_one, pow_one, hux0, huy0, hy0_v, yst]
      push_cast; field_simp [he_ne]; ring
    rwa [hval_eq] at htele_d
  have hint_Qbt : IntervalIntegrable (fun θ => deriv (fun s => Qbt s θ) 0)
      volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable_of_Icc two_pi_pos.le fun θ hθ => ?_
    have hθ' := hIsub θ hθ
    have hdt : ∀ (G : ℝ → ℝ → ℝ → ℝ),
        (∀ θ₁ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
          ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2) ((0, 0), θ₁)) →
        ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => deriv (fun t => G p.1 t p.2) 0) (0, θ) := fun G hG => by
      have hc := hG θ hθ'
      refine (((hc.fderiv_right (m := ∞) (by simp)).comp (0, θ)
        ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffAt).clm_apply
        (contDiffAt_const (c := (((0 : ℝ), (1 : ℝ)), (0 : ℝ))))).congr_of_eventuallyEq ?_
      have hcc : ContinuousAt (fun p : ℝ × ℝ => ((p.1, (0 : ℝ)), p.2)) (0, θ) :=
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousAt
      filter_upwards [hcc.preimage_mem_nhds (ev_diff hc)] with p hp
      exact ((DifferentiableAt.hasFDerivAt hp).comp_hasDerivAt (0 : ℝ)
        (((hasDerivAt_const (0 : ℝ) p.1).prodMk (hasDerivAt_id (0 : ℝ))).prodMk
          (hasDerivAt_const (0 : ℝ) p.2))).deriv
    have emb2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((p.1, (0 : ℝ)), p.2)) :=
      (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
    have cux := (huxy_cd 0 h0I 0 h0I θ hθ').1.comp (0, θ) emb2.contDiffAt
    have cuy := (huxy_cd 0 h0I 0 h0I θ hθ').2.comp (0, θ) emb2.contDiffAt
    have cy := (hy_cd 0 h0I 0 h0I θ hθ').comp (0, θ) emb2.contDiffAt
    have cuxt := hdt uxF fun u hu => (huxy_cd 0 h0I 0 h0I u hu).1
    have cuyt := hdt uyF fun u hu => (huxy_cd 0 h0I 0 h0I u hu).2
    have cyt := hdt yF fun u hu => hy_cd 0 h0I 0 h0I u hu
    have hQbt_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Qbt p.1 p.2) (0, θ) :=
      (((((contDiffAt_const.mul cux).mul cuxt).add ((contDiffAt_const.mul cuy).mul cuyt)).mul
        (cy.pow 2)).sub (((cux.pow 2).add (cuy.pow 2)).mul
        ((contDiffAt_const.mul cy).mul cyt))).div (cy.pow 4)
        (pow_ne_zero 4 (hy_pos 0 h0I 0 h0I θ hθ').ne')
    have hds : ContDiffAt ℝ ∞ (fun u => deriv (fun s => Qbt s u) 0) θ :=
      (((hQbt_cd.fderiv_right (m := ∞) (by simp)).comp θ
        (contDiff_const.prodMk contDiff_id).contDiffAt).clm_apply
        (contDiffAt_const (c := ((1 : ℝ), (0 : ℝ))))).congr_of_eventuallyEq
        (by have hc : ContinuousAt (fun u : ℝ => ((0 : ℝ), u)) θ :=
              (continuous_const.prodMk continuous_id).continuousAt
            filter_upwards [hc.preimage_mem_nhds (ev_diff hQbt_cd)] with u hu
            exact ((DifferentiableAt.hasFDerivAt hu).comp_hasDerivAt (0 : ℝ)
              ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) u))).deriv)
    exact hds.continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ hθ => htele θ (by rwa [Set.uIcc_of_le two_pi_pos.le] at hθ)) hint_Qbt]
  have hyst_per : yst (2 * Real.pi) = lam0 ^ 2 * yst 0 := by
    have hev1 : (fun s => deriv (fun t => yF s t (2 * Real.pi)) 0) =ᶠ[𝓝 0]
        fun s => lam0 ^ 2 * deriv (fun t => yF s t 0) 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds h0I] with s hs
      have hev2 : (fun t => yF s t (2 * Real.pi)) =ᶠ[𝓝 0] fun t => lam0 ^ 2 * yF s t 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds h0I] with t ht; exact hy_per s hs t ht
      rw [hev2.deriv_eq, deriv_const_mul]
      have embt : ContDiff ℝ ∞ (fun t : ℝ => ((s, t), (0 : ℝ))) :=
        (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
      exact (ContDiffAt.comp (g := fun q : (ℝ × ℝ) × ℝ => yF q.1.1 q.1.2 q.2)
        (f := fun t : ℝ => ((s, t), (0 : ℝ))) (0 : ℝ)
        (hy_cd s hs 0 h0I 0 ⟨by norm_num, by positivity⟩) embt.contDiffAt).differentiableAt
        (by simp)
    dsimp [yst]; rw [hev1.deriv_eq, deriv_const_mul]
    have hy0 := hy_cd 0 h0I 0 h0I 0 ⟨by norm_num, by positivity⟩
    have embs : ContDiff ℝ ∞ (fun s : ℝ => ((s, (0 : ℝ)), (0 : ℝ))) :=
      (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
    exact (((ContDiffAt.comp (f := fun s : ℝ => ((s, (0 : ℝ)), (0 : ℝ))) (0 : ℝ)
      (hy0.fderiv_right (m := ∞) (by simp)) embs.contDiffAt).clm_apply
      (contDiffAt_const (c := (((0 : ℝ), (1 : ℝ)), (0 : ℝ))))).congr_of_eventuallyEq
      (by have hc : ContinuousAt (fun s : ℝ => ((s, (0 : ℝ)), (0 : ℝ))) 0 :=
            ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt
          filter_upwards [hc.preimage_mem_nhds (ev_diff hy0)] with s hs
          have hs' : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ => yF q.1.1 q.1.2 q.2)
              ((s, (0 : ℝ)), (0 : ℝ)) := hs
          have hd_emb : HasDerivAt (fun t : ℝ => ((s, t), (0 : ℝ)))
              (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) (0 : ℝ) :=
            ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))).prodMk
              (hasDerivAt_const (0 : ℝ) (0 : ℝ))
          exact (HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
            (f := fun t : ℝ => ((s, t), (0 : ℝ))) hs'.hasFDerivAt hd_emb).deriv)).differentiableAt
        (by simp)
  rw [hyst_per, exp_omega0_two_pi, mul_zero, Real.exp_zero, div_one,
    mul_div_cancel_left₀ _ (by nlinarith [lam0_gt_one]), sub_self]

lemma jacT_inHessianKernel :
    IsInEnergyHessianKernel (𝓡 2).tangent hypSasaki (sigmaT 0) jacT := by
  refine ⟨⟨sigmaT, fun _ => rfl,
    ⟨sigmaT_contMDiff, fun s θ => congrArg Subtype.val (sigmaU_periodic s θ), fun _ => rfl⟩,
    fun _ => rfl⟩, ?_⟩
  intro Γ h0 hΓ hJ
  obtain ⟨ε, C, V, hε0, hreg, h00, hper⟩ := lift_twoParam_sigmaT hΓ
  have h0I : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε0, hε0⟩
  have hIsub : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1) :=
    fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hCV_s : ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      deriv (fun s => C s 0 θ) 0 = 0 ∧
      deriv (fun s => V s 0 θ) 0 =
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.exp (omega0 * θ), 0] := by
    intro θ hθ
    have hCs : HasDerivAt (fun s => C s 0 θ) (deriv (fun s => C s 0 θ) 0) 0 :=
      (((hreg 0 h0I 0 h0I θ hθ).1.comp 0
        ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffAt).differentiableAt
        (by simp)).hasDerivAt
    have hVs : HasDerivAt (fun s => V s 0 θ) (deriv (fun s => V s 0 θ) 0) 0 :=
      (((hreg 0 h0I 0 h0I θ hθ).2.1.comp 0
        ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffAt).differentiableAt
        (by simp)).hasDerivAt
    have hev : (fun s => Γ s 0 θ) =ᶠ[𝓝 0] fun s => tmkE (C s 0 θ, V s 0 θ) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0I] with s hs; exact (hreg s hs 0 h0I θ hθ).2.2.2
    have hC00 : (C 0 0 θ, V 0 0 θ) = utPair (sigmaCoord 0 θ) := by
      rcases h00 θ hθ with ⟨e1, e2⟩
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [e1, e2, utPair, sigmaCoord])
    have hH0 : C 0 0 θ ∈ H2Set := (hreg 0 h0I 0 h0I θ hθ).2.2.1
    have hcomp := DFunLike.congr_fun
      (mfderiv_comp (0 : ℝ)
        ((tmkE_contMDiffAt (a := (C 0 0 θ, V 0 0 θ)) hH0).mdifferentiableAt (by simp))
        ((hCs.prodMk hVs).hasFDerivAt.hasMFDerivAt.mdifferentiableAt)) (1 : ℝ)
    change _ = mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (C 0 0 θ, V 0 0 θ) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E 2 × E 2) (fun x => (C x 0 θ, V x 0 θ)) 0 (1 : ℝ)) at hcomp
    rw [(hCs.prodMk hVs).hasFDerivAt.hasMFDerivAt.mfderiv] at hcomp
    have hmf_eq : (show E 2 × E 2 from
        mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (C 0 0 θ, V 0 0 θ)
          (deriv (fun s => C s 0 θ) 0, deriv (fun s => V s 0 θ) 0)) =
        (show E 2 × E 2 from
        mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (utPair (sigmaCoord 0 θ))
          (0, (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.exp (omega0 * θ), 0])) := by
      have hcast : ∀ {q₁ q₂ : TangentBundle (𝓡 2) HypSurf} (e : q₁ = q₂)
          (v : TangentSpace (𝓡 2).tangent q₁),
          (show E 2 × E 2 from (e ▸ v : TangentSpace (𝓡 2).tangent q₂)) =
            (show E 2 × E 2 from v) := by rintro _ _ rfl _; rfl
      have h1 : (show E 2 × E 2 from mfderiv 𝓘(ℝ) (𝓡 2).tangent (fun s => Γ s 0 θ) 0 (1 : ℝ)) =
          (show E 2 × E 2 from jacT θ) := by rw [← hJ θ]; exact (hcast _ _).symm
      have h2 : (show E 2 × E 2 from jacT θ) =
          (show E 2 × E 2 from mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE
            (utPair (sigmaCoord 0 θ))
            (0, (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.exp (omega0 * θ), 0])) := by
        rw [jacT_eq_tmkE θ]; exact hcast _ _
      have h12 := h1.trans h2
      rw [hev.mfderiv_eq] at h12
      have hc' : (show E 2 × E 2 from
          mfderiv 𝓘(ℝ) (𝓡 2).tangent (tmkE ∘ fun s => (C s 0 θ, V s 0 θ)) 0 (1 : ℝ)) =
          (show E 2 × E 2 from mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (C 0 0 θ, V 0 0 θ)
            (deriv (fun s => C s 0 θ) 0, deriv (fun s => V s 0 θ) 0)) := by
        refine (congrArg (fun v => (v : E 2 × E 2)) hcomp).trans ?_
        congr 2; exact one_smul ℝ _
      exact hc'.symm.trans h12
    have hmf2 : mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (C 0 0 θ, V 0 0 θ)
        (deriv (fun s => C s 0 θ) 0, deriv (fun s => V s 0 θ) 0) =
        mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (C 0 0 θ, V 0 0 θ)
          (0, (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.exp (omega0 * θ), 0]) := by
      rw [hC00] at hmf_eq ⊢; exact hmf_eq
    have hp : dprojInv (C 0 0 θ) (mfderiv (𝓡 2).tangent (𝓡 2) TotalSpace.proj
        (tmkE (C 0 0 θ, V 0 0 θ)) (mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (C 0 0 θ, V 0 0 θ)
          (deriv (fun s => C s 0 θ) 0, deriv (fun s => V s 0 θ) 0))) =
        dprojInv (C 0 0 θ) (mfderiv (𝓡 2).tangent (𝓡 2) TotalSpace.proj
          (tmkE (C 0 0 θ, V 0 0 θ)) (mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (C 0 0 θ, V 0 0 θ)
            (0, (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.exp (omega0 * θ), 0]))) :=
      congrArg (fun ξ => dprojInv (C 0 0 θ)
        (mfderiv (𝓡 2).tangent (𝓡 2) TotalSpace.proj (tmkE (C 0 0 θ, V 0 0 θ)) ξ)) hmf2
    rw [proj_mfderiv_tmkE hH0, proj_mfderiv_tmkE hH0,
      dprojInv_dproj hH0, dprojInv_dproj hH0] at hp
    have hk : dprojInv (C 0 0 θ) (hypK (tmkE (C 0 0 θ, V 0 0 θ))
        (mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (C 0 0 θ, V 0 0 θ)
          (deriv (fun s => C s 0 θ) 0, deriv (fun s => V s 0 θ) 0))) =
        dprojInv (C 0 0 θ) (hypK (tmkE (C 0 0 θ, V 0 0 θ))
          (mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (C 0 0 θ, V 0 0 θ)
            (0, (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.exp (omega0 * θ), 0]))) :=
      congrArg (fun ξ => dprojInv (C 0 0 θ) (hypK (tmkE (C 0 0 θ, V 0 0 θ)) ξ)) hmf2
    rw [hypK_mfderiv_tmkE hH0, hypK_mfderiv_tmkE hH0,
      dprojInv_dproj hH0, dprojInv_dproj hH0, hp] at hk
    exact ⟨hp, add_right_cancel hk⟩
  let xF : ℝ → ℝ → ℝ → ℝ := fun s t θ => C s t θ 0
  let yF : ℝ → ℝ → ℝ → ℝ := fun s t θ => C s t θ 1
  let Kvec : ℝ → ℝ → ℝ → E 2 := fun s t θ =>
    deriv (V s t) θ + h2Chris (C s t θ) (deriv (C s t) θ) (V s t θ)
  let k0F : ℝ → ℝ → ℝ → ℝ := fun s t θ => Kvec s t θ 0
  let k1F : ℝ → ℝ → ℝ → ℝ := fun s t θ => Kvec s t θ 1
  have hK_cd : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => k0F p.1.1 p.1.2 p.2) ((s, t), θ) ∧
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => k1F p.1.1 p.1.2 p.2) ((s, t), θ) := by
    intro s hs t ht θ hθ
    rcases hreg s hs t ht θ hθ with ⟨hc, hv, hH, _⟩
    have hdc : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => deriv (C p.1.1 p.1.2) p.2) ((s, t), θ) :=
      ((hc.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (((0 : ℝ), (0 : ℝ)), (1 : ℝ))))).congr_of_eventuallyEq
        (by filter_upwards [(ev_diff hc)] with p hp
            exact ((DifferentiableAt.hasFDerivAt hp).comp_hasDerivAt p.2
              ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv)
    have hdv : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => deriv (V p.1.1 p.1.2) p.2) ((s, t), θ) :=
      ((hv.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (((0 : ℝ), (0 : ℝ)), (1 : ℝ))))).congr_of_eventuallyEq
        (by filter_upwards [(ev_diff hv)] with p hp
            exact ((DifferentiableAt.hasFDerivAt hp).comp_hasDerivAt p.2
              ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv)
    have p0 : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have p1 : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hy_ne : C s t θ 1 ≠ 0 := (show 0 < C s t θ 1 from (hreg s hs t ht θ hθ).2.2.1).ne'
    let pt := ((s, t), θ)
    have cy_inv : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => (C p.1.1 p.1.2 p.2 1)⁻¹) pt :=
      (p1.contDiffAt.comp pt hc).inv hy_ne
    have c0 : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => k0F p.1.1 p.1.2 p.2) pt :=
      ((p0.contDiffAt.comp pt hdv).add
        ((((p0.contDiffAt.comp pt hdc).mul (p1.contDiffAt.comp pt hv)).add
          ((p1.contDiffAt.comp pt hdc).mul (p0.contDiffAt.comp pt hv))).neg.mul cy_inv)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => by
          show deriv (V p.1.1 p.1.2) p.2 0 +
            (-(deriv (C p.1.1 p.1.2) p.2 0 * V p.1.1 p.1.2 p.2 1 +
               deriv (C p.1.1 p.1.2) p.2 1 * V p.1.1 p.1.2 p.2 0) / C p.1.1 p.1.2 p.2 1) = _
          rw [div_eq_mul_inv]; rfl)
    have c1 : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => k1F p.1.1 p.1.2 p.2) pt :=
      ((p1.contDiffAt.comp pt hdv).add
        ((((p0.contDiffAt.comp pt hdc).mul (p0.contDiffAt.comp pt hv)).sub
          ((p1.contDiffAt.comp pt hdc).mul (p1.contDiffAt.comp pt hv))).mul cy_inv)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => by
          show deriv (V p.1.1 p.1.2) p.2 1 +
            ((deriv (C p.1.1 p.1.2) p.2 0 * V p.1.1 p.1.2 p.2 0 -
              deriv (C p.1.1 p.1.2) p.2 1 * V p.1.1 p.1.2 p.2 1) / C p.1.1 p.1.2 p.2 1) = _
          rw [div_eq_mul_inv]; rfl)
    exact ⟨c0, c1⟩
  have hy_cd : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => yF p.1.1 p.1.2 p.2) ((s, t), θ) :=
    fun s hs t ht θ hθ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := ∞)).contDiffAt.comp _
        (hreg s hs t ht θ hθ).1
  have hy_pos : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      0 < yF s t θ := fun s hs t ht θ hθ => (hreg s hs t ht θ hθ).2.2.1
  let uxF : ℝ → ℝ → ℝ → ℝ := fun s t θ => deriv (C s t) θ 0
  let uyF : ℝ → ℝ → ℝ → ℝ := fun s t θ => deriv (C s t) θ 1
  have huxy_cd : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => uxF p.1.1 p.1.2 p.2) ((s, t), θ) ∧
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => uyF p.1.1 p.1.2 p.2) ((s, t), θ) := by
    intro s hs t ht θ hθ
    have hc := (hreg s hs t ht θ hθ).1
    have hdc : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => deriv (C p.1.1 p.1.2) p.2) ((s, t), θ) :=
      ((hc.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := (((0 : ℝ), (0 : ℝ)), (1 : ℝ))))).congr_of_eventuallyEq
        (by filter_upwards [ev_diff hc] with p hp
            exact ((DifferentiableAt.hasFDerivAt hp).comp_hasDerivAt p.2
              ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv)
    exact ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp _ hdc,
           (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp _ hdc⟩
  obtain ⟨hQb1, hQb2⟩ := sasaki_leib2 hε0 yF uxF uyF hy_cd hy_pos huxy_cd
  obtain ⟨hQv1, hQv2⟩ := sasaki_leib2 hε0 yF k0F k1F hy_cd hy_pos hK_cd
  set Qb : ℝ → ℝ → ℝ := fun s t =>
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (uxF s t θ ^ 2 + uyF s t θ ^ 2) / (yF s t θ) ^ 2
  set Qv : ℝ → ℝ → ℝ := fun s t =>
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (k0F s t θ ^ 2 + k1F s t θ ^ 2) / (yF s t θ) ^ 2
  have hE_eq : ∀ s ∈ Ioo (-ε / 2) (ε / 2), ∀ t ∈ Ioo (-ε / 2) (ε / 2),
      loopEnergy (𝓡 2).tangent hypSasaki (Γ s t) = (1 / (2 * Real.pi)) * (Qb s t + Qv s t) := by
    intro s hs t ht
    have hs' : s ∈ Ioo (-ε) ε := ⟨by linarith [hs.1, hε0], by linarith [hs.2, hε0]⟩
    have ht' : t ∈ Ioo (-ε) ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 : loopEnergy (𝓡 2).tangent hypSasaki (Γ s t) =
        loopEnergy (𝓡 2).tangent hypSasaki (fun θ => tmkE (C s t θ, V s t θ)) := by
      dsimp [loopEnergy]; congr 1
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le two_pi_pos.le] at hθ
      have hev : Γ s t =ᶠ[𝓝 θ] fun u => tmkE (C s t u, V s t u) := by
        filter_upwards [Icc_mem_nhds (by linarith [hθ.1] : -1 < θ)
          (by linarith [hθ.2] : θ < 2 * Real.pi + 1)] with u hu
        exact (hreg s hs' t ht' u hu).2.2.2
      have hv : loopVel (𝓡 2).tangent (Γ s t) θ =
          loopVel (𝓡 2).tangent (fun u => tmkE (C s t u, V s t u)) θ := by
        dsimp [loopVel]; rw [hev.mfderiv_eq]; rfl
      have hp := hev.self_of_nhds; revert hv; rw [hp]; intro hv; rw [hv]
    have hCs : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ContDiffAt ℝ ∞ (C s t) θ := fun θ hθ =>
      (hreg s hs' t ht' θ (hIsub θ hθ)).1.comp θ
        ((contDiff_const.prodMk contDiff_const).prodMk contDiff_id).contDiffAt
    have hVs : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ContDiffAt ℝ ∞ (V s t) θ := fun θ hθ =>
      (hreg s hs' t ht' θ (hIsub θ hθ)).2.1.comp θ
        ((contDiff_const.prodMk contDiff_const).prodMk contDiff_id).contDiffAt
    rw [h1, sasaki_energy_in_lift hCs hVs (fun θ hθ => (hreg s hs' t ht' θ (hIsub θ hθ)).2.2.1)]
    congr 1
    have hcb : IntervalIntegrable (fun θ => (uxF s t θ ^ 2 + uyF s t θ ^ 2) / (yF s t θ) ^ 2)
        volume 0 (2 * Real.pi) :=
      ContinuousOn.intervalIntegrable_of_Icc two_pi_pos.le fun θ hθ => by
        have emb : Continuous (fun u : ℝ => ((s, t), u)) :=
          (continuous_const.prodMk continuous_const).prodMk continuous_id
        have c0 := (huxy_cd s hs' t ht' θ (hIsub θ hθ)).1.continuousAt.comp emb.continuousAt
        have c1 := (huxy_cd s hs' t ht' θ (hIsub θ hθ)).2.continuousAt.comp emb.continuousAt
        have cy := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp (hCs θ hθ).continuousAt)
        exact (((c0.pow 2).add (c1.pow 2)).div (cy.pow 2)
          (pow_ne_zero 2 (show 0 < yF s t θ from (hreg s hs' t ht' θ (hIsub θ hθ)).2.2.1).ne')).continuousWithinAt
    have hcv : IntervalIntegrable (fun θ => (k0F s t θ ^ 2 + k1F s t θ ^ 2) / (yF s t θ) ^ 2)
        volume 0 (2 * Real.pi) :=
      ContinuousOn.intervalIntegrable_of_Icc two_pi_pos.le fun θ hθ => by
        have emb : Continuous (fun u : ℝ => ((s, t), u)) :=
          (continuous_const.prodMk continuous_const).prodMk continuous_id
        have c0 := (hK_cd s hs' t ht' θ (hIsub θ hθ)).1.continuousAt.comp emb.continuousAt
        have c1 := (hK_cd s hs' t ht' θ (hIsub θ hθ)).2.continuousAt.comp emb.continuousAt
        have cy := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp (hCs θ hθ).continuousAt)
        exact (((c0.pow 2).add (c1.pow 2)).div (cy.pow 2)
          (pow_ne_zero 2 (show 0 < yF s t θ from (hreg s hs' t ht' θ (hIsub θ hθ)).2.2.1).ne')).continuousWithinAt
    rw [← intervalIntegral.integral_add hcb hcv]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le two_pi_pos.le] at hθ
    have dC := ((hCs θ hθ).differentiableAt (by simp)).hasDerivAt
    have e0 : deriv (C s t) θ 0 = uxF s t θ :=
      rfl
    have e1 : deriv (C s t) θ 1 = uyF s t θ :=
      rfl
    simp [h2Inner, e0, e1, k0F, k1F, Kvec, yF, sq]
  set Qvt : ℝ → ℝ → ℝ := fun s θ =>
    ((2 * k0F s 0 θ * deriv (fun t => k0F s t θ) 0 +
      2 * k1F s 0 θ * deriv (fun t => k1F s t θ) 0) * yF s 0 θ ^ 2 -
     (k0F s 0 θ ^ 2 + k1F s 0 θ ^ 2) * (2 * yF s 0 θ * deriv (fun t => yF s t θ) 0)) /
    yF s 0 θ ^ 4
  have hQvt_s0 : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), deriv (fun s => Qvt s θ) 0 = 0 := by
    intro θ hθ
    have hθ' := hIsub θ hθ
    have hK0 : ∀ i : Fin 2, Kvec 0 0 θ i = 0 := fun i => by
      have eC : C 0 0 =ᶠ[𝓝 θ] fun u => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, Real.exp (omega0 * u)] := by
        filter_upwards [Icc_mem_nhds (by linarith [hθ.1] : -1 < θ) (by linarith [hθ.2] : θ < 2 * Real.pi + 1)] with u hu
        exact (h00 u hu).1
      have eV : V 0 0 =ᶠ[𝓝 θ] fun u => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, Real.exp (omega0 * u)] := by
        filter_upwards [Icc_mem_nhds (by linarith [hθ.1] : -1 < θ) (by linarith [hθ.2] : θ < 2 * Real.pi + 1)] with u hu
        exact (h00 u hu).2
      have hder : deriv (fun u : ℝ =>
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm (![0, Real.exp (omega0 * u)] : Fin 2 → ℝ)) θ =
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, omega0 * Real.exp (omega0 * θ)] := by
        have hp : HasDerivAt (fun u : ℝ => (![0, Real.exp (omega0 * u)] : Fin 2 → ℝ))
            ![0, omega0 * Real.exp (omega0 * θ)] θ :=
          hasDerivAt_pi.mpr fun j => by
            fin_cases j; exact hasDerivAt_const θ 0
            simpa [mul_comm] using ((hasDerivAt_id θ).const_mul omega0).exp
        exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt θ hp).deriv
      have he : Real.exp (omega0 * θ) ≠ 0 := (Real.exp_pos _).ne'
      dsimp [Kvec]; rw [eV.deriv_eq, eC.deriv_eq, hder, eC.self_of_nhds, eV.self_of_nhds]
      fin_cases i <;> (dsimp [h2Chris]; field_simp [he]; ring)
    have hcomm : ∀ (F : ℝ → ℝ → ℝ),
        ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) (0, θ) →
        deriv (fun s => deriv (F s) θ) 0 = deriv (fun u => deriv (fun s => F s u) 0) θ :=
      fun F hF => comm_mixed_deriv F θ hF
    have emb2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((p.1, (0 : ℝ)), p.2)) :=
      (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
    have hC2 := (hreg 0 h0I 0 h0I θ hθ').1.comp (0, θ) emb2.contDiffAt
    have hV2 := (hreg 0 h0I 0 h0I θ hθ').2.1.comp (0, θ) emb2.contDiffAt
    have p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
    have p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
    have hcoord_d : ∀ (G : ℝ → E 2) (u : ℝ) (i : Fin 2), DifferentiableAt ℝ G u →
        deriv G u i = deriv (fun r => G r i) u := fun G u i hG =>
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u hG.hasDerivAt).deriv).symm
    have hnb_I : Icc (-1 : ℝ) (2 * Real.pi + 1) ∈ 𝓝 θ :=
      Icc_mem_nhds (by linarith [hθ.1]) (by linarith [hθ.2])
    have hCs0 : ∀ i : Fin 2, HasDerivAt (fun s => C s 0 θ i) 0 0 := fun i => by
      have hd : DifferentiableAt ℝ (fun s => C s 0 θ) 0 :=
        (hC2.comp 0 (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
      have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt
      have hv : (EuclideanSpace.proj (𝕜 := ℝ) i) (deriv (fun s => C s 0 θ) 0) = 0 := by
        rw [(hCV_s θ hθ').1]; rfl
      rwa [hv] at h
    have hC_sθ0 : ∀ i : Fin 2, HasDerivAt (fun s => deriv (C s 0) θ i) 0 0 := fun i => by
      have hFi := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (0, θ) hC2
      have hdiff : DifferentiableAt ℝ (fun s => deriv (fun u => C s 0 u i) θ) 0 := by
        have h1 : ContDiffAt ℝ ∞ (fun s => fderiv ℝ (fun p : ℝ × ℝ => C p.1 0 p.2 i) (s, θ) (0, 1)) 0 :=
          ((hFi.fderiv_right (m := ∞) (by simp)).comp 0 (contDiff_id.prodMk contDiff_const).contDiffAt).clm_apply contDiffAt_const
        exact (h1.congr_of_eventuallyEq (by
          have hcc : ContinuousAt (fun s : ℝ => (s, θ)) 0 :=
            (continuous_id.prodMk continuous_const).continuousAt
          filter_upwards [hcc.preimage_mem_nhds (ev_diff hFi)] with s hs
          exact ((DifferentiableAt.hasFDerivAt hs).comp_hasDerivAt θ
            ((hasDerivAt_const θ s).prodMk (hasDerivAt_id θ))).deriv)).differentiableAt (by simp)
      have hval : deriv (fun s => deriv (fun u => C s 0 u i) θ) 0 = 0 := by
        rw [hcomm (fun s u => C s 0 u i) hFi]
        have hev : (fun u => deriv (fun s => C s 0 u i) 0) =ᶠ[𝓝 θ] fun _ => 0 := by
          filter_upwards [hnb_I] with u hu
          have hd := ((hreg 0 h0I 0 h0I u hu).1.comp 0
            ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
          rw [← hcoord_d (fun s => C s 0 u) 0 i hd, (hCV_s u hu).1]; rfl
        rw [hev.deriv_eq, deriv_const]
      have hd1 := hdiff.hasDerivAt; rw [hval] at hd1
      refine hd1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds h0I] with s hs
      exact hcoord_d (C s 0) θ i (((hreg s hs 0 h0I θ hθ').1.comp θ
        ((contDiff_const.prodMk contDiff_const).prodMk contDiff_id).contDiffAt).differentiableAt (by simp))
    have hVs0_0 : HasDerivAt (fun s => V s 0 θ 0) (Real.exp (omega0 * θ)) 0 := by
      have hd : DifferentiableAt ℝ (fun s => V s 0 θ) 0 :=
        (hV2.comp 0 (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
      have h := p0.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt
      have h' := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt
      have hv : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (deriv (fun s => V s 0 θ) 0) =
          Real.exp (omega0 * θ) := by rw [(hCV_s θ hθ').2]; rfl
      rw [hv] at h'; exact h'
    have hVs0_1 : HasDerivAt (fun s => V s 0 θ 1) 0 0 := by
      have hd : DifferentiableAt ℝ (fun s => V s 0 θ) 0 :=
        (hV2.comp 0 (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
      have h' := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt
      have hv : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (deriv (fun s => V s 0 θ) 0) = 0 := by
        rw [(hCV_s θ hθ').2]; rfl
      rw [hv] at h'; exact h'
    have hV_sθ : ∀ (i : Fin 2) (val : ℝ),
        HasDerivAt (fun u => ((WithLp.equiv 2 (Fin 2 → ℝ)).symm
          (![Real.exp (omega0 * u), 0] : Fin 2 → ℝ) : E 2) i) val θ →
        HasDerivAt (fun s => deriv (V s 0) θ i) val 0 := fun i val htarget => by
      have hFi := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (0, θ) hV2
      have hdiff : DifferentiableAt ℝ (fun s => deriv (fun u => V s 0 u i) θ) 0 := by
        have h1 : ContDiffAt ℝ ∞ (fun s => fderiv ℝ (fun p : ℝ × ℝ => V p.1 0 p.2 i) (s, θ) (0, 1)) 0 :=
          ((hFi.fderiv_right (m := ∞) (by simp)).comp 0 (contDiff_id.prodMk contDiff_const).contDiffAt).clm_apply contDiffAt_const
        exact (h1.congr_of_eventuallyEq (by
          have hcc : ContinuousAt (fun s : ℝ => (s, θ)) 0 :=
            (continuous_id.prodMk continuous_const).continuousAt
          filter_upwards [hcc.preimage_mem_nhds (ev_diff hFi)] with s hs
          exact ((DifferentiableAt.hasFDerivAt hs).comp_hasDerivAt θ
            ((hasDerivAt_const θ s).prodMk (hasDerivAt_id θ))).deriv)).differentiableAt (by simp)
      have hval : deriv (fun s => deriv (fun u => V s 0 u i) θ) 0 = val := by
        rw [hcomm (fun s u => V s 0 u i) hFi]
        have hev : (fun u => deriv (fun s => V s 0 u i) 0) =ᶠ[𝓝 θ]
            fun u => ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (![Real.exp (omega0 * u), 0] : Fin 2 → ℝ) : E 2) i := by
          filter_upwards [hnb_I] with u hu
          have hd := ((hreg 0 h0I 0 h0I u hu).2.1.comp 0
            ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
          rw [← hcoord_d (fun s => V s 0 u) 0 i hd, (hCV_s u hu).2]
        rw [hev.deriv_eq, htarget.deriv]
      have hd1 := hdiff.hasDerivAt; rw [hval] at hd1
      refine hd1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds h0I] with s hs
      exact hcoord_d (V s 0) θ i (((hreg s hs 0 h0I θ hθ').2.1.comp θ
        ((contDiff_const.prodMk contDiff_const).prodMk contDiff_id).contDiffAt).differentiableAt (by simp))
    have hV_sθ0 : HasDerivAt (fun s => deriv (V s 0) θ 0) (omega0 * Real.exp (omega0 * θ)) 0 :=
      hV_sθ 0 _ (by simpa [mul_comm] using ((hasDerivAt_id θ).const_mul omega0).exp)
    have hV_sθ1 : HasDerivAt (fun s => deriv (V s 0) θ 1) 0 0 :=
      hV_sθ 1 _ (hasDerivAt_const θ 0)
    have hC0_val : C 0 0 θ 0 = 0 ∧ C 0 0 θ 1 = Real.exp (omega0 * θ) :=
      ⟨congrArg (fun w : E 2 => w 0) (h00 θ hθ').1, congrArg (fun w : E 2 => w 1) (h00 θ hθ').1⟩
    have hV0_val : V 0 0 θ 0 = 0 ∧ V 0 0 θ 1 = Real.exp (omega0 * θ) :=
      ⟨congrArg (fun w : E 2 => w 0) (h00 θ hθ').2, congrArg (fun w : E 2 => w 1) (h00 θ hθ').2⟩
    have hdC0_val : deriv (C 0 0) θ 0 = 0 ∧ deriv (C 0 0) θ 1 = omega0 * Real.exp (omega0 * θ) := by
      have eC : C 0 0 =ᶠ[𝓝 θ] fun u => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, Real.exp (omega0 * u)] := by
        filter_upwards [hnb_I] with u hu; exact (h00 u hu).1
      have hp : HasDerivAt (fun u : ℝ => (![0, Real.exp (omega0 * u)] : Fin 2 → ℝ))
          ![0, omega0 * Real.exp (omega0 * θ)] θ :=
        hasDerivAt_pi.mpr fun j => by
          fin_cases j; exact hasDerivAt_const θ 0
          simpa [mul_comm] using ((hasDerivAt_id θ).const_mul omega0).exp
      have hd : deriv (fun u => (WithLp.equiv 2 (Fin 2 → ℝ)).symm
          (![0, Real.exp (omega0 * u)] : Fin 2 → ℝ)) θ =
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, omega0 * Real.exp (omega0 * θ)] :=
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
          θ hp).deriv
      rw [eC.deriv_eq, hd]; exact ⟨rfl, rfl⟩
    have he_ne : Real.exp (omega0 * θ) ≠ 0 := (Real.exp_pos _).ne'
    have hy0_ne : C 0 0 θ 1 ≠ 0 := by rw [hC0_val.2]; exact he_ne
    have hk0_s : HasDerivAt (fun s => k0F s 0 θ) 0 0 := by
      have hh := hV_sθ0.add (((((hC_sθ0 0).mul hVs0_1).add ((hC_sθ0 1).mul hVs0_0)).neg).div
        (hCs0 1) hy0_ne)
      refine hh.congr_deriv ?_
      rw [hC0_val.2, hV0_val.1, hV0_val.2, hdC0_val.1, hdC0_val.2]
      field_simp [he_ne]; ring
    have hk1_s : HasDerivAt (fun s => k1F s 0 θ) 0 0 := by
      have hh := hV_sθ1.add ((((hC_sθ0 0).mul hVs0_0).sub ((hC_sθ0 1).mul hVs0_1)).div
        (hCs0 1) hy0_ne)
      refine hh.congr_deriv ?_
      rw [hC0_val.2, hV0_val.1, hV0_val.2, hdC0_val.1, hdC0_val.2]
      field_simp [he_ne]; ring
    have hdkt : ∀ (G : ℝ → ℝ → ℝ → ℝ),
        ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2) ((0, 0), θ) →
        DifferentiableAt ℝ (fun s => deriv (fun t => G s t θ) 0) 0 := fun G hG => by
      have h1 : ContDiffAt ℝ ∞
          (fun s => fderiv ℝ (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2) ((s, 0), θ) ((0, 1), 0)) 0 :=
        ((hG.fderiv_right (m := ∞) (by simp)).comp 0
          ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffAt).clm_apply contDiffAt_const
      exact (h1.congr_of_eventuallyEq (by
        have hcc : ContinuousAt (fun s : ℝ => ((s, (0 : ℝ)), θ)) 0 :=
          ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt
        filter_upwards [hcc.preimage_mem_nhds (ev_diff hG)] with s hs
        exact ((DifferentiableAt.hasFDerivAt hs).comp_hasDerivAt (0 : ℝ)
          (((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))).prodMk
            (hasDerivAt_const (0 : ℝ) θ))).deriv)).differentiableAt (by simp)
    have dk0t := (hdkt k0F (hK_cd 0 h0I 0 h0I θ hθ').1).hasDerivAt
    have dk1t := (hdkt k1F (hK_cd 0 h0I 0 h0I θ hθ').2).hasDerivAt
    have dyt := (hdkt yF (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := ∞)).contDiffAt.comp _
      (hreg 0 h0I 0 h0I θ hθ').1)).hasDerivAt
    have hk0_z : k0F 0 0 θ = 0 := hK0 0
    have hk1_z : k1F 0 0 θ = 0 := hK0 1
    have hnum := ((((hk0_s.const_mul 2).mul dk0t).add ((hk1_s.const_mul 2).mul dk1t)).mul
      ((hCs0 1).pow 2)).sub (((hk0_s.pow 2).add (hk1_s.pow 2)).mul
      (((hCs0 1).const_mul 2).mul dyt))
    have htot := hnum.div ((hCs0 1).pow 4) (pow_ne_zero 4 hy0_ne)
    refine htot.deriv.trans ?_
    simp only [Pi.pow_apply, Pi.add_apply, Nat.add_one_sub_one, pow_one, hk0_z, hk1_z]
    push_cast; ring
  set Qbt : ℝ → ℝ → ℝ := fun s θ =>
    ((2 * uxF s 0 θ * deriv (fun t => uxF s t θ) 0 +
      2 * uyF s 0 θ * deriv (fun t => uyF s t θ) 0) * yF s 0 θ ^ 2 -
     (uxF s 0 θ ^ 2 + uyF s 0 θ ^ 2) * (2 * yF s 0 θ * deriv (fun t => yF s t θ) 0)) /
    yF s 0 θ ^ 4
  have hux_eq : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      deriv (xF s t) θ = uxF s t θ ∧ deriv (yF s t) θ = uyF s t θ := fun s hs t ht θ hθ => by
    have hd : DifferentiableAt ℝ (C s t) θ :=
      ((hreg s hs t ht θ hθ).1.comp θ
        ((contDiff_const.prodMk contDiff_const).prodMk contDiff_id).contDiffAt).differentiableAt
        (by simp)
    exact ⟨((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt θ hd.hasDerivAt).deriv,
           ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt θ hd.hasDerivAt).deriv⟩
  have huxy_cd' : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, ∀ θ ∈ Icc (-1 : ℝ) (2 * Real.pi + 1),
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => deriv (xF p.1.1 p.1.2) p.2) ((s, t), θ) ∧
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => deriv (yF p.1.1 p.1.2) p.2) ((s, t), θ) := by
    intro s hs t ht θ hθ
    have hdx : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => deriv (xF p.1.1 p.1.2) p.2) ((s, t), θ) := by
      have hx := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ∞)).contDiffAt.comp _
        (hreg s hs t ht θ hθ).1
      exact ((hx.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := (((0 : ℝ), (0 : ℝ)), (1 : ℝ))))).congr_of_eventuallyEq
        (by filter_upwards [ev_diff hx] with p hp
            exact ((DifferentiableAt.hasFDerivAt hp).comp_hasDerivAt p.2
              ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv)
    have hdy : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => deriv (yF p.1.1 p.1.2) p.2) ((s, t), θ) := by
      have hy := hy_cd s hs t ht θ hθ
      exact ((hy.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := (((0 : ℝ), (0 : ℝ)), (1 : ℝ))))).congr_of_eventuallyEq
        (by filter_upwards [ev_diff hy] with p hp
            exact ((DifferentiableAt.hasFDerivAt hp).comp_hasDerivAt p.2
              ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv)
    exact ⟨hdx, hdy⟩
  have hQbt_eq : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ᶠ s in 𝓝 (0 : ℝ),
      Qbt s θ = ((2 * deriv (xF s 0) θ * deriv (fun t => deriv (xF s t) θ) 0 +
        2 * deriv (yF s 0) θ * deriv (fun t => deriv (yF s t) θ) 0) * yF s 0 θ ^ 2 -
        (deriv (xF s 0) θ ^ 2 + deriv (yF s 0) θ ^ 2) *
          (2 * yF s 0 θ * deriv (fun t => yF s t θ) 0)) / yF s 0 θ ^ 4 := by
    intro θ hθ
    have hθ' := hIsub θ hθ
    filter_upwards [isOpen_Ioo.mem_nhds h0I] with s hs
    have ex : (fun t => deriv (xF s t) θ) =ᶠ[𝓝 0] fun t => uxF s t θ := by
      filter_upwards [isOpen_Ioo.mem_nhds h0I] with t ht; exact (hux_eq s hs t ht θ hθ').1
    have ey : (fun t => deriv (yF s t) θ) =ᶠ[𝓝 0] fun t => uyF s t θ := by
      filter_upwards [isOpen_Ioo.mem_nhds h0I] with t ht; exact (hux_eq s hs t ht θ hθ').2
    dsimp only [Qbt]
    rw [ex.deriv_eq, ey.deriv_eq, (hux_eq s hs 0 h0I θ hθ').1, (hux_eq s hs 0 h0I θ hθ').2]
  have hQbt_int0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun s => Qbt s θ) 0 = 0 := by
    refine (intervalIntegral.integral_congr fun θ hθ =>
      Filter.EventuallyEq.deriv_eq
        (hQbt_eq θ (by rwa [Set.uIcc_of_le two_pi_pos.le] at hθ))).trans ?_
    exact sasaki_qbt_int0 hε0 xF yF
      (fun s hs t ht θ hθ =>
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ∞)).contDiffAt.comp _
          (hreg s hs t ht θ hθ).1)
      hy_cd hy_pos huxy_cd'
      (fun θ hθ => congrArg (fun w : E 2 => w 0) (h00 θ hθ).1)
      (fun θ hθ => congrArg (fun w : E 2 => w 1) (h00 θ hθ).1)
      (fun θ hθ => by
        have hd := ((hreg 0 h0I 0 h0I θ hθ).1.comp 0
          ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffAt).differentiableAt
          (by simp)
        have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt
          0 hd.hasDerivAt).deriv
        change deriv (fun s => xF s 0 θ) 0 = (deriv (fun s => C s 0 θ) 0) 0 at h1
        rw [h1, (hCV_s θ hθ).1]; rfl)
      (fun θ hθ => by
        have hd := ((hreg 0 h0I 0 h0I θ hθ).1.comp 0
          ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffAt).differentiableAt
          (by simp)
        have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt
          0 hd.hasDerivAt).deriv
        change deriv (fun s => yF s 0 θ) 0 = (deriv (fun s => C s 0 θ) 0) 1 at h1
        rw [h1, (hCV_s θ hθ).1]; rfl)
      (fun s hs t ht => congrArg (fun w : E 2 => w 1) (hper s hs t ht).1)
  have h0I2 : (0 : ℝ) ∈ Ioo (-ε / 2) (ε / 2) := ⟨by linarith, by linarith⟩
  have hev_s : (fun s => deriv (fun t => loopEnergy (𝓡 2).tangent hypSasaki (Γ s t)) 0) =ᶠ[𝓝 0]
      fun s => (1 / (2 * Real.pi)) *
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), Qbt s θ) + (∫ θ in (0 : ℝ)..(2 * Real.pi), Qvt s θ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0I2] with s hs
    have hev_t : (fun t => loopEnergy (𝓡 2).tangent hypSasaki (Γ s t)) =ᶠ[𝓝 0]
        fun t => (1 / (2 * Real.pi)) * (Qb s t + Qv s t) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0I2] with t ht; exact hE_eq s hs t ht
    rw [hev_t.deriv_eq]
    exact (((hQb1 s hs).add (hQv1 s hs)).const_mul (1 / (2 * Real.pi))).deriv
  have hQv_int0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun s => Qvt s θ) 0 = 0 := by
    rw [intervalIntegral.integral_congr fun θ hθ =>
      hQvt_s0 θ (by rwa [Set.uIcc_of_le two_pi_pos.le] at hθ),
      intervalIntegral.integral_zero]
  rw [hev_s.deriv_eq]
  have hd1 : HasDerivAt (fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi), Qbt s θ) 0 0 := by
    simpa [hQbt_int0] using hQb2
  have hd2 : HasDerivAt (fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi), Qvt s θ) 0 0 := by
    simpa [hQv_int0] using hQv2
  simpa using ((hd1.add hd2).const_mul (1 / (2 * Real.pi))).deriv

/-- `jacT 0` is NOT a scalar multiple of `loopVel (sigmaT 0) 0`! -/
lemma jacT_not_smul_loopVel :
    ¬ ∃ c : ℝ, ∀ θ : ℝ, jacT θ = c • loopVel (𝓡 2).tangent (sigmaT 0) θ := by
  rintro ⟨c, hc⟩
  have h0 := hc 0
  have hk_eq := congrArg (hypK (sigmaT 0 0)) h0
  rw [map_smul] at hk_eq
  have hvel : loopVel (𝓡 2).tangent (sigmaT 0) 0 = (sigmaT_eq 0 0).symm ▸
      mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (utPair (sigmaCoord 0 0))
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, omega0],
         (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, omega0]) := by
    have hd1 : HasDerivAt (fun θ : ℝ => (![0, Real.exp (omega0 * θ)] : Fin 2 → ℝ)) ![0, omega0] 0 :=
      hasDerivAt_pi.mpr fun i => by
        fin_cases i; exact hasDerivAt_const 0 0
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul omega0).exp
    have hdE := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt 0 hd1
    have hdE' : HasDerivAt
        (fun θ : ℝ => (WithLp.equiv 2 (Fin 2 → ℝ)).symm (![0, Real.exp (omega0 * θ)] : Fin 2 → ℝ))
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, omega0]) 0 := hdE
    have hd : HasDerivAt (fun θ => utPair (sigmaCoord 0 θ))
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, omega0],
         (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, omega0]) 0 :=
      (hdE'.prodMk hdE').congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => by
        apply Prod.ext <;> (ext i; fin_cases i <;> simp [utPair, sigmaCoord]))
    have hcomp := DFunLike.congr_fun
      (mfderiv_comp (0 : ℝ)
        ((tmkE_contMDiffAt (a := utPair (sigmaCoord 0 0))
          (show (0 : ℝ) < Real.exp _ from Real.exp_pos _)).mdifferentiableAt (by simp))
        hd.hasFDerivAt.hasMFDerivAt.mdifferentiableAt) (1 : ℝ)
    have h1 : mfderiv 𝓘(ℝ) (𝓡 2).tangent (tmkE ∘ fun θ => utPair (sigmaCoord 0 θ)) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (utPair (sigmaCoord 0 0))
          ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, omega0],
           (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, omega0]) := by
      refine hcomp.trans ?_
      change mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (utPair (sigmaCoord 0 0))
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, E 2 × E 2) (fun θ => utPair (sigmaCoord 0 θ)) 0 (1 : ℝ)) = _
      rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv]; congr 1; exact one_smul ℝ _
    have hfn : sigmaT 0 = tmkE ∘ fun θ => utPair (sigmaCoord 0 θ) := funext (sigmaT_eq 0)
    dsimp [loopVel]
    have hgen : ∀ (f g : ℝ → TangentBundle (𝓡 2) HypSurf) (h : f = g) (h0 : f 0 = g 0)
        (w : TangentSpace (𝓡 2).tangent (g 0)),
        mfderiv 𝓘(ℝ) (𝓡 2).tangent g 0 (1 : ℝ) = w →
        mfderiv 𝓘(ℝ) (𝓡 2).tangent f 0 (1 : ℝ) = h0.symm ▸ w := by
      rintro _ _ rfl _ _ hw; exact hw
    exact hgen _ _ hfn (sigmaT_eq 0 0) _ h1
  have hH0 : (utPair (sigmaCoord 0 0)).1 ∈ H2Set := by
    show (0 : ℝ) < Real.exp (omega0 * 0); simp
  have hK_jac : hypK (tmkE (utPair (sigmaCoord 0 0)))
      (mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (utPair (sigmaCoord 0 0))
        (0, (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.exp (omega0 * 0), 0])) =
      dproj (utPair (sigmaCoord 0 0)).1 ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]) := by
    rw [hypK_mfderiv_tmkE hH0]; congr 1
    ext i; fin_cases i <;> simp [h2Chris]
  have hK_vel : hypK (tmkE (utPair (sigmaCoord 0 0)))
      (mfderiv 𝓘(ℝ, E 2 × E 2) (𝓡 2).tangent tmkE (utPair (sigmaCoord 0 0))
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, omega0],
         (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, omega0])) = 0 := by
    rw [hypK_mfderiv_tmkE hH0]
    have hz : ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (![0, omega0] : Fin 2 → ℝ) : E 2) +
        h2Chris (utPair (sigmaCoord 0 0)).1 ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, omega0])
          (utPair (sigmaCoord 0 0)).2 = 0 := by
      ext i; fin_cases i <;> simp [h2Chris, utPair, sigmaCoord]
    rw [hz, map_zero]; rfl
  have hJ0 := jacT_eq_tmkE 0
  rw [hJ0, hvel] at hk_eq
  have hsq := sigmaT_eq 0 0
  have hfin : dproj (utPair (sigmaCoord 0 0)).1 ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]) = 0 := by
    rw [← hK_jac]
    have hgen : ∀ (q₁ q₂ : TangentBundle (𝓡 2) HypSurf) (h : q₁ = q₂)
        (v₁ v₂ : TangentSpace (𝓡 2).tangent q₂),
        hypK q₁ (h.symm ▸ v₁) = c • hypK q₁ (h.symm ▸ v₂) →
        hypK q₂ v₁ = c • hypK q₂ v₂ := by rintro _ _ rfl _ _ hh; exact hh
    have := hgen _ _ hsq _ _ hk_eq
    exact this.trans (by rw [hK_vel, smul_zero]; rfl)
  have h10 := congrArg (dprojInv (utPair (sigmaCoord 0 0)).1) hfin
  rw [dprojInv_dproj hH0, map_zero] at h10
  have : (1 : ℝ) = 0 := congrArg (fun w : E 2 => w 0) h10
  norm_num at this

/-- Neither `(T HypSurf, hypSasaki)` nor `(T_1 HypSurf, unitMetric)` is bumpy! -/
theorem not_isBumpy_hypSasaki : ¬ IsBumpyMetric (𝓡 2).tangent hypSasaki := fun h =>
  jacT_not_smul_loopVel (h (sigmaT 0) sigmaT_isClosedGeodesic jacT jacT_inHessianKernel)

lemma loopEnergy_unitMetric_eq (γ : ℝ → UTB) (hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ) :
    loopEnergy (𝓡 3) unitMetric γ =
      loopEnergy (𝓡 2).tangent hypSasaki (fun θ => (γ θ).1) := by
  dsimp [loopEnergy]; congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hvel : loopVel (𝓡 2).tangent (fun u => (γ u).1) θ =
      mfderiv (𝓡 3) (𝓡 2).tangent (Subtype.val : UTB → _) (γ θ) (loopVel (𝓡 3) γ θ) :=
    DFunLike.congr_fun
      (mfderiv_comp θ ((unitVal_contMDiff (γ θ)).mdifferentiableAt (by simp))
        ((hγ θ).mdifferentiableAt (by simp))) (1 : ℝ)
  rw [hvel]; exact unitMetric_isInduced _ _ _

theorem not_isBumpy_unitMetric : ¬ IsBumpyMetric (𝓡 3) unitMetric := by
  intro h
  have hcg : IsClosedGeodesic (𝓡 3) unitMetric (sigmaU 0) := by
    have hsm : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (sigmaU 0) :=
      show ContMDiff 𝓘(ℝ) (𝓡 3) ∞ ((fun p : ℝ × ℝ => sigmaU p.1 p.2) ∘ fun θ => (0, θ)) from
        sigmaU_contMDiff.comp ((contDiff_const.prodMk contDiff_id).contMDiff)
    refine ⟨⟨sigmaU_periodic 0, hsm⟩, ?_, ?_⟩
    · rcases sigmaT_isClosedGeodesic.2.1 with ⟨θ, hnz⟩
      refine ⟨θ, fun h0 => hnz ?_⟩
      have hvel : loopVel (𝓡 2).tangent (sigmaT 0) θ =
          mfderiv (𝓡 3) (𝓡 2).tangent (Subtype.val : UTB → _) (sigmaU 0 θ)
            (loopVel (𝓡 3) (sigmaU 0) θ) :=
        DFunLike.congr_fun
          (mfderiv_comp θ ((unitVal_contMDiff (sigmaU 0 θ)).mdifferentiableAt (by simp))
            ((hsm θ).mdifferentiableAt (by simp))) (1 : ℝ)
      rw [hvel, h0, map_zero]; rfl
    · intro Γ hΓ
      have hΓT : IsSmoothVariation (𝓡 2).tangent (sigmaT 0) (fun s θ => (Γ s θ).1) :=
        ⟨unitVal_contMDiff.comp hΓ.1, fun s θ => congrArg Subtype.val (hΓ.2.1 s θ),
         fun θ => congrArg Subtype.val (hΓ.2.2 θ)⟩
      have heq : (fun s => loopEnergy (𝓡 3) unitMetric (Γ s)) =
          fun s => loopEnergy (𝓡 2).tangent hypSasaki (fun θ => (Γ s θ).1) :=
        funext fun s => loopEnergy_unitMetric_eq (Γ s)
          (hΓ.1.comp ((contDiff_const.prodMk contDiff_id).contMDiff))
      rw [heq]; exact sigmaT_isClosedGeodesic.2.2 _ hΓT
  have hker : IsInEnergyHessianKernel (𝓡 3) unitMetric (sigmaU 0) jacU := by
    refine ⟨⟨sigmaU, fun _ => rfl, ⟨sigmaU_contMDiff, sigmaU_periodic, fun _ => rfl⟩,
      fun _ => rfl⟩, ?_⟩
    intro Γ h0 hΓ hJ
    let ΓT : ℝ → ℝ → ℝ → TangentBundle (𝓡 2) HypSurf := fun s t θ => (Γ s t θ).1
    have h0T : ∀ θ, ΓT 0 0 θ = sigmaT 0 θ := fun θ => congrArg Subtype.val (h0 θ)
    have hΓT : IsSmoothTwoParamVariation (𝓡 2).tangent (sigmaT 0) ΓT :=
      ⟨unitVal_contMDiff.comp hΓ.1, fun s t θ => congrArg Subtype.val (hΓ.2.1 s t θ), h0T⟩
    have hJT : ∀ θ, (h0T θ) ▸ mfderiv 𝓘(ℝ) (𝓡 2).tangent (fun s => ΓT s 0 θ) 0 (1 : ℝ) = jacT θ := by
      intro θ
      have hs : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (fun s => Γ s 0 θ) :=
        hΓ.1.comp (((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contMDiff)
      have hc := DFunLike.congr_fun
        (mfderiv_comp (0 : ℝ) ((unitVal_contMDiff (Γ 0 0 θ)).mdifferentiableAt (by simp))
          ((hs 0).mdifferentiableAt (by simp))) (1 : ℝ)
      rw [jacT_eq_val_jacU θ, ← hJ θ]
      have hc' : mfderiv 𝓘(ℝ) (𝓡 2).tangent (fun s => ΓT s 0 θ) 0 (1 : ℝ) =
          mfderiv (𝓡 3) (𝓡 2).tangent (Subtype.val : UTB → _) (Γ 0 0 θ)
            (mfderiv 𝓘(ℝ) (𝓡 3) (fun s => Γ s 0 θ) 0 (1 : ℝ)) := hc
      rw [hc']
      have hgen : ∀ (x₁ x₂ : UTB) (hx : x₁ = x₂) (ht : x₁.1 = x₂.1)
          (w : TangentSpace (𝓡 3) x₁),
          ht ▸ mfderiv (𝓡 3) (𝓡 2).tangent (Subtype.val : UTB → _) x₁ w =
            mfderiv (𝓡 3) (𝓡 2).tangent (Subtype.val : UTB → _) x₂ (hx ▸ w) := by
        rintro _ _ rfl _ _; rfl
      exact hgen (Γ 0 0 θ) (sigmaU 0 θ) (h0 θ) (h0T θ) _
    have heq : ∀ s t, loopEnergy (𝓡 3) unitMetric (Γ s t) =
        loopEnergy (𝓡 2).tangent hypSasaki (ΓT s t) := fun s t =>
      loopEnergy_unitMetric_eq (Γ s t)
        (hΓ.1.comp (((contDiff_const.prodMk contDiff_const).prodMk contDiff_id).contMDiff))
    simp_rw [heq]; exact jacT_inHessianKernel.2 ΓT h0T hΓT hJT
  obtain ⟨c, hc⟩ := h (sigmaU 0) hcg jacU hker
  apply jacT_not_smul_loopVel
  refine ⟨c, fun θ => ?_⟩
  have hsm : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (sigmaU 0) :=
    sigmaU_contMDiff.comp ((contDiff_const.prodMk contDiff_id).contMDiff)
  have hvel : loopVel (𝓡 2).tangent (sigmaT 0) θ =
      mfderiv (𝓡 3) (𝓡 2).tangent (Subtype.val : UTB → _) (sigmaU 0 θ)
        (loopVel (𝓡 3) (sigmaU 0) θ) :=
    DFunLike.congr_fun
      (mfderiv_comp θ ((unitVal_contMDiff (sigmaU 0 θ)).mdifferentiableAt (by simp))
        ((hsm θ).mdifferentiableAt (by simp))) (1 : ℝ)
  rw [jacT_eq_val_jacU θ, hc θ, map_smul, hvel]; rfl

end Mo144524Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144524.main) := by
  rintro (hTM | hT1M)
  · exact Mo144524Proof.not_isBumpy_hypSasaki
      (hTM 2 Mo144524Proof.HypSurf (by norm_num)
        Mo144524Proof.hypMetric Mo144524Proof.hypConn Mo144524Proof.hypSasaki
        Mo144524Proof.hypConn_isLeviCivita Mo144524Proof.hypMetric_isBumpy
        Mo144524Proof.hypSasaki_isSasaki)
  · exact Mo144524Proof.not_isBumpy_unitMetric
      (@hT1M 2 Mo144524Proof.HypSurf _ _ _ _ _ _ _ (by norm_num)
        Mo144524Proof.hypMetric Mo144524Proof.hypConn Mo144524Proof.hypSasaki
        Mo144524Proof.unitAtlas Mo144524Proof.unitIsManifold
        Mo144524Proof.unitMetric
        Mo144524Proof.hypConn_isLeviCivita Mo144524Proof.hypMetric_isBumpy
        Mo144524Proof.hypSasaki_isSasaki Mo144524Proof.unitAtlas_embedded
        Mo144524Proof.unitMetric_isInduced)
