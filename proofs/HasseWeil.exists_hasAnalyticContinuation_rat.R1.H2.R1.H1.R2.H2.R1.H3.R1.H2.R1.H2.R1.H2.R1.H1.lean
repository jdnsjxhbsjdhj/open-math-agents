import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

-- Credit: @bigdegenenergy

/-!
Constructs an explicit faithful Langlands-Tunnell lift
`ltLift : GL (Fin 2) (ZMod 3) →* GL (Fin 2) ℂ` with entries in `ℤ[√(-2)]`, determinant
`χ_{-3} ∘ det`, traces reducing to `g.trace` modulo `√(-2) - 1`, and proves complex
irreducibility (`∑_{g ∈ G} ‖tr(ι g)‖² = |G|`) for every subgroup `G ≤ GL₂(𝔽₃)` acting
irreducibly on `𝔽₃²` and containing an odd involution.
-/

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1

open Complex Real Matrix
open scoped Classical

abbrev ZW := ℤ × ℤ
abbrev M2ZW := (ZW × ZW) × (ZW × ZW)

def zwAdd (x y : ZW) : ZW := (x.1 + y.1, x.2 + y.2)
def zwSub (x y : ZW) : ZW := (x.1 - y.1, x.2 - y.2)
def zwMul (x y : ZW) : ZW := (x.1 * y.1 - 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def zwRed (x : ZW) : ZMod 3 := ((x.1 + x.2 : ℤ) : ZMod 3)

def m2zwMul (A B : M2ZW) : M2ZW :=
  ((zwAdd (zwMul A.1.1 B.1.1) (zwMul A.1.2 B.2.1),
    zwAdd (zwMul A.1.1 B.1.2) (zwMul A.1.2 B.2.2)),
   (zwAdd (zwMul A.2.1 B.1.1) (zwMul A.2.2 B.2.1),
    zwAdd (zwMul A.2.1 B.1.2) (zwMul A.2.2 B.2.2)))

def m2zwDet (A : M2ZW) : ZW := zwSub (zwMul A.1.1 A.2.2) (zwMul A.1.2 A.2.1)
def m2zwTrace (A : M2ZW) : ZW := zwAdd A.1.1 A.2.2

def m2zwRed (A : M2ZW) : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3) :=
  ((zwRed A.1.1, zwRed A.1.2), (zwRed A.2.1, zwRed A.2.2))

def liftTable (a b c d : ZMod 3) : M2ZW :=
  match a.val, b.val, c.val, d.val with
  | 0, 1, 1, 0 => (((-1, 1), (-2, 0)), ((-1, -1), (1, -1)))
  | 0, 1, 1, 1 => (((0, 0), (1, 0)), ((1, 0), (0, 1)))
  | 0, 1, 1, 2 => (((1, -1), (1, 0)), ((0, 1), (-1, 0)))
  | 0, 1, 2, 0 => (((-1, 1), (-2, 0)), ((0, -1), (1, -1)))
  | 0, 1, 2, 1 => (((1, -1), (1, 0)), ((1, 1), (0, 1)))
  | 0, 1, 2, 2 => (((0, 0), (1, 0)), ((-1, 0), (-1, 0)))
  | 0, 2, 1, 0 => (((1, -1), (2, 0)), ((0, 1), (-1, 1)))
  | 0, 2, 1, 1 => (((0, 0), (-1, 0)), ((1, 0), (1, 0)))
  | 0, 2, 1, 2 => (((-1, 1), (-1, 0)), ((-1, -1), (0, -1)))
  | 0, 2, 2, 0 => (((1, -1), (2, 0)), ((1, 1), (-1, 1)))
  | 0, 2, 2, 1 => (((-1, 1), (-1, 0)), ((0, -1), (1, 0)))
  | 0, 2, 2, 2 => (((0, 0), (-1, 0)), ((-1, 0), (0, -1)))
  | 1, 0, 0, 1 => (((1, 0), (0, 0)), ((0, 0), (1, 0)))
  | 1, 0, 0, 2 => (((1, 0), (0, 0)), ((-1, 1), (-1, 0)))
  | 1, 0, 1, 1 => (((-1, -1), (1, -1)), ((1, 0), (0, 1)))
  | 1, 0, 1, 2 => (((0, 1), (-1, 1)), ((-1, -1), (0, -1)))
  | 1, 0, 2, 1 => (((0, 1), (-1, 1)), ((-1, 0), (-1, -1)))
  | 1, 0, 2, 2 => (((-1, -1), (1, -1)), ((2, 0), (1, 1)))
  | 1, 1, 0, 1 => (((-2, 0), (-1, -1)), ((1, -1), (1, 0)))
  | 1, 1, 0, 2 => (((-2, 0), (-1, -1)), ((1, -1), (2, 0)))
  | 1, 1, 1, 0 => (((1, 0), (1, 0)), ((0, 1), (-1, 1)))
  | 1, 1, 1, 2 => (((1, 0), (0, 1)), ((0, 1), (-1, 0)))
  | 1, 1, 2, 0 => (((1, 0), (1, 0)), ((-1, 0), (0, 0)))
  | 1, 1, 2, 1 => (((1, 0), (0, 1)), ((-1, 0), (-1, -1)))
  | 1, 2, 0, 1 => (((1, 0), (1, 1)), ((-1, 1), (-2, 0)))
  | 1, 2, 0, 2 => (((1, 0), (1, 1)), ((0, 0), (-1, 0)))
  | 1, 2, 1, 0 => (((0, 1), (-1, 0)), ((-1, -1), (1, -1)))
  | 1, 2, 1, 1 => (((-1, -1), (0, -1)), ((1, 0), (1, 0)))
  | 1, 2, 2, 0 => (((0, 1), (-1, 0)), ((-1, 0), (0, 0)))
  | 1, 2, 2, 2 => (((-1, -1), (0, -1)), ((2, 0), (1, 1)))
  | 2, 0, 0, 1 => (((-1, 0), (0, 0)), ((1, -1), (1, 0)))
  | 2, 0, 0, 2 => (((-1, 0), (0, 0)), ((0, 0), (-1, 0)))
  | 2, 0, 1, 1 => (((1, 1), (-1, 1)), ((-2, 0), (-1, -1)))
  | 2, 0, 1, 2 => (((0, -1), (1, -1)), ((1, 0), (1, 1)))
  | 2, 0, 2, 1 => (((0, -1), (1, -1)), ((1, 1), (0, 1)))
  | 2, 0, 2, 2 => (((1, 1), (-1, 1)), ((-1, 0), (0, -1)))
  | 2, 1, 0, 1 => (((-1, 0), (-1, -1)), ((0, 0), (1, 0)))
  | 2, 1, 0, 2 => (((-1, 0), (-1, -1)), ((1, -1), (2, 0)))
  | 2, 1, 1, 0 => (((0, -1), (1, 0)), ((1, 0), (0, 0)))
  | 2, 1, 1, 1 => (((1, 1), (0, 1)), ((-2, 0), (-1, -1)))
  | 2, 1, 2, 0 => (((0, -1), (1, 0)), ((1, 1), (-1, 1)))
  | 2, 1, 2, 2 => (((1, 1), (0, 1)), ((-1, 0), (-1, 0)))
  | 2, 2, 0, 1 => (((2, 0), (1, 1)), ((-1, 1), (-2, 0)))
  | 2, 2, 0, 2 => (((2, 0), (1, 1)), ((-1, 1), (-1, 0)))
  | 2, 2, 1, 0 => (((-1, 0), (-1, 0)), ((1, 0), (0, 0)))
  | 2, 2, 1, 2 => (((-1, 0), (0, -1)), ((1, 0), (1, 1)))
  | 2, 2, 2, 0 => (((-1, 0), (-1, 0)), ((0, -1), (1, -1)))
  | 2, 2, 2, 1 => (((-1, 0), (0, -1)), ((0, -1), (1, 0)))
  | _, _, _, _ => (((1, 0), (0, 0)), ((0, 0), (1, 0)))

private theorem lift_one : liftTable 1 0 0 1 = (((1, 0), (0, 0)), ((0, 0), (1, 0))) := by
  decide +kernel

private theorem lift_det : ∀ a b c d : ZMod 3, a * d - b * c ≠ 0 →
    m2zwDet (liftTable a b c d) = if a * d - b * c = 1 then (1, 0) else (-1, 0) := by
  decide +kernel

private theorem lift_red : ∀ a b c d : ZMod 3, a * d - b * c ≠ 0 →
    m2zwRed (liftTable a b c d) = ((a, b), (c, d)) := by
  decide +kernel

private theorem lift_conj_trace : ∀ a b c d : ZMod 3, a * d - b * c ≠ 0 →
    let det := a * d - b * c
    let t := m2zwTrace (liftTable a b c d)
    m2zwTrace (liftTable (det * d) (det * (-b)) (det * (-c)) (det * a)) = (t.1, -t.2) := by
  decide +kernel

private theorem lift_mul_0 : ∀ b1 c1 d1 a2 b2 c2 d2 : ZMod 3,
    (0 : ZMod 3) * d1 - b1 * c1 ≠ 0 → a2 * d2 - b2 * c2 ≠ 0 →
    liftTable ((0 : ZMod 3) * a2 + b1 * c2) ((0 : ZMod 3) * b2 + b1 * d2)
      (c1 * a2 + d1 * c2) (c1 * b2 + d1 * d2) =
      m2zwMul (liftTable 0 b1 c1 d1) (liftTable a2 b2 c2 d2) := by
  decide +kernel

private theorem lift_mul_1 : ∀ b1 c1 d1 a2 b2 c2 d2 : ZMod 3,
    (1 : ZMod 3) * d1 - b1 * c1 ≠ 0 → a2 * d2 - b2 * c2 ≠ 0 →
    liftTable ((1 : ZMod 3) * a2 + b1 * c2) ((1 : ZMod 3) * b2 + b1 * d2)
      (c1 * a2 + d1 * c2) (c1 * b2 + d1 * d2) =
      m2zwMul (liftTable 1 b1 c1 d1) (liftTable a2 b2 c2 d2) := by
  decide +kernel

private theorem lift_mul_2 : ∀ b1 c1 d1 a2 b2 c2 d2 : ZMod 3,
    (2 : ZMod 3) * d1 - b1 * c1 ≠ 0 → a2 * d2 - b2 * c2 ≠ 0 →
    liftTable ((2 : ZMod 3) * a2 + b1 * c2) ((2 : ZMod 3) * b2 + b1 * d2)
      (c1 * a2 + d1 * c2) (c1 * b2 + d1 * d2) =
      m2zwMul (liftTable 2 b1 c1 d1) (liftTable a2 b2 c2 d2) := by
  decide +kernel

private theorem lift_mul (a1 b1 c1 d1 a2 b2 c2 d2 : ZMod 3)
    (h1 : a1 * d1 - b1 * c1 ≠ 0) (h2 : a2 * d2 - b2 * c2 ≠ 0) :
    liftTable (a1 * a2 + b1 * c2) (a1 * b2 + b1 * d2)
      (c1 * a2 + d1 * c2) (c1 * b2 + d1 * d2) =
      m2zwMul (liftTable a1 b1 c1 d1) (liftTable a2 b2 c2 d2) := by
  fin_cases a1
  · exact lift_mul_0 b1 c1 d1 a2 b2 c2 d2 h1 h2
  · exact lift_mul_1 b1 c1 d1 a2 b2 c2 d2 h1 h2
  · exact lift_mul_2 b1 c1 d1 a2 b2 c2 d2 h1 h2

private theorem odd_inv_eigenspace : ∀ a b c d : ZMod 3,
    a * a + b * c = 1 → a * b + b * d = 0 → c * a + d * c = 0 → c * b + d * d = 1 →
    a * d - b * c = 2 →
    ∃ v0 v1 : ZMod 3, (v0 ≠ 0 ∨ v1 ≠ 0) ∧
      a * v0 + b * v1 = v0 ∧ c * v0 + d * v1 = v1 ∧
      ∀ w0 w1 : ZMod 3, a * w0 + b * w1 = w0 → c * w0 + d * w1 = w1 →
        ∃ k : ZMod 3, w0 = k * v0 ∧ w1 = k * v1 := by
  decide +kernel

noncomputable def wC : ℂ := (Real.sqrt 2 : ℂ) * Complex.I

private lemma wC_sq : wC ^ 2 = (-2 : ℂ) := by
  dsimp only [wC]
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

noncomputable def zwToC (x : ZW) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * wC

private lemma zwToC_add (x y : ZW) : zwToC (zwAdd x y) = zwToC x + zwToC y := by
  simp only [zwToC, zwAdd, Int.cast_add]
  ring

private lemma zwToC_sub (x y : ZW) : zwToC (zwSub x y) = zwToC x - zwToC y := by
  simp only [zwToC, zwSub, Int.cast_sub]
  ring

private lemma zwToC_mul (x y : ZW) : zwToC (zwMul x y) = zwToC x * zwToC y := by
  simp only [zwToC, zwMul, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
  linear_combination -(x.2 : ℂ) * (y.2 : ℂ) * wC_sq

private lemma zwToC_inj : Function.Injective zwToC := by
  intro x y hxy
  have hre := congrArg Complex.re hxy
  have him := congrArg Complex.im hxy
  simp only [zwToC, wC, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.intCast_im,
    Complex.mul_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add] at hre him
  have h1 : x.1 = y.1 := by exact_mod_cast hre
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2r : (x.2 : ℝ) = (y.2 : ℝ) := mul_right_cancel₀ hsqrt him
  have h2 : x.2 = y.2 := by exact_mod_cast h2r
  exact Prod.ext h1 h2

private lemma zwToC_norm_sq (x : ZW) : ‖zwToC x‖ ^ 2 = (x.1 : ℝ) ^ 2 + 2 * (x.2 : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (zwToC x).re = (x.1 : ℝ) := by
    simp [zwToC, wC]
  have him : (zwToC x).im = (x.2 : ℝ) * Real.sqrt 2 := by
    simp [zwToC, wC]
  rw [hre, him]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  linear_combination (x.2 : ℝ) ^ 2 * hsq

private lemma zwToC_mul_conj (x : ZW) :
    zwToC x * zwToC (x.1, -x.2) = ((‖zwToC x‖ ^ 2 : ℝ) : ℂ) := by
  rw [zwToC_norm_sq]
  simp only [zwToC, Int.cast_neg, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_intCast, Complex.ofReal_ofNat]
  linear_combination -(x.2 : ℂ) ^ 2 * wC_sq

noncomputable def m2zwToMat (A : M2ZW) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![zwToC A.1.1, zwToC A.1.2; zwToC A.2.1, zwToC A.2.2]

private lemma m2zwToMat_mul (A B : M2ZW) :
    m2zwToMat (m2zwMul A B) = m2zwToMat A * m2zwToMat B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [m2zwToMat, m2zwMul, Matrix.mul_apply, Fin.sum_univ_two, zwToC_add, zwToC_mul]

private lemma m2zwToMat_det (A : M2ZW) : (m2zwToMat A).det = zwToC (m2zwDet A) := by
  rw [Matrix.det_fin_two]
  simp [m2zwToMat, m2zwDet, zwToC_sub, zwToC_mul]

private lemma m2zwToMat_trace (A : M2ZW) : (m2zwToMat A).trace = zwToC (m2zwTrace A) := by
  rw [Matrix.trace_fin_two]
  simp [m2zwToMat, m2zwTrace, zwToC_add]

private lemma m2zwToMat_inj : Function.Injective m2zwToMat := by
  intro A B hAB
  have h00 := zwToC_inj (by simpa [m2zwToMat] using congr_fun (congr_fun hAB 0) 0)
  have h01 := zwToC_inj (by simpa [m2zwToMat] using congr_fun (congr_fun hAB 0) 1)
  have h10 := zwToC_inj (by simpa [m2zwToMat] using congr_fun (congr_fun hAB 1) 0)
  have h11 := zwToC_inj (by simpa [m2zwToMat] using congr_fun (congr_fun hAB 1) 1)
  exact Prod.ext (Prod.ext h00 h01) (Prod.ext h10 h11)

noncomputable def liftMat (g : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  m2zwToMat (liftTable (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1))

private lemma gl_det_ne_zero (g : GL (Fin 2) (ZMod 3)) :
    g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 ≠ 0 := by
  rw [← Matrix.det_fin_two]
  exact g.det.ne_zero

private lemma liftMat_one : liftMat 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  dsimp only [liftMat]
  change m2zwToMat (liftTable 1 0 0 1) = 1
  rw [lift_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [m2zwToMat, zwToC]

private lemma liftMat_mul (g h : GL (Fin 2) (ZMod 3)) :
    liftMat (g * h) = liftMat g * liftMat h := by
  dsimp only [liftMat]
  rw [← m2zwToMat_mul]
  congr 1
  have h00 : ((g * h).1 0 0) = g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : ((g * h).1 0 1) = g.1 0 0 * h.1 0 1 + g.1 0 1 * h.1 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : ((g * h).1 1 0) = g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : ((g * h).1 1 1) = g.1 1 0 * h.1 0 1 + g.1 1 1 * h.1 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h00, h01, h10, h11]
  exact lift_mul _ _ _ _ _ _ _ _ (gl_det_ne_zero g) (gl_det_ne_zero h)

noncomputable def ltLift : GL (Fin 2) (ZMod 3) →* GL (Fin 2) ℂ where
  toFun g := {
    val := liftMat g
    inv := liftMat g⁻¹
    val_inv := by rw [← liftMat_mul, mul_inv_cancel, liftMat_one]
    inv_val := by rw [← liftMat_mul, inv_mul_cancel, liftMat_one]
  }
  map_one' := Units.ext liftMat_one
  map_mul' g h := Units.ext (liftMat_mul g h)

lemma ltLift_inj : Function.Injective ltLift := by
  intro g h hgh
  have hmat : liftMat g = liftMat h := congrArg Units.val hgh
  have htab : liftTable (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1) =
      liftTable (h.1 0 0) (h.1 0 1) (h.1 1 0) (h.1 1 1) := m2zwToMat_inj hmat
  have hred := congrArg m2zwRed htab
  rw [lift_red _ _ _ _ (gl_det_ne_zero g), lift_red _ _ _ _ (gl_det_ne_zero h)] at hred
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrArg (fun p => p.1.1) hred
  · exact congrArg (fun p => p.1.2) hred
  · exact congrArg (fun p => p.2.1) hred
  · exact congrArg (fun p => p.2.2) hred

lemma ltLift_det (g : GL (Fin 2) (ZMod 3)) :
    let chi3 (d : ℤ) : ℤ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0
    (ltLift g).1.det = (chi3 (ZMod.val g.1.det : ℤ) : ℂ) := by
  intro chi3
  change (liftMat g).det = _
  rw [liftMat, m2zwToMat_det, lift_det _ _ _ _ (gl_det_ne_zero g)]
  have hdet_eq : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = g.1.det := (Matrix.det_fin_two g.1).symm
  rw [hdet_eq]
  have hd_ne : g.1.det ≠ 0 := g.det.ne_zero
  generalize hd : g.1.det = d at hd_ne ⊢
  fin_cases d
  · exact (hd_ne rfl).elim
  · have hv : ZMod.val (1 : ZMod 3) = 1 := rfl
    change zwToC (if (1 : ZMod 3) = 1 then (1, 0) else (-1, 0)) = (chi3 (ZMod.val (1 : ZMod 3) : ℤ) : ℂ)
    rw [hv]
    simp [chi3, zwToC]
  · have hv : ZMod.val (2 : ZMod 3) = 2 := rfl
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    change zwToC (if (2 : ZMod 3) = 1 then (1, 0) else (-1, 0)) = (chi3 (ZMod.val (2 : ZMod 3) : ℤ) : ℂ)
    rw [hv, if_neg h21]
    simp [chi3, zwToC]

lemma ltLift_trace (g : GL (Fin 2) (ZMod 3)) :
    ∃ a b : ℤ, (ltLift g).1.trace = (a : ℂ) + (b : ℂ) * wC ∧
      ((a + b : ℤ) : ZMod 3) = g.1.trace := by
  let A := liftTable (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1)
  let t := m2zwTrace A
  refine ⟨t.1, t.2, ?_, ?_⟩
  · change (liftMat g).trace = zwToC t
    rw [liftMat, m2zwToMat_trace]
  · have hred : m2zwRed A = ((g.1 0 0, g.1 0 1), (g.1 1 0, g.1 1 1)) :=
      lift_red _ _ _ _ (gl_det_ne_zero g)
    have h00 : zwRed A.1.1 = g.1 0 0 := congrArg (fun p => p.1.1) hred
    have h11 : zwRed A.2.2 = g.1 1 1 := congrArg (fun p => p.2.2) hred
    calc ((t.1 + t.2 : ℤ) : ZMod 3)
        = zwRed A.1.1 + zwRed A.2.2 := by
          simp only [t, m2zwTrace, zwAdd, zwRed, Int.cast_add]
          ring
      _ = g.1 0 0 + g.1 1 1 := by rw [h00, h11]
      _ = g.1.trace := (Matrix.trace_fin_two g.1).symm

private lemma inv_entries_zmod3 (g : GL (Fin 2) (ZMod 3)) :
    (g⁻¹.1 0 0) = g.1.det * g.1 1 1 ∧
    (g⁻¹.1 0 1) = g.1.det * (-g.1 0 1) ∧
    (g⁻¹.1 1 0) = g.1.det * (-g.1 1 0) ∧
    (g⁻¹.1 1 1) = g.1.det * g.1 0 0 := by
  have hd_sq : g.1.det * g.1.det = 1 := by
    have hd_ne : g.1.det ≠ 0 := g.det.ne_zero
    generalize hd : g.1.det = d at hd_ne ⊢
    fin_cases d
    · exact (hd_ne rfl).elim
    · decide
    · decide
  let M : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
    !![g.1.det * g.1 1 1, g.1.det * (-g.1 0 1); g.1.det * (-g.1 1 0), g.1.det * g.1 0 0]
  have hprod : g.1 * M = 1 := by
    ext i j
    have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = g.1.det := (Matrix.det_fin_two g.1).symm
    fin_cases i <;> fin_cases j <;>
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne, Fin.zero_eta, Fin.mk_one, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true]
    · linear_combination g.1.det * hdet + hd_sq
    · ring
    · ring
    · linear_combination g.1.det * hdet + hd_sq
  have heq : g⁻¹.1 = M := by
    calc g⁻¹.1 = g⁻¹.1 * 1 := (Matrix.mul_one _).symm
      _ = g⁻¹.1 * (g.1 * M) := by rw [hprod]
      _ = (g⁻¹.1 * g.1) * M := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * M := by
        have hinv : g⁻¹.1 * g.1 = 1 := congrArg Units.val (inv_mul_cancel g)
        rw [hinv]
      _ = M := Matrix.one_mul _
  rw [heq]
  simp [M]

private lemma ltLift_trace_mul_inv (g : GL (Fin 2) (ZMod 3)) :
    (ltLift g).1.trace * (ltLift g⁻¹).1.trace = ((‖(ltLift g).1.trace‖ ^ 2 : ℝ) : ℂ) := by
  let t := m2zwTrace (liftTable (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1))
  have htr_g : (ltLift g).1.trace = zwToC t := by
    change (liftMat g).trace = zwToC t
    rw [liftMat, m2zwToMat_trace]
  obtain ⟨h00, h01, h10, h11⟩ := inv_entries_zmod3 g
  have hdet_eq : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = g.1.det := (Matrix.det_fin_two g.1).symm
  have htr_inv : (ltLift g⁻¹).1.trace = zwToC (t.1, -t.2) := by
    change (liftMat g⁻¹).trace = zwToC (t.1, -t.2)
    rw [liftMat, m2zwToMat_trace, h00, h01, h10, h11, ← hdet_eq]
    congr 1
    exact lift_conj_trace _ _ _ _ (gl_det_ne_zero g)
  rw [htr_g, htr_inv]
  exact zwToC_mul_conj t

private lemma centralizer_noncomm_scalar {M N X : Matrix (Fin 2) (Fin 2) ℂ}
    (hMN : M * N ≠ N * M) (hXM : X * M = M * X) (hXN : X * N = N * X) :
    ∃ α : ℂ, X = α • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hM_ns : M 0 1 ≠ 0 ∨ M 1 0 ≠ 0 ∨ M 0 0 ≠ M 1 1 := by
    by_contra h
    push Not at h
    obtain ⟨h01, h10, h0011⟩ := h
    have hM_sc : M = M 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h01, h10, h0011]
    apply hMN
    rw [hM_sc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have h00 : X 0 0 * M 0 0 + X 0 1 * M 1 0 = M 0 0 * X 0 0 + M 0 1 * X 1 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hXM 0) 0
  have h01 : X 0 0 * M 0 1 + X 0 1 * M 1 1 = M 0 0 * X 0 1 + M 0 1 * X 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hXM 0) 1
  have h10 : X 1 0 * M 0 0 + X 1 1 * M 1 0 = M 1 0 * X 0 0 + M 1 1 * X 1 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hXM 1) 0
  have hspan : ∃ α β : ℂ, X = α • (1 : Matrix (Fin 2) (Fin 2) ℂ) + β • M := by
    rcases hM_ns with hm01 | hm10 | hm0011
    · refine ⟨X 0 0 - (X 0 1 / M 0 1) * M 0 0, X 0 1 / M 0 1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq, Matrix.one_apply_ne, Fin.zero_eta, Fin.mk_one, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true, mul_one, mul_zero, zero_add]
      · ring
      · field_simp [hm01]
      · field_simp [hm01]
        linear_combination -h00
      · field_simp [hm01]
        linear_combination -h01
    · refine ⟨X 0 0 - (X 1 0 / M 1 0) * M 0 0, X 1 0 / M 1 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq, Matrix.one_apply_ne, Fin.zero_eta, Fin.mk_one, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true, mul_one, mul_zero, zero_add]
      · ring
      · field_simp [hm10]
        linear_combination h00
      · field_simp [hm10]
      · field_simp [hm10]
        linear_combination h10
    · by_cases hm01 : M 0 1 = 0
      · by_cases hm10 : M 1 0 = 0
        · have hd_ne : M 0 0 - M 1 1 ≠ 0 := sub_ne_zero.mpr hm0011
          have hx01 : X 0 1 = 0 := by
            have h : X 0 1 * (M 1 1 - M 0 0) = 0 := by
              rw [hm01] at h01
              linear_combination h01
            exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hm0011.symm)
          have hx10 : X 1 0 = 0 := by
            have h : X 1 0 * (M 0 0 - M 1 1) = 0 := by
              rw [hm10] at h10
              linear_combination h10
            exact (mul_eq_zero.mp h).resolve_right hd_ne
          let β : ℂ := (X 0 0 - X 1 1) / (M 0 0 - M 1 1)
          refine ⟨X 0 0 - β * M 0 0, β, ?_⟩
          ext i j
          fin_cases i <;> fin_cases j <;> simp only [β, hm01, hm10, hx01, hx10, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, Matrix.one_apply_ne, Fin.zero_eta,
            Fin.mk_one, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, mul_one, mul_zero,
            add_zero]
          · ring
          · field_simp [hd_ne]
            ring
        · refine ⟨X 0 0 - (X 1 0 / M 1 0) * M 0 0, X 1 0 / M 1 0, ?_⟩
          ext i j
          fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul, Matrix.one_apply_eq, Matrix.one_apply_ne, Fin.zero_eta, Fin.mk_one, ne_eq,
            zero_ne_one, one_ne_zero, not_false_eq_true, mul_one, mul_zero, zero_add]
          · ring
          · field_simp [hm10]
            linear_combination h00
          · field_simp [hm10]
          · field_simp [hm10]
            linear_combination h10
      · refine ⟨X 0 0 - (X 0 1 / M 0 1) * M 0 0, X 0 1 / M 0 1, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply_eq, Matrix.one_apply_ne, Fin.zero_eta, Fin.mk_one, ne_eq, zero_ne_one,
          one_ne_zero, not_false_eq_true, mul_one, mul_zero, zero_add]
        · ring
        · field_simp [hm01]
        · field_simp [hm01]
          linear_combination -h00
        · field_simp [hm01]
          linear_combination -h01
  obtain ⟨α, β, rfl⟩ := hspan
  have hβ : β • (M * N - N * M) = 0 := by
    have h1 : (α • (1 : Matrix (Fin 2) (Fin 2) ℂ) + β • M) * N =
        α • N + β • (M * N) := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
    have h2 : N * (α • (1 : Matrix (Fin 2) (Fin 2) ℂ) + β • M) =
        α • N + β • (N * M) := by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
    rw [h1, h2] at hXN
    rw [smul_sub]
    exact sub_eq_zero.mpr (add_left_cancel hXN)
  have hβ0 : β = 0 := (smul_eq_zero.mp hβ).resolve_right (sub_ne_zero.mpr hMN)
  refine ⟨α, ?_⟩
  rw [hβ0, zero_smul, add_zero]

private lemma irred_odd_nonabelian (G : Subgroup (GL (Fin 2) (ZMod 3)))
    (hirred : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ g ∈ G, ∀ c : ZMod 3, g.1.mulVec v ≠ c • v)
    (hodd : ∃ c ∈ G, c ^ 2 = 1 ∧ c.1.det = 2) :
    ∃ a ∈ G, ∃ b ∈ G, a * b ≠ b * a := by
  by_contra hab
  push Not at hab
  obtain ⟨c, hcG, hc2, hcdet⟩ := hodd
  have hcsq : c.1 * c.1 = 1 := by
    have h := congrArg Units.val hc2
    simpa [sq] using h
  have h00 : c.1 0 0 * c.1 0 0 + c.1 0 1 * c.1 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hcsq 0) 0
  have h01 : c.1 0 0 * c.1 0 1 + c.1 0 1 * c.1 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hcsq 0) 1
  have h10 : c.1 1 0 * c.1 0 0 + c.1 1 1 * c.1 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hcsq 1) 0
  have h11 : c.1 1 0 * c.1 0 1 + c.1 1 1 * c.1 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hcsq 1) 1
  have hdet2 : c.1 0 0 * c.1 1 1 - c.1 0 1 * c.1 1 0 = 2 := by
    rwa [← Matrix.det_fin_two]
  obtain ⟨v0, v1, hv_ne, hv0, hv1, huniq⟩ := odd_inv_eigenspace _ _ _ _ h00 h01 h10 h11 hdet2
  let v : Fin 2 → ZMod 3 := ![v0, v1]
  have hv_nonzero : v ≠ 0 := by
    intro h0
    rcases hv_ne with h | h
    · exact h (congr_fun h0 0)
    · exact h (congr_fun h0 1)
  have hcv : c.1.mulVec v = v := by
    ext i
    fin_cases i
    · simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv0
    · simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv1
  obtain ⟨g, hgG, hgv⟩ := hirred v hv_nonzero
  have hcomm : c.1 * g.1 = g.1 * c.1 := congrArg Units.val (hab c hcG g hgG)
  have hcgv : c.1.mulVec (g.1.mulVec v) = g.1.mulVec v := by
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hcv]
  have hw0 : c.1 0 0 * (g.1.mulVec v 0) + c.1 0 1 * (g.1.mulVec v 1) = g.1.mulVec v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hcgv 0
  have hw1 : c.1 1 0 * (g.1.mulVec v 0) + c.1 1 1 * (g.1.mulVec v 1) = g.1.mulVec v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hcgv 1
  obtain ⟨k, hk0, hk1⟩ := huniq (g.1.mulVec v 0) (g.1.mulVec v 1) hw0 hw1
  apply hgv k
  ext i
  fin_cases i
  · simpa [v] using hk0
  · simpa [v] using hk1

private lemma ltLift_irred_sum_aux (G : Subgroup (GL (Fin 2) (ZMod 3)))
    (S : Finset (GL (Fin 2) (ZMod 3))) (hS : ∀ g, g ∈ S ↔ g ∈ G)
    (hirred : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ g ∈ G, ∀ c : ZMod 3, g.1.mulVec v ≠ c • v)
    (hodd : ∃ c ∈ G, c ^ 2 = 1 ∧ c.1.det = 2) :
    ∑ g ∈ S, ‖(ltLift g).1.trace‖ ^ 2 = (S.card : ℝ) := by
  obtain ⟨a, haG, b, hbG, hab⟩ := irred_odd_nonabelian G hirred hodd
  have hMN : (ltLift a).1 * (ltLift b).1 ≠ (ltLift b).1 * (ltLift a).1 := by
    intro hcomm
    apply hab
    apply ltLift_inj
    apply Units.ext
    simpa [map_mul] using hcomm
  let P : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun X => ∑ g ∈ S, (ltLift g).1 * X * (ltLift g⁻¹).1
  have hP_comm : ∀ h ∈ G, ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      (ltLift h).1 * P X = P X * (ltLift h).1 := by
    intro h hh X
    dsimp only [P]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_bij (fun g _ => h * g) ?_ ?_ ?_ ?_
    · intro g hg
      exact (hS _).mpr (G.mul_mem hh ((hS _).mp hg))
    · intro g1 _ g2 _ h12
      exact mul_left_cancel h12
    · intro g' hg'
      exact ⟨h⁻¹ * g', (hS _).mpr (G.mul_mem (G.inv_mem hh) ((hS _).mp hg')), by simp⟩
    · intro g _
      have hmul : (ltLift (h * g)).1 = (ltLift h).1 * (ltLift g).1 := by
        simp [map_mul]
      have hinv : (ltLift (h * g)⁻¹).1 * (ltLift h).1 = (ltLift g⁻¹).1 := by
        have h1 : (ltLift (h * g)⁻¹ * ltLift h).1 = (ltLift g⁻¹).1 := by
          rw [← map_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        simp only [Units.val_mul] at h1
        exact h1
      rw [hmul, Matrix.mul_assoc, Matrix.mul_assoc, hinv]
      simp only [Matrix.mul_assoc]
  have hP_eq : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      (2 : ℂ) • P X = ((S.card : ℂ) * X.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro X
    obtain ⟨α, hα⟩ := centralizer_noncomm_scalar hMN (hP_comm a haG X).symm (hP_comm b hbG X).symm
    have htr_lhs : (P X).trace = (S.card : ℂ) * X.trace := by
      dsimp only [P]
      rw [Matrix.trace_sum]
      have hterm : ∀ g ∈ S, ((ltLift g).1 * X * (ltLift g⁻¹).1).trace = X.trace := by
        intro g _
        rw [Matrix.trace_mul_cycle]
        have h1 : (ltLift g⁻¹).1 * (ltLift g).1 = 1 := by
          have h := congrArg Units.val (map_mul ltLift g⁻¹ g)
          simp only [Units.val_mul, inv_mul_cancel, map_one, Units.val_one] at h
          exact h.symm
        rw [h1, Matrix.one_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have htr_rhs : (P X).trace = 2 * α := by
      rw [hα, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      simp [smul_eq_mul, mul_comm]
    rw [hα, smul_smul, ← htr_rhs, htr_lhs]
  have hbasis_entry : ∀ (i j : Fin 2) (A B : Matrix (Fin 2) (Fin 2) ℂ),
      (A * Matrix.single i j (1 : ℂ) * B) i j = A i i * B j j := by
    intro i j A B
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single]
  have hsum_ij :
      ∑ i : Fin 2, ∑ j : Fin 2,
        ((2 : ℂ) * ∑ g ∈ S, (ltLift g).1 i i * (ltLift g⁻¹).1 j j) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        ((S.card : ℂ) * (Matrix.single i j (1 : ℂ)).trace) *
          (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h := congr_fun (congr_fun (hP_eq (Matrix.single i j (1 : ℂ))) i) j
    simp only [P, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, hbasis_entry] at h
    exact h
  have hlhs :
      ∑ i : Fin 2, ∑ j : Fin 2,
        ((2 : ℂ) * ∑ g ∈ S, (ltLift g).1 i i * (ltLift g⁻¹).1 j j) =
      (2 : ℂ) * ∑ g ∈ S, (ltLift g).1.trace * (ltLift g⁻¹).1.trace := by
    simp only [← Finset.mul_sum]
    congr 1
    simp only [Fin.sum_univ_two, Matrix.trace_fin_two, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  have hrhs :
      ∑ i : Fin 2, ∑ j : Fin 2,
        ((S.card : ℂ) * (Matrix.single i j (1 : ℂ)).trace) *
          (1 : Matrix (Fin 2) (Fin 2) ℂ) i j =
      (2 : ℂ) * (S.card : ℂ) := by
    simp only [Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.single, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.of_apply,
      ite_true, ite_false, and_self, true_and, false_and, mul_one, mul_zero, add_zero]
    ring
  rw [hlhs, hrhs] at hsum_ij
  have htr_sum : ∑ g ∈ S, (ltLift g).1.trace * (ltLift g⁻¹).1.trace = (S.card : ℂ) :=
    mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hsum_ij
  have hreal_c : (((∑ g ∈ S, ‖(ltLift g).1.trace‖ ^ 2 : ℝ) : ℂ)) = ((S.card : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    calc ∑ g ∈ S, ((‖(ltLift g).1.trace‖ ^ 2 : ℝ) : ℂ)
        = ∑ g ∈ S, (ltLift g).1.trace * (ltLift g⁻¹).1.trace :=
          Finset.sum_congr rfl fun g _ => (ltLift_trace_mul_inv g).symm
      _ = (S.card : ℂ) := htr_sum
      _ = ((S.card : ℝ) : ℂ) := by norm_cast
  exact Complex.ofReal_injective hreal_c

lemma ltLift_irred_sum (G : Subgroup (GL (Fin 2) (ZMod 3)))
    {instF : Fintype (GL (Fin 2) (ZMod 3))}
    {instD : DecidablePred (· ∈ G)}
    (hirred : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ g ∈ G, ∀ c : ZMod 3, g.1.mulVec v ≠ c • v)
    (hodd : ∃ c ∈ G, c ^ 2 = 1 ∧ c.1.det = 2) :
    ∑ g ∈ @Finset.filter _ (· ∈ G) instD (@Finset.univ (GL (Fin 2) (ZMod 3)) instF),
      ‖(ltLift g).1.trace‖ ^ 2 = (Nat.card G : ℝ) := by
  have hS : ∀ g : GL (Fin 2) (ZMod 3),
      g ∈ @Finset.filter _ (· ∈ G) instD (@Finset.univ (GL (Fin 2) (ZMod 3)) instF) ↔ g ∈ G := by
    intro g
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ g, h⟩⟩
  rw [ltLift_irred_sum_aux G _ hS hirred hodd]
  have hcard :
      (@Finset.filter _ (· ∈ G) instD (@Finset.univ (GL (Fin 2) (ZMod 3)) instF)).card =
        Nat.card G := by
    let instG : Fintype G := @Subtype.fintype _ (· ∈ G) instD instF
    rw [@Nat.card_eq_fintype_card G instG]
    exact (@Fintype.card_subtype _ instF (· ∈ G) instG instD).symm
  rw [hcard]

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1.ltLift,
    OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1.ltLift_inj,
    OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1.ltLift_det,
    OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1.ltLift_trace,
    fun G hirred hodd =>
      OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1.ltLift_irred_sum G hirred hodd⟩
