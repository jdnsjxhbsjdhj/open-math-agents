import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cc14ac2ea1c5ac9025dd0454a5c610db032eac0d/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.lean#L43-L740
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cc14ac2ea1c5ac9025dd0454a5c610db032eac0d/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.lean#L1853-L1906

/-!
The non-cube case separates the arithmetic of the surjective three-torsion
representation from octahedral modularity and the good Euler factor formula.
We use the integral matrix lift over ℤ[√(-2)] with the conjugate complex
embedding, so the residue map on a + b i√2 is precisely a − b modulo three.
An explicit commutator gives irreducibility of the complex lift. Depleting
the bad primes lets the Hecke recurrence propagate the trace ring at good
primes to the entire Fourier expansion.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Complex Real UpperHalfPlane CongruenceSubgroup WeierstrassCurve Matrix.SpecialLinearGroup
open scoped ModularForm MatrixGroups

section ZwRing

private structure Zw where
  a : ℤ
  b : ℤ
deriving DecidableEq

namespace Zw

private def zero : Zw := ⟨0, 0⟩
private def one : Zw := ⟨1, 0⟩
private def add (x y : Zw) : Zw := ⟨x.a + y.a, x.b + y.b⟩
private def neg (x : Zw) : Zw := ⟨-x.a, -x.b⟩
private def sub (x y : Zw) : Zw := ⟨x.a - y.a, x.b - y.b⟩
private def mul (x y : Zw) : Zw := ⟨x.a * y.a - 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩

private lemma ext {x y : Zw} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; cases ha; cases hb; rfl

private instance : CommRing Zw where
  add := Zw.add
  zero := Zw.zero
  neg := Zw.neg
  sub := Zw.sub
  mul := Zw.mul
  one := Zw.one
  nsmul n x := ⟨(n : ℤ) * x.a, (n : ℤ) * x.b⟩
  zsmul k x := ⟨k * x.a, k * x.b⟩
  natCast n := ⟨(n : ℤ), 0⟩
  intCast z := ⟨z, 0⟩
  nsmul_zero x := Zw.ext (by change (0 : ℤ) * x.a = 0; ring) (by change (0 : ℤ) * x.b = 0; ring)
  nsmul_succ n x := Zw.ext
    (by change ((n + 1 : ℕ) : ℤ) * x.a = (n : ℤ) * x.a + x.a; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℤ) * x.b = (n : ℤ) * x.b + x.b; push_cast; ring)
  zsmul_zero' x := Zw.ext (by change (0 : ℤ) * x.a = 0; ring) (by change (0 : ℤ) * x.b = 0; ring)
  zsmul_succ' n x := Zw.ext
    (by change ((n + 1 : ℕ) : ℤ) * x.a = (n : ℤ) * x.a + x.a; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℤ) * x.b = (n : ℤ) * x.b + x.b; push_cast; ring)
  zsmul_neg' n x := Zw.ext
    (by change Int.negSucc n * x.a = -(((n + 1 : ℕ) : ℤ) * x.a); rw [Int.negSucc_eq]; push_cast; ring)
    (by change Int.negSucc n * x.b = -(((n + 1 : ℕ) : ℤ) * x.b); rw [Int.negSucc_eq]; push_cast; ring)
  add_assoc x y z := Zw.ext
    (by change (x.a + y.a) + z.a = x.a + (y.a + z.a); ring)
    (by change (x.b + y.b) + z.b = x.b + (y.b + z.b); ring)
  zero_add x := Zw.ext (by change 0 + x.a = x.a; ring) (by change 0 + x.b = x.b; ring)
  add_zero x := Zw.ext (by change x.a + 0 = x.a; ring) (by change x.b + 0 = x.b; ring)
  add_comm x y := Zw.ext (by change x.a + y.a = y.a + x.a; ring) (by change x.b + y.b = y.b + x.b; ring)
  neg_add_cancel x := Zw.ext (by change -x.a + x.a = 0; ring) (by change -x.b + x.b = 0; ring)
  sub_eq_add_neg x y := Zw.ext (by change x.a - y.a = x.a + -y.a; ring) (by change x.b - y.b = x.b + -y.b; ring)
  mul_assoc x y z := Zw.ext
    (by change (x.a * y.a - 2 * x.b * y.b) * z.a - 2 * (x.a * y.b + x.b * y.a) * z.b =
          x.a * (y.a * z.a - 2 * y.b * z.b) - 2 * x.b * (y.a * z.b + y.b * z.a); ring)
    (by change (x.a * y.a - 2 * x.b * y.b) * z.b + (x.a * y.b + x.b * y.a) * z.a =
          x.a * (y.a * z.b + y.b * z.a) + x.b * (y.a * z.a - 2 * y.b * z.b); ring)
  one_mul x := Zw.ext
    (by change 1 * x.a - 2 * 0 * x.b = x.a; ring)
    (by change 1 * x.b + 0 * x.a = x.b; ring)
  mul_one x := Zw.ext
    (by change x.a * 1 - 2 * x.b * 0 = x.a; ring)
    (by change x.a * 0 + x.b * 1 = x.b; ring)
  left_distrib x y z := Zw.ext
    (by change x.a * (y.a + z.a) - 2 * x.b * (y.b + z.b) =
          (x.a * y.a - 2 * x.b * y.b) + (x.a * z.a - 2 * x.b * z.b); ring)
    (by change x.a * (y.b + z.b) + x.b * (y.a + z.a) =
          (x.a * y.b + x.b * y.a) + (x.a * z.b + x.b * z.a); ring)
  right_distrib x y z := Zw.ext
    (by change (x.a + y.a) * z.a - 2 * (x.b + y.b) * z.b =
          (x.a * z.a - 2 * x.b * z.b) + (y.a * z.a - 2 * y.b * z.b); ring)
    (by change (x.a + y.a) * z.b + (x.b + y.b) * z.a =
          (x.a * z.b + x.b * z.a) + (y.a * z.b + y.b * z.a); ring)
  zero_mul x := Zw.ext
    (by change 0 * x.a - 2 * 0 * x.b = 0; ring)
    (by change 0 * x.b + 0 * x.a = 0; ring)
  mul_zero x := Zw.ext
    (by change x.a * 0 - 2 * x.b * 0 = 0; ring)
    (by change x.a * 0 + x.b * 0 = 0; ring)
  mul_comm x y := Zw.ext
    (by change x.a * y.a - 2 * x.b * y.b = y.a * x.a - 2 * y.b * x.b; ring)
    (by change x.a * y.b + x.b * y.a = y.a * x.b + y.b * x.a; ring)
  natCast_zero := rfl
  natCast_succ n := Zw.ext
    (by change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; omega)
    (by change (0 : ℤ) = 0 + 0; rfl)
  intCast_ofNat n := rfl
  intCast_negSucc n := Zw.ext
    (by change Int.negSucc n = -(((n + 1 : ℕ) : ℤ)); omega)
    (by change (0 : ℤ) = -(0 : ℤ); rfl)

private noncomputable def wC : ℂ := Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)

private lemma wC_sq : wC ^ 2 = -2 := by
  rw [wC, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private noncomputable def toComplex₀ : Zw →+* ℂ where
  toFun x := (x.a : ℂ) + (x.b : ℂ) * wC
  map_one' := by change ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * wC = 1; norm_num
  map_mul' x y := by
    change (((x.a * y.a - 2 * x.b * y.b : ℤ) : ℂ) + ((x.a * y.b + x.b * y.a : ℤ) : ℂ) * wC) =
      ((x.a : ℂ) + (x.b : ℂ) * wC) * ((y.a : ℂ) + (y.b : ℂ) * wC)
    push_cast
    linear_combination -(x.b : ℂ) * (y.b : ℂ) * wC_sq
  map_zero' := by change ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * wC = 0; norm_num
  map_add' x y := by
    change (((x.a + y.a : ℤ) : ℂ) + ((x.b + y.b : ℤ) : ℂ) * wC) =
      ((x.a : ℂ) + (x.b : ℂ) * wC) + ((y.a : ℂ) + (y.b : ℂ) * wC)
    push_cast
    ring

private lemma toComplex₀_injective : Function.Injective toComplex₀ := by
  intro x y hxy
  have hre := congrArg Complex.re hxy
  have him := congrArg Complex.im hxy
  simp only [toComplex₀, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, wC,
    Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, zero_mul, mul_zero, one_mul, sub_zero, zero_add, add_zero] at hre him
  have ha : x.a = y.a := by exact_mod_cast hre
  have hsqrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hb_real : (x.b : ℝ) = (y.b : ℝ) := mul_right_cancel₀ hsqrt him
  have hb : x.b = y.b := by exact_mod_cast hb_real
  exact Zw.ext ha hb


private noncomputable def toComplex : Zw →+* ℂ :=
  (starRingEnd ℂ).comp toComplex₀

private lemma toComplex_injective : Function.Injective toComplex :=
  (starRingEnd ℂ).injective.comp toComplex₀_injective

private lemma toComplex_eq (x : Zw) :
    toComplex x = (x.a : ℂ) + ((-x.b : ℤ) : ℂ) * (Complex.I * Real.sqrt 2) := by
  change starRingEnd ℂ ((x.a : ℂ) + (x.b : ℂ) * (Complex.I * (Real.sqrt 2 : ℂ))) = _
  rw [map_add, map_mul, map_mul, map_intCast, map_intCast, Complex.conj_I, Complex.conj_ofReal,
    Int.cast_neg]
  ring

private def mod3 : Zw →+* ZMod 3 where
  toFun x := ((x.a + x.b : ℤ) : ZMod 3)
  map_one' := by decide
  map_mul' x y := by
    change (((x.a * y.a - 2 * x.b * y.b) + (x.a * y.b + x.b * y.a) : ℤ) : ZMod 3) =
      ((x.a + x.b : ℤ) : ZMod 3) * ((y.a + y.b : ℤ) : ZMod 3)
    have h2 : (-2 : ZMod 3) = 1 := by decide
    push_cast
    linear_combination (x.b : ZMod 3) * (y.b : ZMod 3) * h2
  map_zero' := by decide
  map_add' x y := by
    change (((x.a + y.a) + (x.b + y.b) : ℤ) : ZMod 3) =
      ((x.a + x.b : ℤ) : ZMod 3) + ((y.a + y.b : ℤ) : ZMod 3)
    push_cast
    ring

end Zw

end ZwRing

section GL2Lift

private abbrev Mat2Zw := Zw × Zw × Zw × Zw
private abbrev Mat2F3 := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3

private def matI : Mat2Zw := (⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩)
private def matA : Mat2Zw := (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩)
private def matB : Mat2Zw := (⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩)

private def mul2Zw (X Y : Mat2Zw) : Mat2Zw :=
  (X.1 * Y.1 + X.2.1 * Y.2.2.1, X.1 * Y.2.1 + X.2.1 * Y.2.2.2,
   X.2.2.1 * Y.1 + X.2.2.2 * Y.2.2.1, X.2.2.1 * Y.2.1 + X.2.2.2 * Y.2.2.2)

private def det2Zw (X : Mat2Zw) : Zw := X.1 * X.2.2.2 - X.2.1 * X.2.2.1

private def inv2Zw (X : Mat2Zw) : Mat2Zw :=
  let d := det2Zw X
  (d * X.2.2.2, -(d * X.2.1), -(d * X.2.2.1), d * X.1)

private def red2 (X : Mat2Zw) : Mat2F3 :=
  (Zw.mod3 X.1, Zw.mod3 X.2.1, Zw.mod3 X.2.2.1, Zw.mod3 X.2.2.2)

private def mul2F3 (X Y : Mat2F3) : Mat2F3 :=
  (X.1 * Y.1 + X.2.1 * Y.2.2.1, X.1 * Y.2.1 + X.2.1 * Y.2.2.2,
   X.2.2.1 * Y.1 + X.2.2.2 * Y.2.2.1, X.2.2.1 * Y.2.1 + X.2.2.2 * Y.2.2.2)

private def det2F3 (X : Mat2F3) : ZMod 3 := X.1 * X.2.2.2 - X.2.1 * X.2.2.1

private def matIF3 : Mat2F3 := (1, 0, 0, 1)
private def matNegIF3 : Mat2F3 := (2, 0, 0, 2)

private def tableZwList : List Mat2Zw := [
  (⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩),
  (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩),
  (⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩),
  (⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩),
  (⟨-1, 1⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩),
  (⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩),
  (⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩),
  (⟨-1, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩),
  (⟨-1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, -1⟩),
  (⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩),
  (⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩),
  (⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩),
  (⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩),
  (⟨0, -1⟩, ⟨1, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩),
  (⟨-1, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩, ⟨2, 0⟩),
  (⟨0, -1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨-1, 1⟩),
  (⟨0, 1⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨1, -1⟩),
  (⟨-1, -1⟩, ⟨2, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩),
  (⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩),
  (⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩),
  (⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩),
  (⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 0⟩),
  (⟨1, -1⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨-1, 1⟩),
  (⟨1, 1⟩, ⟨-2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩),
  (⟨-1, -1⟩, ⟨2, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩),
  (⟨2, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨-2, 0⟩),
  (⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 1⟩),
  (⟨0, -1⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 1⟩),
  (⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 0⟩),
  (⟨0, -1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩),
  (⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩),
  (⟨1, -1⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩),
  (⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩),
  (⟨1, 1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩),
  (⟨-2, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩, ⟨1, 0⟩),
  (⟨2, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨-1, 0⟩),
  (⟨-1, 1⟩, ⟨0, -1⟩, ⟨-2, 0⟩, ⟨1, -1⟩),
  (⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩),
  (⟨1, 1⟩, ⟨-2, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩),
  (⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨-2, 0⟩),
  (⟨1, -1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨-1, 1⟩),
  (⟨-1, -1⟩, ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩),
  (⟨1, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩),
  (⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩),
  (⟨1, -1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩),
  (⟨-2, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩, ⟨2, 0⟩),
  (⟨-1, 1⟩, ⟨-1, -1⟩, ⟨-2, 0⟩, ⟨1, -1⟩),
  (⟨0, 1⟩, ⟨-1, -1⟩, ⟨-1, 1⟩, ⟨0, -1⟩)]

private def tableZw (i : Fin 48) : Mat2Zw := tableZwList.getD i.1 matI

private def stepAList : List (Fin 48) := [
  1, 3, 5, 6, 8, 9, 11, 13, 14, 16, 18, 19, 21, 22, 24, 2,
  20, 27, 28, 30, 32, 33, 35, 4, 31, 38, 39, 40, 41, 0, 29, 26,
  43, 10, 7, 42, 45, 46, 47, 23, 25, 44, 37, 15, 12, 17, 34, 36]

private def stepA (i : Fin 48) : Fin 48 := stepAList.getD i.1 0

private def stepBList : List (Fin 48) := [
  2, 4, 0, 7, 1, 10, 12, 3, 15, 17, 5, 20, 6, 23, 25, 8,
  26, 9, 29, 31, 11, 34, 36, 13, 37, 14, 16, 33, 35, 18, 42, 19,
  44, 27, 21, 28, 22, 24, 43, 45, 46, 47, 30, 38, 32, 39, 40, 41]

private def stepB (i : Fin 48) : Fin 48 := stepBList.getD i.1 0

private def parentIdxList : List (Fin 48) := [
  0, 0, 0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 6, 7, 8, 8,
  9, 9, 10, 11, 11, 12, 13, 13, 14, 14, 16, 17, 18, 18, 19, 19,
  20, 21, 21, 22, 22, 24, 25, 26, 27, 28, 30, 32, 32, 36, 37, 38]

private def parentIdx (i : Fin 48) : Fin 48 := parentIdxList.getD i.1 0

private def parentIsAList : List Bool := [
  true, true, false, true, false, true, true, false,
  true, true, false, true, false, true, true, false,
  true, false, true, true, false, true, true, false,
  true, false, false, true, true, false, true, false,
  true, true, false, true, false, false, true, true,
  true, true, false, true, false, true, true, true]

private def parentIsA (i : Fin 48) : Bool := parentIsAList.getD i.1 false

private def redToIdxList : List (Fin 48) := [
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 46, 1, 44, 40, 32, 4,
  0, 0, 0, 36, 31, 5, 22, 10, 19,
  0, 0, 2, 0, 34, 45, 0, 39, 21,
  0, 41, 47, 26, 0, 3, 16, 7, 0,
  0, 37, 24, 12, 9, 0, 6, 0, 17,
  0, 20, 11, 0, 28, 14, 0, 25, 35,
  0, 23, 13, 29, 38, 0, 18, 0, 43,
  0, 27, 33, 15, 0, 42, 8, 30, 0]

private def redToIdx (X : Mat2F3) : Fin 48 :=
  redToIdxList.getD (X.1.val * 27 + X.2.1.val * 9 + X.2.2.1.val * 3 + X.2.2.2.val) 0

private lemma table_stepA : ∀ i : Fin 48, mul2Zw matA (tableZw i) = tableZw (stepA i) := by
  decide +kernel

private lemma table_stepB : ∀ i : Fin 48, mul2Zw matB (tableZw i) = tableZw (stepB i) := by
  decide +kernel

private lemma stepA_pow8_zero :
    stepA (stepA (stepA (stepA (stepA (stepA (stepA (stepA 0))))))) = 0 := by
  decide +kernel

private lemma stepB_sq_zero : stepB (stepB 0) = 0 := by
  decide +kernel

private lemma table_parent :
    ∀ i : Fin 48, i.1 ≠ 0 →
      (parentIdx i).1 < i.1 ∧
      tableZw i = mul2Zw (if parentIsA i then matA else matB) (tableZw (parentIdx i)) := by
  decide +kernel

private lemma table_det :
    ∀ i : Fin 48, det2Zw (tableZw i) = ⟨1, 0⟩ ∨ det2Zw (tableZw i) = ⟨-1, 0⟩ := by
  decide +kernel

private lemma red_idx_left : ∀ i : Fin 48, redToIdx (red2 (tableZw i)) = i := by
  decide +kernel

private lemma red_idx_right :
    ∀ a b c d : ZMod 3, a * d - b * c ≠ 0 → red2 (tableZw (redToIdx (a, b, c, d))) = (a, b, c, d) := by
  decide +kernel

private def toMat {R : Type*} (X : R × R × R × R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![X.1, X.2.1], ![X.2.2.1, X.2.2.2]]

private def ofMat {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) : R × R × R × R :=
  (M 0 0, M 0 1, M 1 0, M 1 1)

private lemma toMat_ofMat {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) : toMat (ofMat M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma ofMat_toMat {R : Type*} (X : R × R × R × R) : ofMat (toMat X) = X := rfl

private lemma toMat_mul2Zw (X Y : Mat2Zw) :
    toMat (mul2Zw X Y) = toMat X * toMat Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, mul2Zw, Matrix.mul_apply, Fin.sum_univ_two]

private lemma toMat_mul2F3 (X Y : Mat2F3) :
    toMat (mul2F3 X Y) = toMat X * toMat Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, mul2F3, Matrix.mul_apply, Fin.sum_univ_two]

private lemma det_toMat_Zw (X : Mat2Zw) : Matrix.det (toMat X) = det2Zw X := by
  simp [toMat, det2Zw, Matrix.det_fin_two]

private lemma det_toMat_F3 (X : Mat2F3) : Matrix.det (toMat X) = det2F3 X := by
  simp [toMat, det2F3, Matrix.det_fin_two]

private lemma map_toMat_mod3 (X : Mat2Zw) :
    (toMat X).map Zw.mod3 = toMat (red2 X) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma mul2Zw_inv_right (X : Mat2Zw) (hdet : det2Zw X = 1 ∨ det2Zw X = -1) :
    mul2Zw X (inv2Zw X) = matI := by
  have hd2 : det2Zw X * det2Zw X = 1 := by
    rcases hdet with h | h <;> rw [h] <;> decide
  have h1 : X.1 * (det2Zw X * X.2.2.2) + X.2.1 * -(det2Zw X * X.2.2.1) = 1 := by
    have : X.1 * (det2Zw X * X.2.2.2) + X.2.1 * -(det2Zw X * X.2.2.1) = det2Zw X * det2Zw X := by
      dsimp [det2Zw]; ring
    rw [this, hd2]
  have h2 : X.1 * -(det2Zw X * X.2.1) + X.2.1 * (det2Zw X * X.1) = 0 := by ring
  have h3 : X.2.2.1 * (det2Zw X * X.2.2.2) + X.2.2.2 * -(det2Zw X * X.2.2.1) = 0 := by ring
  have h4 : X.2.2.1 * -(det2Zw X * X.2.1) + X.2.2.2 * (det2Zw X * X.1) = 1 := by
    have : X.2.2.1 * -(det2Zw X * X.2.1) + X.2.2.2 * (det2Zw X * X.1) = det2Zw X * det2Zw X := by
      dsimp [det2Zw]; ring
    rw [this, hd2]
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

private lemma mul2Zw_inv_left (X : Mat2Zw) (hdet : det2Zw X = 1 ∨ det2Zw X = -1) :
    mul2Zw (inv2Zw X) X = matI := by
  have hd2 : det2Zw X * det2Zw X = 1 := by
    rcases hdet with h | h <;> rw [h] <;> decide
  have h1 : det2Zw X * X.2.2.2 * X.1 + -(det2Zw X * X.2.1) * X.2.2.1 = 1 := by
    have : det2Zw X * X.2.2.2 * X.1 + -(det2Zw X * X.2.1) * X.2.2.1 = det2Zw X * det2Zw X := by
      dsimp [det2Zw]; ring
    rw [this, hd2]
  have h2 : det2Zw X * X.2.2.2 * X.2.1 + -(det2Zw X * X.2.1) * X.2.2.2 = 0 := by ring
  have h3 : -(det2Zw X * X.2.2.1) * X.1 + det2Zw X * X.1 * X.2.2.1 = 0 := by ring
  have h4 : -(det2Zw X * X.2.2.1) * X.2.1 + det2Zw X * X.1 * X.2.2.2 = 1 := by
    have : -(det2Zw X * X.2.2.1) * X.2.1 + det2Zw X * X.1 * X.2.2.2 = det2Zw X * det2Zw X := by
      dsimp [det2Zw]; ring
    rw [this, hd2]
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

private def mkGLZw (X : Mat2Zw) (hdet : det2Zw X = 1 ∨ det2Zw X = -1) :
    Matrix.GeneralLinearGroup (Fin 2) Zw where
  val := toMat X
  inv := toMat (inv2Zw X)
  val_inv := by
    rw [← toMat_mul2Zw, mul2Zw_inv_right X hdet]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  inv_val := by
    rw [← toMat_mul2Zw, mul2Zw_inv_left X hdet]
    ext i j; fin_cases i <;> fin_cases j <;> rfl

private def glTable (i : Fin 48) : Matrix.GeneralLinearGroup (Fin 2) Zw :=
  mkGLZw (tableZw i) (table_det i)

private def glA : Matrix.GeneralLinearGroup (Fin 2) Zw := glTable 1
private def glB : Matrix.GeneralLinearGroup (Fin 2) Zw := glTable 2

private def G_Zw : Subgroup (Matrix.GeneralLinearGroup (Fin 2) Zw) :=
  Subgroup.closure ({glA, glB} : Set (Matrix.GeneralLinearGroup (Fin 2) Zw))

private lemma glTable_zero : glTable 0 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma glA_mul_glTable (i : Fin 48) : glA * glTable i = glTable (stepA i) := by
  apply Units.ext
  change toMat matA * toMat (tableZw i) = toMat (tableZw (stepA i))
  rw [← toMat_mul2Zw, table_stepA]

private lemma glB_mul_glTable (i : Fin 48) : glB * glTable i = glTable (stepB i) := by
  apply Units.ext
  change toMat matB * toMat (tableZw i) = toMat (tableZw (stepB i))
  rw [← toMat_mul2Zw, table_stepB]

private lemma glA_pow_eight : glA ^ 8 = 1 := by
  have h : glA ^ 8 * glTable 0 = glTable 0 := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, glA_mul_glTable]
    rw [stepA_pow8_zero]
  simpa [glTable_zero] using h

private lemma glB_sq : glB * glB = 1 := by
  have h : glB * (glB * glTable 0) = glTable 0 := by
    simp only [glB_mul_glTable]
    rw [stepB_sq_zero]
  simpa [glTable_zero, mul_assoc] using h

private lemma glTable_mem_G_Zw (i : Fin 48) : glTable i ∈ G_Zw := by
  rcases i with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst hk
      change glTable 0 ∈ G_Zw
      rw [glTable_zero]
      exact G_Zw.one_mem
    · obtain ⟨hlt, heq⟩ := table_parent ⟨k, hn⟩ hk
      have hp : glTable (parentIdx ⟨k, hn⟩) ∈ G_Zw :=
        ih (parentIdx ⟨k, hn⟩).1 hlt (parentIdx ⟨k, hn⟩).2
      have hgen : (if parentIsA ⟨k, hn⟩ then glA else glB) ∈ G_Zw := by
        split_ifs
        · exact Subgroup.subset_closure (by simp)
        · exact Subgroup.subset_closure (by simp)
      have hmul : glTable ⟨k, hn⟩ =
          (if parentIsA ⟨k, hn⟩ then glA else glB) * glTable (parentIdx ⟨k, hn⟩) := by
        apply Units.ext
        cases hflag : parentIsA ⟨k, hn⟩
        · simp only [hflag, Bool.false_eq_true, ↓reduceIte] at heq ⊢
          change toMat (tableZw ⟨k, hn⟩) = toMat matB * toMat (tableZw (parentIdx ⟨k, hn⟩))
          rw [← toMat_mul2Zw, heq]
        · simp only [hflag, ↓reduceIte] at heq ⊢
          change toMat (tableZw ⟨k, hn⟩) = toMat matA * toMat (tableZw (parentIdx ⟨k, hn⟩))
          rw [← toMat_mul2Zw, heq]
      rw [hmul]
      exact G_Zw.mul_mem hgen hp

private lemma mem_G_Zw_iff (x : Matrix.GeneralLinearGroup (Fin 2) Zw) :
    x ∈ G_Zw ↔ ∃ i : Fin 48, x = glTable i := by
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction_left with
    | one => exact ⟨0, glTable_zero.symm⟩
    | mul_left g hg y _ ih =>
      obtain ⟨i, rfl⟩ := ih
      rcases hg with rfl | rfl
      · exact ⟨stepA i, glA_mul_glTable i⟩
      · exact ⟨stepB i, glB_mul_glTable i⟩
    | inv_mul_cancel g hg y _ ih =>
      obtain ⟨i, rfl⟩ := ih
      rcases hg with rfl | rfl
      · have hinv : glA⁻¹ = glA ^ 7 := by
          apply inv_eq_of_mul_eq_one_right
          calc glA * glA ^ 7 = glA ^ 8 := by rw [← pow_succ']
            _ = 1 := glA_pow_eight
        rw [hinv]
        refine ⟨stepA (stepA (stepA (stepA (stepA (stepA (stepA i)))))), ?_⟩
        simp only [pow_succ, pow_zero, one_mul, mul_assoc, glA_mul_glTable]
      · have hinv : glB⁻¹ = glB := inv_eq_of_mul_eq_one_right glB_sq
        rw [hinv]
        exact ⟨stepB i, glB_mul_glTable i⟩
  · rintro ⟨i, rfl⟩
    exact glTable_mem_G_Zw i

private def redHom : G_Zw →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
  (Matrix.GeneralLinearGroup.map Zw.mod3).comp G_Zw.subtype

private lemma redHom_glTable_val (i : Fin 48) :
    (redHom ⟨glTable i, glTable_mem_G_Zw i⟩).1 = toMat (red2 (tableZw i)) := by
  change (toMat (tableZw i)).map Zw.mod3 = toMat (red2 (tableZw i))
  exact map_toMat_mod3 (tableZw i)

private lemma redHom_bijective : Function.Bijective redHom := by
  constructor
  · intro x y hxy
    obtain ⟨i, hi⟩ := (mem_G_Zw_iff x.1).mp x.2
    obtain ⟨j, hj⟩ := (mem_G_Zw_iff y.1).mp y.2
    apply Subtype.ext
    rw [hi, hj]
    have hx : x = ⟨glTable i, glTable_mem_G_Zw i⟩ := Subtype.ext hi
    have hy : y = ⟨glTable j, glTable_mem_G_Zw j⟩ := Subtype.ext hj
    rw [hx, hy] at hxy
    have hmat : toMat (red2 (tableZw i)) = toMat (red2 (tableZw j)) := by
      rw [← redHom_glTable_val i, ← redHom_glTable_val j]
      exact congrArg Units.val hxy
    have hred : red2 (tableZw i) = red2 (tableZw j) := by
      have := congrArg ofMat hmat
      simpa [ofMat_toMat] using this
    have hij : i = j := by
      rw [← red_idx_left i, ← red_idx_left j, hred]
    rw [hij]
  · intro g
    let X : Mat2F3 := ofMat g.1
    have hdet : det2F3 X ≠ 0 := by
      rw [← det_toMat_F3, toMat_ofMat]
      exact ((Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit).ne_zero
    let i : Fin 48 := redToIdx X
    refine ⟨⟨glTable i, glTable_mem_G_Zw i⟩, ?_⟩
    apply Units.ext
    rw [redHom_glTable_val i]
    have hrr := red_idx_right X.1 X.2.1 X.2.2.1 X.2.2.2 hdet
    change toMat (red2 (tableZw (redToIdx X))) = g.1
    rw [hrr, toMat_ofMat]

private noncomputable def liftEquiv :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ≃* G_Zw :=
  (MulEquiv.ofBijective redHom redHom_bijective).symm

private noncomputable def liftZw :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) →* Matrix.GeneralLinearGroup (Fin 2) Zw :=
  G_Zw.subtype.comp liftEquiv.toMonoidHom

private lemma liftZw_injective : Function.Injective liftZw :=
  Subtype.val_injective.comp liftEquiv.injective

private lemma map_mod3_liftZw (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    Matrix.GeneralLinearGroup.map Zw.mod3 (liftZw g) = g := by
  change redHom (liftEquiv g) = g
  exact (MulEquiv.ofBijective redHom redHom_bijective).apply_symm_apply g

private lemma det_liftZw (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    Matrix.det (liftZw g).1 = if Matrix.det g.1 = 1 then (1 : Zw) else (-1 : Zw) := by
  obtain ⟨i, hi⟩ := (mem_G_Zw_iff (liftZw g)).mp (liftEquiv g).2
  have hdet_cases : Matrix.det (liftZw g).1 = (1 : Zw) ∨ Matrix.det (liftZw g).1 = (-1 : Zw) := by
    rw [hi]
    change Matrix.det (toMat (tableZw i)) = 1 ∨ Matrix.det (toMat (tableZw i)) = -1
    rw [det_toMat_Zw]
    exact table_det i
  have hmod : Zw.mod3 (Matrix.det (liftZw g).1) = Matrix.det g.1 := by
    have h1 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) => Matrix.det M.1)
      (map_mod3_liftZw g)
    have h2 : ((liftZw g).1.map Zw.mod3).det = Zw.mod3 (liftZw g).1.det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa [h2] using h1
  rcases hdet_cases with h1 | h2
  · rw [h1] at hmod ⊢
    rw [map_one] at hmod
    rw [if_pos hmod.symm]
  · rw [h2] at hmod ⊢
    rw [map_neg, map_one] at hmod
    have hne : Matrix.det g.1 ≠ 1 := by
      rw [← hmod]
      decide
    rw [if_neg hne]

private lemma trace_mod3_liftZw (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    Zw.mod3 (Matrix.trace (liftZw g).1) = Matrix.trace g.1 := by
  have h1 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) => Matrix.trace M.1)
    (map_mod3_liftZw g)
  simpa [Matrix.trace, Matrix.diag] using h1

private lemma liftZw_neg_one : liftZw (-1) = (-1 : Matrix.GeneralLinearGroup (Fin 2) Zw) := by
  have h11 : glTable 11 = (-1 : Matrix.GeneralLinearGroup (Fin 2) Zw) := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hneg_mem : (-1 : Matrix.GeneralLinearGroup (Fin 2) Zw) ∈ G_Zw := by
    rw [← h11]
    exact glTable_mem_G_Zw 11
  have hred : redHom ⟨-1, hneg_mem⟩ = (-1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := by
    have heq : (⟨-1, hneg_mem⟩ : G_Zw) = ⟨glTable 11, glTable_mem_G_Zw 11⟩ :=
      Subtype.ext h11.symm
    rw [heq]
    apply Units.ext
    rw [redHom_glTable_val 11]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have h1 : liftEquiv (-1) = ⟨-1, hneg_mem⟩ := by
    apply redHom_bijective.1
    rw [hred]
    exact (MulEquiv.ofBijective redHom redHom_bijective).apply_symm_apply (-1)
  exact congrArg Subtype.val h1

private noncomputable def liftComplex :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  (Matrix.GeneralLinearGroup.map Zw.toComplex).comp liftZw

private lemma liftComplex_injective : Function.Injective liftComplex := by
  intro g h hgh
  apply liftZw_injective
  apply Units.ext
  ext i j
  exact Zw.toComplex_injective (by
    have := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) ℂ => M.1 i j) hgh
    simpa [liftComplex] using this)

private lemma det_liftComplex (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    Matrix.det (liftComplex g).1 = if Matrix.det g.1 = 1 then (1 : ℂ) else -1 := by
  change Matrix.det ((liftZw g).1.map Zw.toComplex) = _
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_liftZw]
  split_ifs <;> simp

private lemma trace_liftComplex (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    Matrix.trace (liftComplex g).1 = Zw.toComplex (Matrix.trace (liftZw g).1) := by
  change Matrix.trace ((liftZw g).1.map Zw.toComplex) = _
  simp [Matrix.trace, Matrix.diag]

private lemma liftComplex_neg_one :
    liftComplex (-1) = (-1 : Matrix.GeneralLinearGroup (Fin 2) ℂ) := by
  apply Units.ext
  change (liftZw (-1)).1.map Zw.toComplex = (-1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [liftZw_neg_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end GL2Lift

private lemma irred_complex_of_commutator_neg_one
    {Γ : Type*} [Group Γ] (ρ : Γ →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (g h : Γ) (hcomm : ρ (g * h * g⁻¹ * h⁻¹) = -1) :
    ∀ v : Fin 2 → ℂ, v ≠ 0 → ∃ σ : Γ, ∀ a : ℂ, (ρ σ).1.mulVec v ≠ a • v := by
  intro v hv0
  by_contra hred
  push Not at hred
  obtain ⟨ag, hag⟩ := hred g
  obtain ⟨ah, hah⟩ := hred h
  have hag0 : ag ≠ 0 := by
    intro h0
    apply hv0
    rw [h0, zero_smul] at hag
    have := congrArg (fun w => (ρ g⁻¹).1.mulVec w) hag
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hah0 : ah ≠ 0 := by
    intro h0
    apply hv0
    rw [h0, zero_smul] at hah
    have := congrArg (fun w => (ρ h⁻¹).1.mulVec w) hah
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hag_inv : (ρ g⁻¹).1.mulVec v = ag⁻¹ • v := by
    have := congrArg (fun w => ag⁻¹ • (ρ g⁻¹).1.mulVec w) hag
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hag0,
      one_smul] at this
    exact this.symm
  have hah_inv : (ρ h⁻¹).1.mulVec v = ah⁻¹ • v := by
    have := congrArg (fun w => ah⁻¹ • (ρ h⁻¹).1.mulVec w) hah
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hah0,
      one_smul] at this
    exact this.symm
  have h1 : (ρ (g * h * g⁻¹ * h⁻¹)).1.mulVec v = v := by
    simp only [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hah_inv, Matrix.mulVec_smul,
      hag_inv, hah, hag, smul_smul]
    have hscal : ah⁻¹ * (ag⁻¹ * (ah * ag)) = 1 := by field_simp [hag0, hah0]
    rw [hscal, one_smul]
  have h2 : (ρ (g * h * g⁻¹ * h⁻¹)).1.mulVec v = -v := by
    rw [hcomm]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h3 : v = -v := h1.symm.trans h2
  apply hv0
  ext i
  have hi : v i = -(v i) := by simpa only [Pi.neg_apply] using congrFun h3 i
  change v i = 0
  have h20 : (2 : ℂ) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h20
  linear_combination hi

private lemma commutator_full :
    ∃ g h : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3), g * h * g⁻¹ * h⁻¹ = -1 := by
  let X : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 0; 0, -1]
  let Y : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 1; 1, 0]
  have hX : X * X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  have hY : Y * Y = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨X,X,hX,hX⟩, ⟨Y,Y,hY,hY⟩, ?_⟩
  apply Units.ext
  change X * Y * X * Y = -1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two]

/-- Depletion and the Hecke recurrence propagate the coefficient ring from primes. -/
private lemma coeff_lift (M : ℕ) (h3M : 3 ∣ M) (c : ℕ → ℂ)
    (h1 : c 1 = 1)
    (hbad : ∀ p : ℕ, p.Prime → p ∣ M → ∀ n : ℕ, c (p*n) = 0)
    (hprime : ∀ p : ℕ, p.Prime → ¬ p ∣ M → ∃ z : Zw, Zw.toComplex z = c p)
    (hrec : ∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ n : ℕ,
      c (p*n) + (if p % 3 = 1 then (1 : ℂ) else -1) *
        (if p ∣ n then c (n / p) else 0) = c p * c n) :
    ∀ n, ∃ z : Zw, Zw.toComplex z = c n := by
  let S : Subring ℂ := Zw.toComplex.range
  change ∀ n : ℕ, c n ∈ S
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      have h0 := hbad 3 Nat.prime_three h3M 0
      rw [mul_zero] at h0
      rw [h0]
      exact S.zero_mem
    by_cases hn1 : n = 1
    · rw [hn1, h1]
      exact S.one_mem
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hn1
    let m := n / p
    have hm : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
    have hpm : p * m = n := Nat.mul_div_cancel' hdvd
    by_cases hbadp : p ∣ M
    · rw [← hpm, hbad p hp hbadp]
      exact S.zero_mem
    have hz : c p ∈ S := hprime p hp hbadp
    have hs : (if p % 3 = 1 then (1 : ℂ) else -1) ∈ S := by
      split
      · exact S.one_mem
      · exact S.neg_mem S.one_mem
    have hu : (if p ∣ m then c (m / p) else 0) ∈ S := by
      split
      · exact ih _ ((Nat.div_le_self m p).trans_lt hm)
      · exact S.zero_mem
    have hstep := eq_sub_of_add_eq (hrec p hp hbadp m)
    rw [hpm] at hstep
    rw [hstep]
    exact S.sub_mem (S.mul_mem hz (ih m hm)) (S.mul_mem hs hu)

open scoped Classical in
/-- Full three-torsion image and the point-count trace at primes of good reduction. -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (¬ ∃ t : ℚ, 2 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) = t ^ 3) →
    (¬ ∃ x : ℚ, 3 * x ^ 4 + 6 * (A : ℚ) * x ^ 2 + 12 * (B : ℚ) * x - (A : ℚ) ^ 2 = 0) →
    let W : WeierstrassCurve ℤ := ⟨0, 0, 0, A, B⟩
    ∃ (L : Subfield ℂ) (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
      (c : L ≃ₐ[ℚ] L) (ρbar : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)),
      (∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ)) ∧
      (∃ hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
        ∀ σ : L ≃ₐ[ℚ] L,
          (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
            (if Matrix.det (ρbar σ).1 = 1 then (1 : ℂ) else -1) *
              (Complex.I * (Real.sqrt 3 : ℂ))) ∧
      Function.Surjective ρbar ∧
      (∀ p : ℕ, p.Prime → ¬ (p ∣ 3 * W.Δ.natAbs) →
        ∃ (P : Ideal (integralClosure ℤ L)), P.IsMaximal ∧
          ((p : ℤ) : integralClosure ℤ L) ∈ P ∧
          (∀ τ : L ≃ₐ[ℚ] L,
            (∀ x : integralClosure ℤ L,
              ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) ∧
          ∃ σ : L ≃ₐ[ℚ] L,
            (∀ x : integralClosure ℤ L,
              ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) ∧
            Matrix.trace (ρbar σ).1 =
              (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : ZMod 3))

open scoped Classical in
/-- Octahedral weight-one modularity with depletion at a prescribed finite set.
The level can be increased to include all primes in the set and the conductor. -/
def H2 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (c : L ≃ₐ[ℚ] L) (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ),
    (∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ)) →
    (∃ hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
      ∀ σ : L ≃ₐ[ℚ] L,
        (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
          Matrix.det (ρ σ).1 * (Complex.I * (Real.sqrt 3 : ℂ))) →
    (∀ v : Fin 2 → ℂ, v ≠ 0 →
      ∃ σ : L ≃ₐ[ℚ] L, ∀ a : ℂ, (ρ σ).1.mulVec v ≠ a • v) →
    Nonempty ((MonoidHom.range ρ) ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) →
    ∀ S : ℕ, 0 < S → 3 ∣ S →
    ∃ M : ℕ, 0 < M ∧ S ∣ M ∧
      ∃ f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1,
        (∀ γ ∈ Gamma0 M,
          (f : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
            (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (f : ℍ → ℂ)) ∧
        (qExpansion 1 f).coeff 1 = 1 ∧
        (∀ p : ℕ, p.Prime → p ∣ M → ∀ n : ℕ, (qExpansion 1 f).coeff (p*n) = 0) ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ n : ℕ,
          (qExpansion 1 f).coeff (p*n) +
            (if p % 3 = 1 then (1 : ℂ) else -1) *
              (if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0) =
            (qExpansion 1 f).coeff p * (qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ M →
          ∀ (P : Ideal (integralClosure ℤ L)), P.IsMaximal →
            ((p : ℤ) : integralClosure ℤ L) ∈ P →
            (∀ τ : L ≃ₐ[ℚ] L,
              (∀ x : integralClosure ℤ L,
                ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) →
            ∀ σ : L ≃ₐ[ℚ] L,
              (∀ x : integralClosure ℤ L,
                ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) →
              (qExpansion 1 f).coeff p = Matrix.trace (ρ σ).1)

/-- The good Euler coefficient of an integral Weierstrass equation. -/
def H3 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.Δ) →
      (W.baseChange ℚ).LFunction p =
        (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro hgal hoct hcount A B hAB hcube E _ hroot
  let W : WeierstrassCurve ℤ := ⟨0, 0, 0, A, B⟩
  have hWΔ : W.Δ ≠ 0 := by
    have h : W.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
      simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [h]
    exact mul_ne_zero (by norm_num) hAB
  have hWE : W.baseChange ℚ = E := by
    ext <;> simp [W, E, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  obtain ⟨L, hfin, hgalL, c, ρbar, hc_conj, ⟨hs3, hs3_act⟩, hsurj, hfrob_bar⟩ :=
    hgal A B hAB hcube hroot
  have : FiniteDimensional ℚ L := hfin
  have : IsGalois ℚ L := hgalL
  let ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ := liftComplex.comp ρbar
  have hdet_ρ : ∃ hs3' : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
      ∀ σ : L ≃ₐ[ℚ] L,
        (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3'⟩ : ℂ) =
          Matrix.det (ρ σ).1 * (Complex.I * (Real.sqrt 3 : ℂ)) := by
    refine ⟨hs3, fun σ => ?_⟩
    rw [hs3_act σ]
    simp [ρ, det_liftComplex]
  obtain ⟨g, h, hcomm⟩ := commutator_full
  obtain ⟨σg, hg⟩ := hsurj g
  obtain ⟨σh, hh⟩ := hsurj h
  have hirred_ρ : ∀ v : Fin 2 → ℂ, v ≠ 0 → ∃ σ : L ≃ₐ[ℚ] L, ∀ a : ℂ, (ρ σ).1.mulVec v ≠ a • v := by
    refine irred_complex_of_commutator_neg_one ρ σg σh ?_
    change liftComplex (ρbar (σg * σh * σg⁻¹ * σh⁻¹)) = -1
    have hbar : ρbar (σg * σh * σg⁻¹ * σh⁻¹) = -1 := by
      simp only [map_mul, map_inv, hg, hh]
      exact hcomm
    rw [hbar, liftComplex_neg_one]
  have heq_range : Nonempty ((MonoidHom.range ρ) ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := by
    let φ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) →* MonoidHom.range ρ :=
      { toFun := fun g => ⟨liftComplex g, by
          obtain ⟨σ, rfl⟩ := hsurj g
          exact ⟨σ, rfl⟩⟩
        map_one' := by apply Subtype.ext; exact map_one liftComplex
        map_mul' := fun x y => by apply Subtype.ext; exact map_mul liftComplex x y }
    let e : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ≃* MonoidHom.range ρ :=
      MulEquiv.ofBijective φ
        ⟨fun x y h => liftComplex_injective (congrArg Subtype.val h),
         fun ⟨y, σ, hσ⟩ => ⟨ρbar σ, Subtype.ext hσ⟩⟩
    exact ⟨e.symm⟩
  let S := 3 * W.Δ.natAbs
  have hS : 0 < S := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hWΔ)
  have h3S : 3 ∣ S := dvd_mul_right 3 _
  obtain ⟨M,hM,hSM,f,hneb,h1,hbad,hrec,htr⟩ :=
    hoct L c ρ hc_conj hdet_ρ hirred_ρ heq_range S hS h3S
  have h3M : 3 ∣ M := dvd_trans h3S hSM
  have htrace (p : ℕ) (hp : p.Prime) (hpM : ¬ p ∣ M) :
      ∃ z : Zw, Zw.toComplex z = (qExpansion 1 f).coeff p ∧
        Zw.mod3 z = (E.LFunction p : ZMod 3) := by
    have hpS : ¬ p ∣ S := fun hd => hpM (dvd_trans hd hSM)
    have hpΔ : ¬ (p : ℤ) ∣ W.Δ := fun hd =>
      hpS (dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp hd) 3)
    obtain ⟨P,hP,hpP,hur,σ,hσ,ht⟩ := hfrob_bar p hp hpS
    refine ⟨Matrix.trace (liftZw (ρbar σ)).1, ?_, ?_⟩
    · rw [htr p hp hpM P hP hpP hur σ hσ]
      exact (trace_liftComplex (ρbar σ)).symm
    · rw [trace_mod3_liftZw, ← hWE, hcount W hWΔ p hp hpΔ]
      simpa only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one] using ht
  have hpr (p : ℕ) (hp : p.Prime) (hpM : ¬ p ∣ M) :
      ∃ z : Zw, Zw.toComplex z = (qExpansion 1 f).coeff p := by
    obtain ⟨z,hz,_⟩ := htrace p hp hpM
    exact ⟨z,hz⟩
  choose z hz using coeff_lift M h3M (fun n => (qExpansion 1 f).coeff n) h1 hbad hpr hrec
  refine ⟨M,hM,h3M,f,fun n => (z n).a, fun n => -(z n).b,hneb,h1,?_,?_⟩
  · intro n
    exact (hz n).symm.trans (Zw.toComplex_eq (z n))
  · intro K p hp hpK
    have hpM : ¬ p ∣ M := fun hd =>
      hpK (dvd_trans hd (dvd_trans (dvd_mul_left M 3) (dvd_mul_right _ _)))
    refine ⟨?_,hrec p hp hpM⟩
    obtain ⟨t,ht,htmod⟩ := htrace p hp hpM
    have ht' : z p = t := Zw.toComplex_injective ((hz p).trans ht.symm)
    change (((z p).a - -(z p).b : ℤ) : ZMod 3) = _
    rw [sub_neg_eq_add, ht']
    exact htmod

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
