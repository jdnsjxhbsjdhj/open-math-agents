import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1`
(Langlands-Tunnell weight-1 modularity for globally minimal semistable integral Weierstrass curves
`W` whose 3-division polynomial `Ψ₃` has no rational root) to three classical components:

1. `H1`: Existence of the mod-3 Galois representation `ρ̄_{W,3} : Gal(L/ℚ) → GL₂(𝔽₃)` attached to
   the 3-torsion of `W`, irreducible on `𝔽₃²`, with cyclotomic determinant `χ_{-3}`, unramified
   outside `3 * N`, and matching Frobenius trace `a_p(W) mod 3` at all primes `p ∤ 3 * N`.
2. `H2`: Hecke dihedral weight-1 modularity (1926): every 2-dimensional odd irreducible complex
   Artin representation `ρ : Gal(L/ℚ) → GL₂(ℂ)` with determinant `χ_{-3}` and an index-2 subgroup
   on which `ρ` has abelian image corresponds to a normalized weight-1 cusp Hecke eigenform on
   `Γ₁(K)` (`3 ∣ K`) with nebentypus `χ_{-3}` and algebraic-integer `q`-expansion matching
   `tr(ρ(Frob_p))` at unramified primes `p ∤ K`.
3. `H3`: Langlands-Tunnell octahedral weight-1 modularity (1980-1981): every 2-dimensional odd
   irreducible complex Artin representation `ρ : Gal(L/ℚ) → GL₂(ℂ)` with determinant `χ_{-3}` and
   image isomorphic to `GL₂(𝔽₃)` (projective image `S₄`) corresponds to a normalized weight-1 cusp
   Hecke eigenform on `Γ₁(K)` (`3 ∣ K`) with nebentypus `χ_{-3}` and algebraic-integer
   `q`-expansion matching `tr(ρ(Frob_p))` at unramified primes `p ∤ K`.

Unconditionally in `main`, we prove:
- construction of the quadratic integer ring `ℤ[√(-2)]` with its injective integral embedding into
  `integralClosure ℤ ℂ` and surjective reduction modulo `(1 - √(-2))` onto `ZMod 3`;
- explicit faithful group representation `ι : GL₂(𝔽₃) ≃* G_Zw ↪ GL₂(ℂ)` preserving determinants
  (`det (ι g) = ±1` matching `det g ∈ (ZMod 3)ˣ`) and reducing traces modulo `(1 - √(-2))`;
- complete classification of all irreducible odd subgroups `G ≤ GL₂(𝔽₃)`: every such subgroup is
  non-abelian and either has a cyclic (hence abelian) subgroup of index 2 (`|G| ∈ {8, 16}`,
  dihedral) or equals all of `GL₂(𝔽₃)` (`|G| = 48`, octahedral);
- irreducibility of `ι|_G` over `ℂ` via the commutator identity `-I ∈ [G, G]`;
- Cohen-Seidenberg lying-over lift of `ker (mod (1 - √(-2)))` to a maximal ideal `I` of
  `integralClosure ℤ ℂ` containing `3`, yielding the required mod-`I` Hecke congruences.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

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

private noncomputable def toComplex : Zw →+* ℂ where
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

private lemma toComplex_injective : Function.Injective toComplex := by
  intro x y hxy
  have hre := congrArg Complex.re hxy
  have him := congrArg Complex.im hxy
  simp only [toComplex, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, wC,
    Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, zero_mul, mul_zero, one_mul, sub_zero, zero_add, add_zero] at hre him
  have ha : x.a = y.a := by exact_mod_cast hre
  have hsqrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hb_real : (x.b : ℝ) = (y.b : ℝ) := mul_right_cancel₀ hsqrt him
  have hb : x.b = y.b := by exact_mod_cast hb_real
  exact Zw.ext ha hb

private lemma isIntegral_toComplex (x : Zw) : IsIntegral ℤ (toComplex x) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 * x.a) * Polynomial.X +
      Polynomial.C (x.a ^ 2 + 2 * x.b ^ 2), ?_, ?_⟩
  · have hlt1 : (Polynomial.C (2 * x.a) * Polynomial.X : Polynomial ℤ).degree <
        (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
      refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      calc Polynomial.degree (Polynomial.C (2 * x.a)) + 1 ≤ 0 + 1 := by
            gcongr; exact Polynomial.degree_C_le
        _ < (2 : WithBot ℕ) := by decide
    have h1 : (Polynomial.X ^ 2 - Polynomial.C (2 * x.a) * Polynomial.X : Polynomial ℤ).Monic :=
      Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2) hlt1
    have hd : (Polynomial.X ^ 2 - Polynomial.C (2 * x.a) * Polynomial.X : Polynomial ℤ).degree = 2 := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt1, Polynomial.degree_X_pow]
      rfl
    refine h1.add_of_left ?_
    rw [hd]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C]
    simp only [eq_intCast, toComplex, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    push_cast
    linear_combination (x.b : ℂ) ^ 2 * wC_sq

private noncomputable def toIntClosure : Zw →+* (integralClosure ℤ ℂ).toSubring where
  toFun x := ⟨toComplex x, isIntegral_toComplex x⟩
  map_one' := by apply Subtype.ext; exact map_one toComplex
  map_mul' x y := by apply Subtype.ext; exact map_mul toComplex x y
  map_zero' := by apply Subtype.ext; exact map_zero toComplex
  map_add' x y := by apply Subtype.ext; exact map_add toComplex x y

private lemma toIntClosure_injective : Function.Injective toIntClosure := by
  intro x y h
  exact toComplex_injective (congrArg Subtype.val h)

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

private lemma mod3_surjective : Function.Surjective mod3 := by
  intro z
  refine ⟨⟨(z.val : ℤ), 0⟩, ?_⟩
  change (((z.val : ℤ) + 0 : ℤ) : ZMod 3) = z
  simp

private lemma mod3_three : mod3 (3 : Zw) = 0 := by decide

private lemma exists_maximal_ideal_over_mod3 :
    let R : Subring ℂ := (integralClosure ℤ ℂ).toSubring
    ∃ I : Ideal R, I.IsMaximal ∧ (3 : R) ∈ I ∧
      ∀ x : Zw, ∀ m : ℤ, mod3 x = (m : ZMod 3) → toIntClosure x - (m : R) ∈ I := by
  intro R
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Ideal Zw := RingHom.ker mod3
  have hP_max : P.IsMaximal := RingHom.ker_isMaximal_of_surjective mod3 mod3_surjective
  let _ : Algebra Zw R := toIntClosure.toAlgebra
  have hInt : Algebra.IsIntegral Zw R := by
    refine ⟨fun r => ?_⟩
    obtain ⟨p, hp_monic, hp_eval⟩ := r.2
    refine ⟨p.map (Int.castRingHom Zw), hp_monic.map (Int.castRingHom Zw), ?_⟩
    rw [Polynomial.eval₂_map]
    apply Subtype.ext
    have hcomp : ((algebraMap Zw R).comp (Int.castRingHom Zw)) = Int.castRingHom R := by
      ext; simp
    rw [hcomp]
    have hhom : R.subtype (Polynomial.eval₂ (Int.castRingHom R) r p) =
        Polynomial.eval₂ (R.subtype.comp (Int.castRingHom R)) (R.subtype r) p :=
      Polynomial.hom_eval₂ p (Int.castRingHom R) R.subtype r
    have hcomp2 : R.subtype.comp (Int.castRingHom R) = algebraMap ℤ ℂ := by
      ext; simp
    rw [hcomp2] at hhom
    exact hhom.trans hp_eval
  have hker : RingHom.ker (algebraMap Zw R) ≤ P := by
    have hbot : RingHom.ker (algebraMap Zw R) = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).mp toIntClosure_injective
    rw [hbot]
    exact bot_le
  obtain ⟨I, hI_max, hI_comap⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (R := Zw) (S := R) P hker
  refine ⟨I, hI_max, ?_, ?_⟩
  · have h3P : (3 : Zw) ∈ P := mod3_three
    have h3mem : (3 : Zw) ∈ I.comap (algebraMap Zw R) := by rwa [hI_comap]
    rw [Ideal.mem_comap, map_ofNat] at h3mem
    exact h3mem
  · intro x m hxm
    have hxP : x - (m : Zw) ∈ P := by
      change mod3 (x - (m : Zw)) = 0
      rw [map_sub, map_intCast, hxm, sub_self]
    have hxmem : x - (m : Zw) ∈ I.comap (algebraMap Zw R) := by rwa [hI_comap]
    rw [Ideal.mem_comap, map_sub, map_intCast] at hxmem
    exact hxmem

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

section GL2Classification

private def mulVec2F3 (X : Mat2F3) (v : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (X.1 * v.1 + X.2.1 * v.2, X.2.2.1 * v.1 + X.2.2.2 * v.2)

private def pow2F3 : Mat2F3 → ℕ → Mat2F3
  | _, 0 => matIF3
  | X, n + 1 => mul2F3 X (pow2F3 X n)

private def inv2F3 (X : Mat2F3) : Mat2F3 :=
  let d := det2F3 X
  (d * X.2.2.2, -d * X.2.1, -d * X.2.2.1, d * X.1)

private def f3TableList : List Mat2F3 := [
  (1, 0, 0, 1), (0, 1, 1, 1), (1, 0, 0, 2), (1, 1, 1, 2),
  (0, 1, 2, 2), (0, 2, 1, 2), (1, 2, 2, 0), (1, 1, 2, 1),
  (2, 2, 2, 0), (1, 2, 1, 1), (0, 2, 2, 1), (2, 0, 0, 2),
  (1, 2, 1, 0), (2, 1, 0, 2), (2, 0, 1, 2), (2, 2, 1, 0),
  (1, 1, 2, 0), (1, 2, 2, 2), (2, 1, 2, 0), (0, 2, 2, 2),
  (2, 0, 0, 1), (1, 0, 2, 2), (0, 2, 2, 0), (2, 1, 0, 1),
  (1, 2, 0, 2), (2, 0, 2, 1), (1, 1, 1, 0), (2, 2, 0, 1),
  (2, 0, 1, 1), (2, 1, 1, 0), (2, 2, 2, 1), (0, 2, 1, 1),
  (0, 1, 2, 1), (2, 2, 0, 2), (1, 0, 1, 1), (2, 0, 2, 2),
  (0, 2, 1, 0), (1, 2, 0, 1), (2, 1, 1, 1), (1, 0, 2, 1),
  (0, 1, 2, 0), (1, 1, 0, 1), (2, 2, 1, 2), (2, 1, 2, 2),
  (0, 1, 1, 2), (1, 0, 1, 2), (0, 1, 1, 0), (1, 1, 0, 2)]

private def f3Table (i : Fin 48) : Mat2F3 := f3TableList.getD i.1 matIF3

private lemma red2_tableZw_eq_f3Table : ∀ i : Fin 48, red2 (tableZw i) = f3Table i := by
  decide +kernel

private def equivFin48 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ≃ Fin 48 where
  toFun g := redToIdx (ofMat g.1)
  invFun i := redHom ⟨glTable i, glTable_mem_G_Zw i⟩
  left_inv g := by
    apply Units.ext
    rw [redHom_glTable_val]
    have hdet : det2F3 (ofMat g.1) ≠ 0 := by
      rw [← det_toMat_F3, toMat_ofMat]
      exact ((Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit).ne_zero
    have hrr := red_idx_right (ofMat g.1).1 (ofMat g.1).2.1 (ofMat g.1).2.2.1 (ofMat g.1).2.2.2 hdet
    change toMat (red2 (tableZw (redToIdx (ofMat g.1)))) = g.1
    rw [hrr, toMat_ofMat]
  right_inv i := by
    change redToIdx (ofMat (redHom ⟨glTable i, glTable_mem_G_Zw i⟩).1) = i
    rw [redHom_glTable_val, ofMat_toMat, red_idx_left]

private lemma finite_GL2F3 : Finite (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :=
  Finite.of_equiv (Fin 48) equivFin48.symm

private lemma natCard_GL2F3 : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 48 := by
  rw [Nat.card_congr equivFin48, Nat.card_fin]

private lemma toMat_pow2F3 (X : Mat2F3) (n : ℕ) : toMat (pow2F3 X n) = (toMat X) ^ n := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  | succ k ih =>
    rw [pow_succ', pow2F3, toMat_mul2F3, ih]

private lemma ofMat_one_F3 : ofMat (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) = matIF3 := rfl

private lemma ofMat_inv_F3 (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    ofMat (g⁻¹).1 = inv2F3 (ofMat g.1) := by
  have hmul : toMat (inv2F3 (ofMat g.1)) * g.1 = 1 := by
    have hdet : det2F3 (ofMat g.1) * det2F3 (ofMat g.1) = 1 := by
      have hd0 : det2F3 (ofMat g.1) ≠ 0 := by
        rw [← det_toMat_F3, toMat_ofMat]
        exact ((Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit).ne_zero
      have hz : ∀ d : ZMod 3, d ≠ 0 → d * d = 1 := by decide
      exact hz (det2F3 (ofMat g.1)) hd0
    rw [← toMat_ofMat g.1, ← toMat_mul2F3]
    ext i j
    fin_cases i <;> fin_cases j
    · change det2F3 (ofMat g.1) * g.1 1 1 * g.1 0 0 + -(det2F3 (ofMat g.1)) * g.1 0 1 * g.1 1 0 = 1
      have : det2F3 (ofMat g.1) * g.1 1 1 * g.1 0 0 + -(det2F3 (ofMat g.1)) * g.1 0 1 * g.1 1 0 =
          det2F3 (ofMat g.1) * det2F3 (ofMat g.1) := by
        simp [det2F3, ofMat]; ring
      rw [this, hdet]
    · change det2F3 (ofMat g.1) * g.1 1 1 * g.1 0 1 + -(det2F3 (ofMat g.1)) * g.1 0 1 * g.1 1 1 = 0
      ring
    · change -(det2F3 (ofMat g.1)) * g.1 1 0 * g.1 0 0 + det2F3 (ofMat g.1) * g.1 0 0 * g.1 1 0 = 0
      ring
    · change -(det2F3 (ofMat g.1)) * g.1 1 0 * g.1 0 1 + det2F3 (ofMat g.1) * g.1 0 0 * g.1 1 1 = 1
      have : -(det2F3 (ofMat g.1)) * g.1 1 0 * g.1 0 1 + det2F3 (ofMat g.1) * g.1 0 0 * g.1 1 1 =
          det2F3 (ofMat g.1) * det2F3 (ofMat g.1) := by
        simp [det2F3, ofMat]; ring
      rw [this, hdet]
  have hEq : (g⁻¹).1 = toMat (inv2F3 (ofMat g.1)) := by
    have := congrArg (fun M => M * (g⁻¹).1) hmul
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Matrix.one_mul] at this
    exact this.symm
  rw [hEq, ofMat_toMat]

private def allZMod3 : List (ZMod 3) := [0, 1, 2]

private lemma mem_allZMod3 (a : ZMod 3) : a ∈ allZMod3 := by
  fin_cases a
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

private def checkCommOddInv : Bool :=
  (List.finRange 48).all fun i =>
    !(decide (mul2F3 (f3Table i) (f3Table i) = matIF3 ∧ det2F3 (f3Table i) = 2)) ||
    allZMod3.any fun v1 => allZMod3.any fun v2 =>
      decide ((v1, v2) ≠ (0, 0)) &&
      (List.finRange 48).all fun j =>
        !(decide (mul2F3 (f3Table j) (f3Table i) = mul2F3 (f3Table i) (f3Table j))) ||
        allZMod3.any fun a => decide (mulVec2F3 (f3Table j) (v1, v2) = (a * v1, a * v2))

private lemma checkCommOddInv_true : checkCommOddInv = true := by decide +kernel

private lemma f3_commute_odd_involution :
    ∀ i : Fin 48,
      mul2F3 (f3Table i) (f3Table i) = matIF3 → det2F3 (f3Table i) = 2 →
      ∃ v : ZMod 3 × ZMod 3, v ≠ (0, 0) ∧
        ∀ j : Fin 48, mul2F3 (f3Table j) (f3Table i) = mul2F3 (f3Table i) (f3Table j) →
          ∃ a : ZMod 3, mulVec2F3 (f3Table j) v = (a * v.1, a * v.2) := by
  intro i hi2 hidet
  have h := checkCommOddInv_true
  simp only [checkCommOddInv, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true] at h
  rcases h i trivial with hbad | ⟨v1, _, v2, _, hv0, hj⟩
  · exact absurd ⟨hi2, hidet⟩ hbad
  · refine ⟨(v1, v2), hv0, fun j hcomm => ?_⟩
    rcases hj j trivial with hbad | ⟨a, _, ha⟩
    · exact absurd hcomm hbad
    · exact ⟨a, ha⟩

private def checkOrd3Line : Bool :=
  (List.finRange 48).all fun i =>
    !(decide (f3Table i ≠ matIF3 ∧ pow2F3 (f3Table i) 3 = matIF3)) ||
    allZMod3.any fun v1 => allZMod3.any fun v2 =>
      decide ((v1, v2) ≠ (0, 0) ∧ mulVec2F3 (f3Table i) (v1, v2) = (v1, v2)) &&
      allZMod3.all fun w1 => allZMod3.all fun w2 =>
        !(decide (mulVec2F3 (f3Table i) (w1, w2) = (w1, w2))) ||
        allZMod3.any fun a => decide ((w1, w2) = (a * v1, a * v2))

private lemma checkOrd3Line_true : checkOrd3Line = true := by decide +kernel

private lemma f3_ord3_unique_line :
    ∀ i : Fin 48,
      f3Table i ≠ matIF3 → pow2F3 (f3Table i) 3 = matIF3 →
      ∃ v : ZMod 3 × ZMod 3, v ≠ (0, 0) ∧
        mulVec2F3 (f3Table i) v = v ∧
        ∀ w : ZMod 3 × ZMod 3, mulVec2F3 (f3Table i) w = w →
          ∃ a : ZMod 3, w = (a * v.1, a * v.2) := by
  intro i hi1 hi3
  have h := checkOrd3Line_true
  simp only [checkOrd3Line, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true] at h
  rcases h i trivial with hbad | ⟨v1, _, v2, _, ⟨hv0, hvfix⟩, hw⟩
  · exact absurd ⟨hi1, hi3⟩ hbad
  · refine ⟨(v1, v2), hv0, hvfix, fun w hwf => ?_⟩
    rcases hw w.1 (mem_allZMod3 w.1) w.2 (mem_allZMod3 w.2) with hbad | ⟨a, _, ha⟩
    · exact absurd hwf hbad
    · exact ⟨a, ha⟩

private def u0F3 : Mat2F3 := (1, 1, 0, 1)

private lemma f3_ord3_conj_u0 :
    ∀ i : Fin 48,
      f3Table i ≠ matIF3 → pow2F3 (f3Table i) 3 = matIF3 →
      ∃ k : Fin 48, mul2F3 (mul2F3 (f3Table k) (f3Table i)) (inv2F3 (f3Table k)) = u0F3 := by
  decide +kernel

private lemma f3_u0_gen_SL2 :
    ∀ j : Fin 48,
      f3Table j ≠ matIF3 → pow2F3 (f3Table j) 3 = matIF3 →
      f3Table j ≠ u0F3 → f3Table j ≠ mul2F3 u0F3 u0F3 →
      ∀ s : Fin 48, det2F3 (f3Table s) = 1 →
        ∃ a b c d : Fin 3,
          f3Table s = mul2F3 (mul2F3 (mul2F3 (pow2F3 u0F3 a.1) (pow2F3 (f3Table j) b.1))
            (pow2F3 u0F3 c.1)) (pow2F3 (f3Table j) d.1) := by
  decide +kernel

private lemma f3_det2_ord2_or_ord8 :
    ∀ i : Fin 48, det2F3 (f3Table i) = 2 →
      pow2F3 (f3Table i) 2 = matIF3 ∨
      (pow2F3 (f3Table i) 8 = matIF3 ∧ pow2F3 (f3Table i) 4 ≠ matIF3) := by
  decide +kernel

private lemma f3_sl2_pow8_count :
    (Finset.univ.filter fun i : Fin 48 =>
      det2F3 (f3Table i) = 1 ∧ pow2F3 (f3Table i) 8 = matIF3).card = 8 := by
  decide +kernel

private def checkCommOrd4 : Bool :=
  (List.finRange 48).all fun i =>
    !(decide (pow2F3 (f3Table i) 4 = matIF3 ∧ pow2F3 (f3Table i) 2 ≠ matIF3)) ||
    (List.finRange 48).all fun j =>
      !(decide (mul2F3 (f3Table j) (f3Table i) ≠ mul2F3 (f3Table i) (f3Table j) ∧
        (mul2F3 (mul2F3 (f3Table j) (f3Table i)) (inv2F3 (f3Table j)) = f3Table i ∨
         mul2F3 (mul2F3 (f3Table j) (f3Table i)) (inv2F3 (f3Table j)) = pow2F3 (f3Table i) 3))) ||
      decide (mul2F3 (mul2F3 (f3Table j) (f3Table i)) (mul2F3 (inv2F3 (f3Table j)) (inv2F3 (f3Table i))) =
        matNegIF3)

private lemma checkCommOrd4_true : checkCommOrd4 = true := by decide +kernel

private lemma f3_comm_ord4 :
    ∀ i j : Fin 48,
      pow2F3 (f3Table i) 4 = matIF3 → pow2F3 (f3Table i) 2 ≠ matIF3 →
      mul2F3 (f3Table j) (f3Table i) ≠ mul2F3 (f3Table i) (f3Table j) →
      (mul2F3 (mul2F3 (f3Table j) (f3Table i)) (inv2F3 (f3Table j)) = f3Table i ∨
       mul2F3 (mul2F3 (f3Table j) (f3Table i)) (inv2F3 (f3Table j)) = pow2F3 (f3Table i) 3) →
      mul2F3 (mul2F3 (f3Table j) (f3Table i)) (mul2F3 (inv2F3 (f3Table j)) (inv2F3 (f3Table i))) =
        matNegIF3 := by
  intro i j hi4 hi2 hnc hconj
  have h := checkCommOrd4_true
  simp only [checkCommOrd4, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  rcases h i trivial with hbad | hj
  · exact absurd ⟨hi4, hi2⟩ hbad
  · rcases hj j trivial with hbad | hok
    · exact absurd ⟨hnc, hconj⟩ hbad
    · exact hok

private def checkCommOrd8 : Bool :=
  (List.finRange 48).all fun i =>
    !(decide (pow2F3 (f3Table i) 8 = matIF3 ∧ pow2F3 (f3Table i) 4 ≠ matIF3)) ||
    (List.finRange 48).all fun j =>
      !(decide (mul2F3 (f3Table j) (f3Table i) ≠ mul2F3 (f3Table i) (f3Table j)) &&
        (List.finRange 8).any fun k =>
          decide (mul2F3 (mul2F3 (f3Table j) (f3Table i)) (inv2F3 (f3Table j)) =
            pow2F3 (f3Table i) k.1)) ||
      decide (mul2F3 (mul2F3 (f3Table j) (f3Table i)) (mul2F3 (inv2F3 (f3Table j)) (inv2F3 (f3Table i))) =
          matNegIF3 ∨
        mul2F3 (mul2F3 (f3Table j) (pow2F3 (f3Table i) 2))
          (mul2F3 (inv2F3 (f3Table j)) (inv2F3 (pow2F3 (f3Table i) 2))) = matNegIF3)

private lemma checkCommOrd8_true : checkCommOrd8 = true := by decide +kernel

private lemma f3_comm_ord8 :
    ∀ i j : Fin 48,
      pow2F3 (f3Table i) 8 = matIF3 → pow2F3 (f3Table i) 4 ≠ matIF3 →
      mul2F3 (f3Table j) (f3Table i) ≠ mul2F3 (f3Table i) (f3Table j) →
      (∃ k : Fin 8, mul2F3 (mul2F3 (f3Table j) (f3Table i)) (inv2F3 (f3Table j)) = pow2F3 (f3Table i) k.1) →
      mul2F3 (mul2F3 (f3Table j) (f3Table i)) (mul2F3 (inv2F3 (f3Table j)) (inv2F3 (f3Table i))) = matNegIF3 ∨
      mul2F3 (mul2F3 (f3Table j) (pow2F3 (f3Table i) 2))
        (mul2F3 (inv2F3 (f3Table j)) (inv2F3 (pow2F3 (f3Table i) 2))) = matNegIF3 := by
  intro i j hi8 hi4 hnc ⟨k, hk⟩
  have h := checkCommOrd8_true
  simp only [checkCommOrd8, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq,
    List.any_eq_false] at h
  rcases h i trivial with hbad | hj
  · exact absurd ⟨hi8, hi4⟩ hbad
  · rcases hj j trivial with (hbad | hno) | hok
    · exact absurd hnc hbad
    · exact absurd hk (hno k trivial)
    · exact hok

private lemma ofMat_eq_f3Table (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    ∃ i : Fin 48, ofMat g.1 = f3Table i := by
  refine ⟨redToIdx (ofMat g.1), ?_⟩
  have hdet : det2F3 (ofMat g.1) ≠ 0 := by
    rw [← det_toMat_F3, toMat_ofMat]
    exact ((Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit).ne_zero
  rw [← red2_tableZw_eq_f3Table]
  exact (red_idx_right (ofMat g.1).1 (ofMat g.1).2.1 (ofMat g.1).2.2.1 (ofMat g.1).2.2.2 hdet).symm

private lemma gl_of_f3Table (i : Fin 48) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3), ofMat g.1 = f3Table i := by
  refine ⟨redHom ⟨glTable i, glTable_mem_G_Zw i⟩, ?_⟩
  rw [redHom_glTable_val, ofMat_toMat, red2_tableZw_eq_f3Table]

private lemma gl_nonabelian_of_irred_odd
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))
    (hirred : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ g ∈ G, ∀ a : ZMod 3, g.1.mulVec v ≠ a • v)
    (c : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) (hcG : c ∈ G)
    (hc2 : c * c = 1) (hcdet : Matrix.det c.1 = 2) :
    ∃ g ∈ G, ∃ h ∈ G, g * h ≠ h * g := by
  by_contra hab
  push Not at hab
  obtain ⟨ic, hic⟩ := ofMat_eq_f3Table c
  have hic2 : mul2F3 (f3Table ic) (f3Table ic) = matIF3 := by
    rw [← hic]
    have h1 : toMat (mul2F3 (ofMat c.1) (ofMat c.1)) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
      rw [toMat_mul2F3, toMat_ofMat]
      exact congrArg Units.val hc2
    simpa [ofMat_toMat, ofMat_one_F3] using congrArg ofMat h1
  have hicdet : det2F3 (f3Table ic) = 2 := by
    rw [← hic, ← det_toMat_F3, toMat_ofMat, hcdet]
  obtain ⟨v, hv0, hvfix⟩ := f3_commute_odd_involution ic hic2 hicdet
  let vvec : Fin 2 → ZMod 3 := ![v.1, v.2]
  have hvvec0 : vvec ≠ 0 := by
    intro h0
    apply hv0
    exact Prod.ext (congrFun h0 0) (congrFun h0 1)
  obtain ⟨g, hgG, hgnofix⟩ := hirred vvec hvvec0
  obtain ⟨ig, hig⟩ := ofMat_eq_f3Table g
  have hcomm : mul2F3 (f3Table ig) (f3Table ic) = mul2F3 (f3Table ic) (f3Table ig) := by
    rw [← hig, ← hic]
    have h1 : toMat (mul2F3 (ofMat g.1) (ofMat c.1)) = toMat (mul2F3 (ofMat c.1) (ofMat g.1)) := by
      rw [toMat_mul2F3, toMat_mul2F3, toMat_ofMat, toMat_ofMat]
      exact congrArg Units.val (hab g hgG c hcG)
    simpa [ofMat_toMat] using congrArg ofMat h1
  obtain ⟨a, ha⟩ := hvfix ig hcomm
  apply hgnofix a
  ext k
  fin_cases k
  · have h1 := congrArg Prod.fst ha
    rw [← hig] at h1
    simpa [vvec, mulVec2F3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ofMat] using h1
  · have h2 := congrArg Prod.snd ha
    rw [← hig] at h2
    simpa [vvec, mulVec2F3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ofMat] using h2

private lemma gl_eq_top_of_ord3
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))
    (hirred : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ g ∈ G, ∀ a : ZMod 3, g.1.mulVec v ≠ a • v)
    (c : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) (hcG : c ∈ G) (hcdet : Matrix.det c.1 = 2)
    (u : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) (huG : u ∈ G) (hu1 : u ≠ 1) (hu3 : u ^ 3 = 1) :
    G = ⊤ := by
  obtain ⟨iu, hiu⟩ := ofMat_eq_f3Table u
  have hiu1 : f3Table iu ≠ matIF3 := by
    intro h
    apply hu1
    apply Units.ext
    have h1 : toMat (ofMat u.1) = toMat matIF3 := by rw [hiu, h]
    rw [toMat_ofMat] at h1
    exact h1.trans (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have hiu3 : pow2F3 (f3Table iu) 3 = matIF3 := by
    rw [← hiu]
    have h1 : toMat (pow2F3 (ofMat u.1) 3) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
      rw [toMat_pow2F3, toMat_ofMat]
      exact congrArg Units.val hu3
    simpa [ofMat_toMat, ofMat_one_F3] using congrArg ofMat h1
  obtain ⟨v, hv0, hvfix, hvuniq⟩ := f3_ord3_unique_line iu hiu1 hiu3
  let vvec : Fin 2 → ZMod 3 := ![v.1, v.2]
  have hvvec0 : vvec ≠ 0 := by
    intro h0; apply hv0
    exact Prod.ext (congrFun h0 0) (congrFun h0 1)
  have hufix : u.1.mulVec vvec = vvec := by
    ext k; fin_cases k
    · have h1 := congrArg Prod.fst hvfix
      rw [← hiu] at h1
      simpa [vvec, mulVec2F3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ofMat] using h1
    · have h2 := congrArg Prod.snd hvfix
      rw [← hiu] at h2
      simpa [vvec, mulVec2F3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ofMat] using h2
  obtain ⟨g, hgG, hgnofix⟩ := hirred vvec hvvec0
  let u' : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) := g * u * g⁻¹
  have hu'G : u' ∈ G := G.mul_mem (G.mul_mem hgG huG) (G.inv_mem hgG)
  have hu'3 : u' ^ 3 = 1 := by
    simp only [u', conj_pow, hu3, mul_one, mul_inv_cancel]
  have hu'1 : u' ≠ 1 := by
    intro h
    apply hu1
    have hgu : g * u = g := by
      calc g * u = u' * g := by simp only [u']; group
        _ = 1 * g := by rw [h]
        _ = g := one_mul g
    exact mul_left_cancel (hgu.trans (mul_one g).symm)
  have hu'_ne_u : u' ≠ u := by
    intro h
    have hmulv : u.1.mulVec (g.1.mulVec vvec) = g.1.mulVec vvec := by
      have hcomm : u * g = g * u := by
        calc u * g = u' * g := by rw [h]
          _ = g * u := by simp only [u']; group
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, hcomm, Units.val_mul, ← Matrix.mulVec_mulVec, hufix]
    have hgv2 : mulVec2F3 (f3Table iu) (g.1.mulVec vvec 0, g.1.mulVec vvec 1) =
        (g.1.mulVec vvec 0, g.1.mulVec vvec 1) := by
      rw [← hiu]
      apply Prod.ext
      · simpa [mulVec2F3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ofMat] using congrFun hmulv 0
      · simpa [mulVec2F3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ofMat] using congrFun hmulv 1
    obtain ⟨a, ha⟩ := hvuniq _ hgv2
    apply hgnofix a
    ext k; fin_cases k
    · exact congrArg Prod.fst ha
    · exact congrArg Prod.snd ha
  have hu'_ne_u2 : u' ≠ u * u := by
    intro h
    have hmulv : (u * u).1.mulVec (g.1.mulVec vvec) = g.1.mulVec vvec := by
      have hcomm : (u * u) * g = g * u := by
        calc (u * u) * g = u' * g := by rw [h]
          _ = g * u := by simp only [u']; group
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, hcomm, Units.val_mul, ← Matrix.mulVec_mulVec, hufix]
    have hmulv1 : u.1.mulVec (g.1.mulVec vvec) = g.1.mulVec vvec := by
      have hu3eq : u * (u * u) = 1 := by simpa [pow_succ, pow_zero, mul_assoc] using hu3
      have := congrArg (fun w => u.1.mulVec w) hmulv
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, hu3eq, Units.val_one, Matrix.one_mulVec] at this
      exact this.symm
    have hgv2 : mulVec2F3 (f3Table iu) (g.1.mulVec vvec 0, g.1.mulVec vvec 1) =
        (g.1.mulVec vvec 0, g.1.mulVec vvec 1) := by
      rw [← hiu]
      apply Prod.ext
      · simpa [mulVec2F3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ofMat] using congrFun hmulv1 0
      · simpa [mulVec2F3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ofMat] using congrFun hmulv1 1
    obtain ⟨a, ha⟩ := hvuniq _ hgv2
    apply hgnofix a
    ext k; fin_cases k
    · exact congrArg Prod.fst ha
    · exact congrArg Prod.snd ha
  obtain ⟨kh, hkh⟩ := f3_ord3_conj_u0 iu hiu1 hiu3
  obtain ⟨h, hh⟩ := gl_of_f3Table kh
  have hhu : ofMat (h * u * h⁻¹).1 = u0F3 := by
    have h1 : toMat (mul2F3 (mul2F3 (f3Table kh) (f3Table iu)) (inv2F3 (f3Table kh))) =
        (h * u * h⁻¹).1 := by
      rw [← hh, ← hiu, ← ofMat_inv_F3, toMat_mul2F3, toMat_mul2F3, toMat_ofMat, toMat_ofMat,
        toMat_ofMat]
      simp [Matrix.mul_assoc]
    rw [hkh] at h1
    rw [← h1, ofMat_toMat]
  let v' : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) := h * u' * h⁻¹
  obtain ⟨jv, hjv⟩ := ofMat_eq_f3Table v'
  have hjv1 : f3Table jv ≠ matIF3 := by
    intro h0
    apply hu'1
    have hv1 : v' = 1 := by
      apply Units.ext
      have := congrArg toMat (hjv.trans h0)
      rw [toMat_ofMat] at this
      exact this.trans (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    calc u' = h⁻¹ * v' * h := by simp only [v']; group
      _ = 1 := by rw [hv1]; group
  have hjv3 : pow2F3 (f3Table jv) 3 = matIF3 := by
    rw [← hjv]
    have hv'3 : v' ^ 3 = 1 := by simp [v', conj_pow, hu'3]
    have h1 : toMat (pow2F3 (ofMat v'.1) 3) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
      rw [toMat_pow2F3, toMat_ofMat]
      exact congrArg Units.val hv'3
    simpa [ofMat_toMat, ofMat_one_F3] using congrArg ofMat h1
  have hjv_ne_u0 : f3Table jv ≠ u0F3 := by
    intro h0
    apply hu'_ne_u
    have heq : v' = h * u * h⁻¹ := by
      apply Units.ext
      have := congrArg toMat ((hjv.trans h0).trans hhu.symm)
      simpa [toMat_ofMat] using this
    calc u' = h⁻¹ * v' * h := by simp only [v']; group
      _ = h⁻¹ * (h * u * h⁻¹) * h := by rw [heq]
      _ = u := by group
  have hjv_ne_u02 : f3Table jv ≠ mul2F3 u0F3 u0F3 := by
    intro h0
    apply hu'_ne_u2
    have hhu2 : ofMat (h * (u * u) * h⁻¹).1 = mul2F3 u0F3 u0F3 := by
      have h1 : (h * (u * u) * h⁻¹).1 = toMat (mul2F3 u0F3 u0F3) := by
        rw [toMat_mul2F3, ← hhu, toMat_ofMat]
        have : h * (u * u) * h⁻¹ = (h * u * h⁻¹) * (h * u * h⁻¹) := by group
        rw [this, Units.val_mul]
      rw [h1, ofMat_toMat]
    have heq : v' = h * (u * u) * h⁻¹ := by
      apply Units.ext
      have := congrArg toMat ((hjv.trans h0).trans hhu2.symm)
      simpa [toMat_ofMat] using this
    calc u' = h⁻¹ * v' * h := by simp only [v']; group
      _ = h⁻¹ * (h * (u * u) * h⁻¹) * h := by rw [heq]
      _ = u * u := by group
  have hSL_mem : ∀ s : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3), Matrix.det s.1 = 1 → s ∈ G := by
    intro s hsdet
    let s' := h * s * h⁻¹
    obtain ⟨is', his'⟩ := ofMat_eq_f3Table s'
    have his'det : det2F3 (f3Table is') = 1 := by
      rw [← his', ← det_toMat_F3, toMat_ofMat]
      have hdet_inv : Matrix.det (h⁻¹).1 = (Matrix.det h.1)⁻¹ := by
        have hmul : Matrix.det h.1 * Matrix.det (h⁻¹).1 = 1 := by
          rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
        exact eq_inv_of_mul_eq_one_right hmul
      simp only [s', Units.val_mul, Matrix.det_mul, hsdet, mul_one, hdet_inv]
      exact mul_inv_cancel₀ (((Matrix.isUnit_iff_isUnit_det h.1).mp h.isUnit).ne_zero)
    obtain ⟨a, b, c0, d, hword⟩ := f3_u0_gen_SL2 jv hjv1 hjv3 hjv_ne_u0 hjv_ne_u02 is' his'det
    have hs'_eq : s' = (h * u * h⁻¹) ^ a.1 * v' ^ b.1 * (h * u * h⁻¹) ^ c0.1 * v' ^ d.1 := by
      apply Units.ext
      have h1 := congrArg toMat (his'.trans hword)
      rw [toMat_ofMat, toMat_mul2F3, toMat_mul2F3, toMat_mul2F3,
        toMat_pow2F3, toMat_pow2F3, toMat_pow2F3, toMat_pow2F3,
        ← hhu, ← hjv, toMat_ofMat, toMat_ofMat] at h1
      calc s'.1 = (h * u * h⁻¹).1 ^ a.1 * v'.1 ^ b.1 * (h * u * h⁻¹).1 ^ c0.1 * v'.1 ^ d.1 := h1
        _ = ((h * u * h⁻¹) ^ a.1 * v' ^ b.1 * (h * u * h⁻¹) ^ c0.1 * v' ^ d.1).1 := by
          simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    have hs_eq : s = u ^ a.1 * u' ^ b.1 * u ^ c0.1 * u' ^ d.1 := by
      have hconj : h * (u ^ a.1 * u' ^ b.1 * u ^ c0.1 * u' ^ d.1) * h⁻¹ = s' := by
        rw [hs'_eq]
        have h1 : (h * u * h⁻¹) ^ a.1 = h * u ^ a.1 * h⁻¹ := by rw [conj_pow]
        have h2 : v' ^ b.1 = h * u' ^ b.1 * h⁻¹ := by simp only [v', conj_pow]
        have h3 : (h * u * h⁻¹) ^ c0.1 = h * u ^ c0.1 * h⁻¹ := by rw [conj_pow]
        have h4 : v' ^ d.1 = h * u' ^ d.1 * h⁻¹ := by simp only [v', conj_pow]
        rw [h1, h2, h3, h4]
        group
      calc s = h⁻¹ * s' * h := by simp only [s']; group
        _ = h⁻¹ * (h * (u ^ a.1 * u' ^ b.1 * u ^ c0.1 * u' ^ d.1) * h⁻¹) * h := by rw [← hconj]
        _ = u ^ a.1 * u' ^ b.1 * u ^ c0.1 * u' ^ d.1 := by group
    rw [hs_eq]
    exact G.mul_mem (G.mul_mem (G.mul_mem (G.pow_mem huG a.1) (G.pow_mem hu'G b.1))
      (G.pow_mem huG c0.1)) (G.pow_mem hu'G d.1)
  rw [eq_top_iff]
  intro x _
  have hxdet : Matrix.det x.1 = 1 ∨ Matrix.det x.1 = 2 := by
    have h0 : Matrix.det x.1 ≠ 0 := ((Matrix.isUnit_iff_isUnit_det x.1).mp x.isUnit).ne_zero
    have hz : ∀ d : ZMod 3, d ≠ 0 → d = 1 ∨ d = 2 := by decide
    exact hz (Matrix.det x.1) h0
  rcases hxdet with h1 | h2
  · exact hSL_mem x h1
  · have hcx : Matrix.det (c * x).1 = 1 := by
      rw [Units.val_mul, Matrix.det_mul, hcdet, h2]
      decide
    have hmem : c * x ∈ G := hSL_mem (c * x) hcx
    have : x = c⁻¹ * (c * x) := by group
    rw [this]
    exact G.mul_mem (G.inv_mem hcG) hmem

private lemma dvd_four_cases {n : ℕ} (h : n ∣ 4) : n = 1 ∨ n = 2 ∨ n = 4 := by
  have hle : n ≤ 4 := Nat.le_of_dvd (by decide) h
  interval_cases n <;> simp_all

private lemma dvd_eight_cases {n : ℕ} (h : n ∣ 8) : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
  have hle : n ≤ 8 := Nat.le_of_dvd (by decide) h
  interval_cases n <;> simp_all

private lemma dvd_sixteen_cases {n : ℕ} (h : n ∣ 16) :
    n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
  have hle : n ≤ 16 := Nat.le_of_dvd (by decide) h
  interval_cases n <;> simp_all

private lemma isCyclic_comm {H : Type*} [Group H] [IsCyclic H] (x y : H) : x * y = y * x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  obtain ⟨m, rfl⟩ := hg x
  obtain ⟨n, rfl⟩ := hg y
  rw [← zpow_add, ← zpow_add, add_comm]

private lemma orderOf_conj_eq {H : Type*} [Group H] (y x : H) :
    orderOf (y * x * y⁻¹) = orderOf x := by
  simpa [MulAut.conj_apply] using (MulAut.conj y).orderOf_eq x

private lemma pow_eq_one_of_orderOf {H : Type*} [Group H] {z : H} {n : ℕ} (h : orderOf z = n) :
    z ^ n = 1 := by
  rw [← h]
  exact pow_orderOf_eq_one z

private lemma exists_noncomm_of_index_two_cyclic {H : Type*} [Group H] [Finite H]
    (x : H) (hidx : (Subgroup.zpowers x).index = 2)
    (hnonab : ∃ g h : H, g * h ≠ h * g) :
    ∃ y : H, y * x ≠ x * y := by
  classical
  let A : Subgroup H := Subgroup.zpowers x
  have : A.Normal := Subgroup.normal_of_index_eq_two hidx
  by_contra hcx
  push Not at hcx
  obtain ⟨g, h, hne⟩ := hnonab
  have hcentral : ∀ a ∈ A, ∀ y : H, y * a = a * y := by
    rintro a ⟨m, rfl⟩ y
    exact Commute.zpow_right (hcx y) m
  have h1 : ∀ y : H, y ∈ A ∨ ∃ a ∈ A, y = g * a := by
    intro y
    by_cases hgA : g ∈ A
    · exfalso; exact hne (hcentral g hgA h).symm
    · by_cases hyA : y ∈ A
      · exact Or.inl hyA
      · right
        have hcard2 : Nat.card (H ⧸ A) = 2 := by
          rw [← Subgroup.index_eq_card]; exact hidx
        have hne1 : (QuotientGroup.mk y : H ⧸ A) ≠ 1 := by
          rwa [ne_eq, QuotientGroup.eq_one_iff]
        have hne2 : (QuotientGroup.mk g : H ⧸ A) ≠ 1 := by
          rwa [ne_eq, QuotientGroup.eq_one_iff]
        have : Fintype (H ⧸ A) := Fintype.ofFinite (H ⧸ A)
        have hfin : Fintype.card (H ⧸ A) = 2 := by
          rw [← Nat.card_eq_fintype_card]; exact hcard2
        have hsame : (QuotientGroup.mk y : H ⧸ A) = QuotientGroup.mk g := by
          by_contra hq12
          have h3 : ({1, QuotientGroup.mk y, QuotientGroup.mk g} : Finset (H ⧸ A)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hq12]
            · simp [hne1.symm, hne2.symm]
          have hle : ({1, QuotientGroup.mk y, QuotientGroup.mk g} : Finset (H ⧸ A)).card ≤
              Fintype.card (H ⧸ A) := Finset.card_le_univ _
          omega
        have hmem : g⁻¹ * y ∈ A := (QuotientGroup.eq).mp hsame.symm
        exact ⟨g⁻¹ * y, hmem, by group⟩
  rcases h1 h with hhA | ⟨a, haA, hha⟩
  · exact hne (hcentral h hhA g)
  · apply hne
    rw [hha]
    calc g * (g * a) = g * (a * g) := by rw [hcentral a haA g]
      _ = (g * a) * g := by group

private lemma gl_card8_case
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))
    (h8 : Nat.card G = 8)
    (hnonab : ∃ g ∈ G, ∃ h ∈ G, g * h ≠ h * g) :
    (∃ g ∈ G, ∃ h ∈ G, g * h * g⁻¹ * h⁻¹ = (-1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) ∧
    (∃ A : Subgroup G, A.index = 2 ∧ ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) := by
  have : Finite (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := finite_GL2F3
  have : Finite G := Subtype.finite
  have hex : ∃ x : G, orderOf x = 4 := by
    by_contra hno4
    push Not at hno4
    have hno8 : ∀ x : G, orderOf x ≠ 8 := by
      intro x hx8
      have : IsCyclic G := isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x, by rw [h8]; exact hx8⟩
      obtain ⟨g, hg, h, hh, hne⟩ := hnonab
      exact hne (congrArg Subtype.val (isCyclic_comm (⟨g, hg⟩ : G) ⟨h, hh⟩))
    have hexp2 : ∀ z : G, z * z = 1 := by
      intro z
      have hdz : orderOf z ∣ 8 := by rw [← h8]; exact orderOf_dvd_natCard z
      have hne4 := hno4 z
      have hne8 := hno8 z
      rcases dvd_eight_cases hdz with h1 | h2 | h4 | h8'
      · simp [orderOf_eq_one_iff.mp h1]
      · have hsq : z ^ 2 = 1 := pow_eq_one_of_orderOf h2
        simpa [sq] using hsq
      · exact absurd h4 hne4
      · exact absurd h8' hne8
    have hinv : ∀ z : G, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (hexp2 z)
    obtain ⟨g, hg, h, hh, hne⟩ := hnonab
    apply hne
    have heq : (⟨g, hg⟩ : G) * ⟨h, hh⟩ = ⟨h, hh⟩ * ⟨g, hg⟩ := by
      calc (⟨g, hg⟩ : G) * ⟨h, hh⟩ = ((⟨g, hg⟩ : G) * ⟨h, hh⟩)⁻¹ := (hinv _).symm
        _ = (⟨h, hh⟩ : G)⁻¹ * (⟨g, hg⟩ : G)⁻¹ := mul_inv_rev _ _
        _ = ⟨h, hh⟩ * ⟨g, hg⟩ := by rw [hinv, hinv]
    exact congrArg Subtype.val heq
  obtain ⟨x, hx4⟩ := hex
  let A : Subgroup G := Subgroup.zpowers x
  have hA_card : Nat.card A = 4 := by rw [Nat.card_zpowers, hx4]
  have hA_idx : A.index = 2 := by
    have hmul := A.index_mul_card
    rw [h8, hA_card] at hmul
    omega
  have hA_ab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    rintro a ⟨m, rfl⟩ b ⟨n, rfl⟩
    rw [← zpow_add, ← zpow_add, add_comm]
  have hA_norm : A.Normal := Subgroup.normal_of_index_eq_two hA_idx
  have hnonab' : ∃ g h : G, g * h ≠ h * g := by
    obtain ⟨g, hg, h, hh, hne⟩ := hnonab
    exact ⟨⟨g, hg⟩, ⟨h, hh⟩, fun heq => hne (congrArg Subtype.val heq)⟩
  obtain ⟨y, hyx⟩ := exists_noncomm_of_index_two_cyclic x hA_idx hnonab'
  have hconjA : y * x * y⁻¹ ∈ A := hA_norm.conj_mem x (Subgroup.mem_zpowers x) y
  obtain ⟨ix, hix⟩ := ofMat_eq_f3Table x.1
  obtain ⟨iy, hiy⟩ := ofMat_eq_f3Table y.1
  have hix4 : pow2F3 (f3Table ix) 4 = matIF3 := by
    rw [← hix]
    have hx4' : x.1 ^ 4 = 1 := congrArg Subtype.val (hx4 ▸ pow_orderOf_eq_one x)
    have h1 : toMat (pow2F3 (ofMat x.1.1) 4) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
      rw [toMat_pow2F3, toMat_ofMat]; exact congrArg Units.val hx4'
    simpa [ofMat_toMat, ofMat_one_F3] using congrArg ofMat h1
  have hix2 : pow2F3 (f3Table ix) 2 ≠ matIF3 := by
    intro h0
    have hx2' : x ^ 2 = 1 := by
      apply Subtype.ext; apply Units.ext
      have h2 : toMat (pow2F3 (ofMat x.1.1) 2) = toMat matIF3 := by rw [hix, h0]
      rw [toMat_pow2F3, toMat_ofMat] at h2
      exact h2.trans (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    have hd2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hx2'
    rw [hx4] at hd2
    omega
  have hiyx : mul2F3 (f3Table iy) (f3Table ix) ≠ mul2F3 (f3Table ix) (f3Table iy) := by
    intro h0
    apply hyx
    apply Subtype.ext; apply Units.ext
    have := congrArg toMat h0
    rw [← hiy, ← hix, toMat_mul2F3, toMat_mul2F3, toMat_ofMat, toMat_ofMat] at this
    exact this
  have hconj_eq : y * x * y⁻¹ = x ∨ y * x * y⁻¹ = x ^ 3 := by
    obtain ⟨m, hm⟩ := hconjA
    dsimp only at hm
    have hm4 : x ^ m = x ^ (m % 4).toNat := by
      have h1 : x ^ m = x ^ (m % 4) := by
        have hd : m = 4 * (m / 4) + m % 4 := by omega
        conv_lhs => rw [hd, zpow_add, zpow_mul]
        have hx4z : x ^ (4 : ℤ) = 1 := by exact_mod_cast (hx4 ▸ pow_orderOf_eq_one x)
        rw [hx4z, one_zpow, one_mul]
      rw [h1]
      have hnn : 0 ≤ m % 4 := Int.emod_nonneg m (by decide)
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    have hlt4 : (m % 4).toNat < 4 := by
      have h1 : m % 4 < 4 := Int.emod_lt_of_pos m (by decide)
      have h2 : 0 ≤ m % 4 := Int.emod_nonneg m (by decide)
      omega
    have hord_eq : orderOf (y * x * y⁻¹) = 4 := by
      rw [orderOf_conj_eq, hx4]
    have hcases : (m % 4).toNat = 0 ∨ (m % 4).toNat = 1 ∨
        (m % 4).toNat = 2 ∨ (m % 4).toNat = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · exfalso
      rw [← hm, hm4, h0, pow_zero, orderOf_one] at hord_eq
      omega
    · left; rw [← hm, hm4, h1, pow_one]
    · exfalso
      have hsq : (y * x * y⁻¹) ^ 2 = 1 := by
        rw [← hm, hm4, h2, ← pow_mul]
        exact pow_eq_one_of_orderOf hx4
      have := orderOf_dvd_of_pow_eq_one hsq
      rw [hord_eq] at this; omega
    · right; rw [← hm, hm4, h3]
  have hconj_f3 : mul2F3 (mul2F3 (f3Table iy) (f3Table ix)) (inv2F3 (f3Table iy)) = f3Table ix ∨
      mul2F3 (mul2F3 (f3Table iy) (f3Table ix)) (inv2F3 (f3Table iy)) = pow2F3 (f3Table ix) 3 := by
    have hL : ofMat (y.1 * x.1 * y.1⁻¹).1 =
        mul2F3 (mul2F3 (f3Table iy) (f3Table ix)) (inv2F3 (f3Table iy)) := by
      rw [← hiy, ← hix, ← ofMat_inv_F3]
      have h1 : (y.1 * x.1 * y.1⁻¹).1 =
          toMat (mul2F3 (mul2F3 (ofMat y.1.1) (ofMat x.1.1)) (ofMat (y.1⁻¹).1)) := by
        rw [toMat_mul2F3, toMat_mul2F3, toMat_ofMat, toMat_ofMat, toMat_ofMat]
        simp [Matrix.mul_assoc]
      rw [h1, ofMat_toMat]
    rcases hconj_eq with h1 | h3
    · left
      rw [← hL, ← hix]
      exact congrArg (fun g : G => ofMat g.1.1) h1
    · right
      rw [← hL]
      have hx3m : ofMat (x.1 ^ 3).1 = pow2F3 (f3Table ix) 3 := by
        rw [← hix]
        have h1 : (x.1 ^ 3).1 = toMat (pow2F3 (ofMat x.1.1) 3) := by
          rw [toMat_pow2F3, toMat_ofMat, Units.val_pow_eq_pow_val]
        rw [h1, ofMat_toMat]
      rw [← hx3m]
      exact congrArg (fun g : G => ofMat g.1.1) h3
  have hcomm_neg := f3_comm_ord4 ix iy hix4 hix2 hiyx hconj_f3
  refine ⟨⟨y.1, y.2, x.1, x.2, ?_⟩, ⟨A, hA_idx, hA_ab⟩⟩
  apply Units.ext
  have h1 := congrArg toMat hcomm_neg
  rw [← hiy, ← hix, ← ofMat_inv_F3 y.1, ← ofMat_inv_F3 x.1,
    toMat_mul2F3, toMat_mul2F3, toMat_mul2F3,
    toMat_ofMat, toMat_ofMat, toMat_ofMat, toMat_ofMat] at h1
  have hneg : toMat matNegIF3 = (-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [hneg] at h1
  simpa [Matrix.mul_assoc] using h1

private lemma gl_card16_case
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))
    (h16 : Nat.card G = 16)
    (hnonab : ∃ g ∈ G, ∃ h ∈ G, g * h ≠ h * g)
    (c : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) (hcG : c ∈ G)
    (hc2 : c * c = 1) (hcdet : Matrix.det c.1 = 2) :
    (∃ g ∈ G, ∃ h ∈ G, g * h * g⁻¹ * h⁻¹ = (-1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) ∧
    (∃ A : Subgroup G, A.index = 2 ∧ ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) := by
  have : Finite (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := finite_GL2F3
  have : Finite G := Subtype.finite
  have hex8 : ∃ x : G, orderOf x = 8 := by
    by_contra hno8
    push Not at hno8
    have hall_det2_sq : ∀ g : G, Matrix.det g.1.1 = 2 → g * g = 1 := by
      intro g hgdet
      obtain ⟨ig, hig⟩ := ofMat_eq_f3Table g.1
      have higdet : det2F3 (f3Table ig) = 2 := by
        rw [← hig, ← det_toMat_F3, toMat_ofMat, hgdet]
      rcases f3_det2_ord2_or_ord8 ig higdet with hsq | ⟨h8, hne4⟩
      · apply Subtype.ext; apply Units.ext
        have h1 := congrArg toMat hsq
        rw [← hig, toMat_pow2F3, toMat_ofMat] at h1
        have hI : toMat matIF3 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
          ext i j; fin_cases i <;> fin_cases j <;> rfl
        rw [hI, sq] at h1
        exact h1
      · exfalso
        apply hno8 g
        have hg8 : g ^ 8 = 1 := by
          apply Subtype.ext; apply Units.ext
          have h1 := congrArg toMat h8
          rw [← hig, toMat_pow2F3, toMat_ofMat] at h1
          have hI : toMat matIF3 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
            ext i j; fin_cases i <;> fin_cases j <;> rfl
          rw [hI] at h1
          exact h1
        have hg4 : g ^ 4 ≠ 1 := by
          intro h4
          apply hne4
          rw [← hig]
          have h1 : toMat (pow2F3 (ofMat g.1.1) 4) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
            rw [toMat_pow2F3, toMat_ofMat]
            exact congrArg (fun z : G => z.1.1) h4
          simpa [ofMat_toMat, ofMat_one_F3] using congrArg ofMat h1
        have hd8 : orderOf g ∣ 8 := orderOf_dvd_of_pow_eq_one hg8
        have hnd4 : ¬ (orderOf g ∣ 4) := fun h => hg4 (orderOf_dvd_iff_pow_eq_one.mp h)
        rcases dvd_eight_cases hd8 with h1 | h2 | h4 | h8'
        · rw [h1] at hnd4; exact absurd (by decide) hnd4
        · rw [h2] at hnd4; exact absurd (by decide) hnd4
        · rw [h4] at hnd4; exact absurd (by decide) hnd4
        · exact h8'
    let detHom : G →* (ZMod 3)ˣ :=
      { toFun := fun g => Units.mk0 (Matrix.det g.1.1)
          (((Matrix.isUnit_iff_isUnit_det g.1.1).mp g.1.isUnit).ne_zero)
        map_one' := by apply Units.ext; simp
        map_mul' := fun a b => by apply Units.ext; simp }
    let S : Subgroup G := detHom.ker
    have : Finite S := Subtype.finite
    have hS_ab : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a := by
      intro a ha b hb
      have hconj_inv : ∀ q ∈ S, (⟨c, hcG⟩ : G) * q * ⟨c, hcG⟩ = q⁻¹ := by
        intro q hq
        have hqdet : Matrix.det q.1.1 = 1 := congrArg Units.val hq
        have hcqdet : Matrix.det ((⟨c, hcG⟩ : G) * q).1.1 = 2 := by
          simp [Units.val_mul, Matrix.det_mul, hcdet, hqdet]
        have hsq := hall_det2_sq ((⟨c, hcG⟩ : G) * q) hcqdet
        have h1 : (⟨c, hcG⟩ : G) * q * (⟨c, hcG⟩ : G) * q = 1 := by
          simpa [mul_assoc] using hsq
        exact eq_inv_of_mul_eq_one_left h1
      have h1 : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
        rw [← hconj_inv (a * b) (S.mul_mem ha hb), ← hconj_inv a ha, ← hconj_inv b hb]
        have hcsq : (⟨c, hcG⟩ : G) * ⟨c, hcG⟩ = 1 := Subtype.ext hc2
        calc (⟨c, hcG⟩ : G) * (a * b) * ⟨c, hcG⟩
            = (⟨c, hcG⟩ : G) * a * ((⟨c, hcG⟩ : G) * ⟨c, hcG⟩) * b * ⟨c, hcG⟩ := by
                rw [hcsq]; group
          _ = ((⟨c, hcG⟩ : G) * a * ⟨c, hcG⟩) * ((⟨c, hcG⟩ : G) * b * ⟨c, hcG⟩) := by group
      have h2 : (a * b)⁻¹ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      have h3 : a⁻¹ * b⁻¹ = b⁻¹ * a⁻¹ := h1.symm.trans h2
      calc a * b = (b⁻¹ * a⁻¹)⁻¹ := by group
        _ = (a⁻¹ * b⁻¹)⁻¹ := by rw [h3]
        _ = b * a := by group
    have hdet_surj : Function.Surjective detHom := by
      intro u
      have hu : u.1 = 1 ∨ u.1 = 2 := by
        have hz : ∀ d : ZMod 3, d ≠ 0 → d = 1 ∨ d = 2 := by decide
        exact hz u.1 u.ne_zero
      rcases hu with h1 | h2
      · refine ⟨1, Units.ext ?_⟩; simpa using h1.symm
      · refine ⟨⟨c, hcG⟩, Units.ext ?_⟩; simpa [detHom, hcdet] using h2.symm
    have hS_card : Nat.card S = 8 := by
      have hmul := S.index_mul_card
      have heq := QuotientGroup.quotientKerEquivOfSurjective detHom hdet_surj
      have hqcard : S.index = 2 := by
        rw [Subgroup.index_eq_card, Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card]
        decide
      rw [h16, hqcard] at hmul
      omega
    let T : Finset (Fin 48) := Finset.univ.filter fun i : Fin 48 =>
      det2F3 (f3Table i) = 1 ∧ pow2F3 (f3Table i) 8 = matIF3
    let fS : S → Fin 48 := fun s => redToIdx (ofMat s.1.1.1)
    have hfS_inj : Function.Injective fS := by
      intro s₁ s₂ hs
      apply Subtype.ext; apply Subtype.ext; apply Units.ext
      have h1 : f3Table (fS s₁) = ofMat s₁.1.1.1 := by
        rw [← red2_tableZw_eq_f3Table]
        have hd : det2F3 (ofMat s₁.1.1.1) ≠ 0 := by
          rw [← det_toMat_F3, toMat_ofMat]
          exact ((Matrix.isUnit_iff_isUnit_det s₁.1.1.1).mp s₁.1.1.isUnit).ne_zero
        exact red_idx_right _ _ _ _ hd
      have h2 : f3Table (fS s₂) = ofMat s₂.1.1.1 := by
        rw [← red2_tableZw_eq_f3Table]
        have hd : det2F3 (ofMat s₂.1.1.1) ≠ 0 := by
          rw [← det_toMat_F3, toMat_ofMat]
          exact ((Matrix.isUnit_iff_isUnit_det s₂.1.1.1).mp s₂.1.1.isUnit).ne_zero
        exact red_idx_right _ _ _ _ hd
      have heq : ofMat s₁.1.1.1 = ofMat s₂.1.1.1 := by rw [← h1, ← h2, hs]
      simpa [toMat_ofMat] using congrArg toMat heq
    have hfS_mem : ∀ s : S, fS s ∈ T := by
      intro s
      have h1 : f3Table (fS s) = ofMat s.1.1.1 := by
        rw [← red2_tableZw_eq_f3Table]
        have hd : det2F3 (ofMat s.1.1.1) ≠ 0 := by
          rw [← det_toMat_F3, toMat_ofMat]
          exact ((Matrix.isUnit_iff_isUnit_det s.1.1.1).mp s.1.1.isUnit).ne_zero
        exact red_idx_right _ _ _ _ hd
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [h1, ← det_toMat_F3, toMat_ofMat]
        exact congrArg Units.val s.2
      · rw [h1]
        have hs8 : s ^ 8 = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (by rw [← hS_card]; exact orderOf_dvd_natCard s)
        have hmat8 : toMat (pow2F3 (ofMat s.1.1.1) 8) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
          rw [toMat_pow2F3, toMat_ofMat]
          exact congrArg (fun z : S => z.1.1.1) hs8
        simpa [ofMat_toMat, ofMat_one_F3] using congrArg ofMat hmat8
    have : Fintype S := Fintype.ofFinite S
    have hImg_eq : Finset.univ.image fS = T := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hi
        exact hfS_mem s
      · rw [Finset.card_image_of_injective _ hfS_inj, Finset.card_univ,
          ← Nat.card_eq_fintype_card, hS_card, f3_sl2_pow8_count]
    have hi_mem : redToIdx (0, 2, 1, 0) ∈ T := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hok : det2F3 (f3Table (redToIdx (0, 2, 1, 0))) = 1 ∧
          pow2F3 (f3Table (redToIdx (0, 2, 1, 0))) 8 = matIF3 := by decide +kernel
      exact hok
    have hj_mem : redToIdx (1, 1, 1, 2) ∈ T := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hok : det2F3 (f3Table (redToIdx (1, 1, 1, 2))) = 1 ∧
          pow2F3 (f3Table (redToIdx (1, 1, 1, 2))) 8 = matIF3 := by decide +kernel
      exact hok
    rw [← hImg_eq] at hi_mem hj_mem
    obtain ⟨si, _, hsi⟩ := Finset.mem_image.mp hi_mem
    obtain ⟨sj, _, hsj⟩ := Finset.mem_image.mp hj_mem
    have hsi_mat : ofMat si.1.1.1 = (0, 2, 1, 0) := by
      have hd : det2F3 (ofMat si.1.1.1) ≠ 0 := by
        rw [← det_toMat_F3, toMat_ofMat]
        exact ((Matrix.isUnit_iff_isUnit_det si.1.1.1).mp si.1.1.isUnit).ne_zero
      have h1 : f3Table (fS si) = ofMat si.1.1.1 := by
        rw [← red2_tableZw_eq_f3Table]; exact red_idx_right _ _ _ _ hd
      rw [← h1, hsi]
      have hok : f3Table (redToIdx (0, 2, 1, 0)) = (0, 2, 1, 0) := by decide +kernel
      exact hok
    have hsj_mat : ofMat sj.1.1.1 = (1, 1, 1, 2) := by
      have hd : det2F3 (ofMat sj.1.1.1) ≠ 0 := by
        rw [← det_toMat_F3, toMat_ofMat]
        exact ((Matrix.isUnit_iff_isUnit_det sj.1.1.1).mp sj.1.1.isUnit).ne_zero
      have h1 : f3Table (fS sj) = ofMat sj.1.1.1 := by
        rw [← red2_tableZw_eq_f3Table]; exact red_idx_right _ _ _ _ hd
      rw [← h1, hsj]
      have hok : f3Table (redToIdx (1, 1, 1, 2)) = (1, 1, 1, 2) := by decide +kernel
      exact hok
    have hcomm_ij := congrArg (fun z : G => ofMat z.1.1) (hS_ab si.1 si.2 sj.1 sj.2)
    simp only [Subgroup.coe_mul] at hcomm_ij
    have hL : ofMat (si.1.1 * sj.1.1).1 = mul2F3 (0, 2, 1, 0) (1, 1, 1, 2) := by
      have : (si.1.1 * sj.1.1).1 = toMat (mul2F3 (ofMat si.1.1.1) (ofMat sj.1.1.1)) := by
        rw [toMat_mul2F3, toMat_ofMat, toMat_ofMat]; rfl
      rw [this, ofMat_toMat, hsi_mat, hsj_mat]
    have hR : ofMat (sj.1.1 * si.1.1).1 = mul2F3 (1, 1, 1, 2) (0, 2, 1, 0) := by
      have : (sj.1.1 * si.1.1).1 = toMat (mul2F3 (ofMat sj.1.1.1) (ofMat si.1.1.1)) := by
        rw [toMat_mul2F3, toMat_ofMat, toMat_ofMat]; rfl
      rw [this, ofMat_toMat, hsi_mat, hsj_mat]
    rw [hL, hR] at hcomm_ij
    exact (by decide : mul2F3 (0, 2, 1, 0) (1, 1, 1, 2) ≠ mul2F3 (1, 1, 1, 2) (0, 2, 1, 0)) hcomm_ij
  obtain ⟨x, hx8⟩ := hex8
  let A : Subgroup G := Subgroup.zpowers x
  have hA_card : Nat.card A = 8 := by rw [Nat.card_zpowers, hx8]
  have hA_idx : A.index = 2 := by
    have hmul := A.index_mul_card
    rw [h16, hA_card] at hmul
    omega
  have hA_ab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    rintro a ⟨m, rfl⟩ b ⟨n, rfl⟩
    rw [← zpow_add, ← zpow_add, add_comm]
  have hA_norm : A.Normal := Subgroup.normal_of_index_eq_two hA_idx
  have hnonab' : ∃ g h : G, g * h ≠ h * g := by
    obtain ⟨g, hg, h, hh, hne⟩ := hnonab
    exact ⟨⟨g, hg⟩, ⟨h, hh⟩, fun heq => hne (congrArg Subtype.val heq)⟩
  obtain ⟨y, hyx⟩ := exists_noncomm_of_index_two_cyclic x hA_idx hnonab'
  have hconjA : y * x * y⁻¹ ∈ A := hA_norm.conj_mem x (Subgroup.mem_zpowers x) y
  obtain ⟨ix, hix⟩ := ofMat_eq_f3Table x.1
  obtain ⟨iy, hiy⟩ := ofMat_eq_f3Table y.1
  have hix8 : pow2F3 (f3Table ix) 8 = matIF3 := by
    rw [← hix]
    have hx8' : x.1 ^ 8 = 1 := congrArg Subtype.val (hx8 ▸ pow_orderOf_eq_one x)
    have h1 : toMat (pow2F3 (ofMat x.1.1) 8) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
      rw [toMat_pow2F3, toMat_ofMat]; exact congrArg Units.val hx8'
    simpa [ofMat_toMat, ofMat_one_F3] using congrArg ofMat h1
  have hix4 : pow2F3 (f3Table ix) 4 ≠ matIF3 := by
    intro h0
    have hx4' : x ^ 4 = 1 := by
      apply Subtype.ext; apply Units.ext
      have h2 : toMat (pow2F3 (ofMat x.1.1) 4) = toMat matIF3 := by rw [hix, h0]
      rw [toMat_pow2F3, toMat_ofMat] at h2
      exact h2.trans (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    have hd4 : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one hx4'
    rw [hx8] at hd4
    omega
  have hiyx : mul2F3 (f3Table iy) (f3Table ix) ≠ mul2F3 (f3Table ix) (f3Table iy) := by
    intro h0
    apply hyx
    apply Subtype.ext; apply Units.ext
    have := congrArg toMat h0
    rw [← hiy, ← hix, toMat_mul2F3, toMat_mul2F3, toMat_ofMat, toMat_ofMat] at this
    exact this
  have hconj_f3 : ∃ k : Fin 8,
      mul2F3 (mul2F3 (f3Table iy) (f3Table ix)) (inv2F3 (f3Table iy)) = pow2F3 (f3Table ix) k.1 := by
    obtain ⟨m, hm⟩ := hconjA
    dsimp only at hm
    have hm8 : x ^ m = x ^ (m % 8).toNat := by
      have h1 : x ^ m = x ^ (m % 8) := by
        have hd : m = 8 * (m / 8) + m % 8 := by omega
        conv_lhs => rw [hd, zpow_add, zpow_mul]
        have hx8z : x ^ (8 : ℤ) = 1 := by exact_mod_cast (hx8 ▸ pow_orderOf_eq_one x)
        rw [hx8z, one_zpow, one_mul]
      rw [h1]
      have hnn : 0 ≤ m % 8 := Int.emod_nonneg m (by decide)
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    have hlt8 : (m % 8).toNat < 8 := by
      have h1 : m % 8 < 8 := Int.emod_lt_of_pos m (by decide)
      have h2 : 0 ≤ m % 8 := Int.emod_nonneg m (by decide)
      omega
    refine ⟨⟨(m % 8).toNat, hlt8⟩, ?_⟩
    have hL : ofMat (y.1 * x.1 * y.1⁻¹).1 =
        mul2F3 (mul2F3 (f3Table iy) (f3Table ix)) (inv2F3 (f3Table iy)) := by
      rw [← hiy, ← hix, ← ofMat_inv_F3]
      have h1 : (y.1 * x.1 * y.1⁻¹).1 =
          toMat (mul2F3 (mul2F3 (ofMat y.1.1) (ofMat x.1.1)) (ofMat (y.1⁻¹).1)) := by
        rw [toMat_mul2F3, toMat_mul2F3, toMat_ofMat, toMat_ofMat, toMat_ofMat]
        simp [Matrix.mul_assoc]
      rw [h1, ofMat_toMat]
    have hR : ofMat (x.1 ^ (m % 8).toNat).1 = pow2F3 (f3Table ix) (m % 8).toNat := by
      rw [← hix]
      have h1 : (x.1 ^ (m % 8).toNat).1 = toMat (pow2F3 (ofMat x.1.1) (m % 8).toNat) := by
        rw [toMat_pow2F3, toMat_ofMat, Units.val_pow_eq_pow_val]
      rw [h1, ofMat_toMat]
    rw [← hL, ← hR]
    exact congrArg (fun g : G => ofMat g.1.1) (hm.symm.trans hm8)
  rcases f3_comm_ord8 ix iy hix8 hix4 hiyx hconj_f3 with hcomm1 | hcomm2
  · refine ⟨⟨y.1, y.2, x.1, x.2, ?_⟩, ⟨A, hA_idx, hA_ab⟩⟩
    apply Units.ext
    have h1 := congrArg toMat hcomm1
    rw [← hiy, ← hix, ← ofMat_inv_F3 y.1, ← ofMat_inv_F3 x.1,
      toMat_mul2F3, toMat_mul2F3, toMat_mul2F3,
      toMat_ofMat, toMat_ofMat, toMat_ofMat, toMat_ofMat] at h1
    have hneg : toMat matNegIF3 = (-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [hneg] at h1
    simpa [Matrix.mul_assoc] using h1
  · refine ⟨⟨y.1, y.2, x.1 ^ 2, G.pow_mem x.2 2, ?_⟩, ⟨A, hA_idx, hA_ab⟩⟩
    apply Units.ext
    have hx2m : pow2F3 (f3Table ix) 2 = ofMat (x.1 ^ 2).1 := by
      rw [← hix]
      have h1 : (x.1 ^ 2).1 = toMat (pow2F3 (ofMat x.1.1) 2) := by
        rw [toMat_pow2F3, toMat_ofMat, Units.val_pow_eq_pow_val]
      rw [h1, ofMat_toMat]
    have h1 := congrArg toMat hcomm2
    rw [hx2m, ← hiy, ← ofMat_inv_F3 y.1, ← ofMat_inv_F3 (x.1 ^ 2),
      toMat_mul2F3, toMat_mul2F3, toMat_mul2F3,
      toMat_ofMat, toMat_ofMat, toMat_ofMat, toMat_ofMat] at h1
    have hneg : toMat matNegIF3 = (-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [hneg] at h1
    simpa [Matrix.mul_assoc] using h1

private lemma exists_commutator_neg_one_and_structure
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))
    (hirred : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ g ∈ G, ∀ a : ZMod 3, g.1.mulVec v ≠ a • v)
    (c : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) (hcG : c ∈ G)
    (hc2 : c * c = 1) (hcdet : Matrix.det c.1 = 2) :
    (∃ g ∈ G, ∃ h ∈ G, g * h * g⁻¹ * h⁻¹ = (-1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) ∧
    ((∃ A : Subgroup G, A.index = 2 ∧ ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∨ G = ⊤) := by
  have : Finite (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := finite_GL2F3
  have : Finite G := Subtype.finite
  by_cases hord3 : ∃ u ∈ G, u ≠ 1 ∧ u ^ 3 = 1
  · obtain ⟨u, huG, hu1, hu3⟩ := hord3
    have htop : G = ⊤ := gl_eq_top_of_ord3 G hirred c hcG hcdet u huG hu1 hu3
    refine ⟨?_, Or.inr htop⟩
    let gi : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
      { val := toMat (0, 2, 1, 0)
        inv := toMat (0, 1, 2, 0)
        val_inv := by rw [← toMat_mul2F3]; ext i j; fin_cases i <;> fin_cases j <;> decide
        inv_val := by rw [← toMat_mul2F3]; ext i j; fin_cases i <;> fin_cases j <;> decide }
    let gj : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
      { val := toMat (1, 1, 1, 2)
        inv := toMat (2, 2, 2, 1)
        val_inv := by rw [← toMat_mul2F3]; ext i j; fin_cases i <;> fin_cases j <;> decide
        inv_val := by rw [← toMat_mul2F3]; ext i j; fin_cases i <;> fin_cases j <;> decide }
    refine ⟨gi, htop ▸ Subgroup.mem_top gi, gj, htop ▸ Subgroup.mem_top gj, ?_⟩
    apply Units.ext
    change toMat (0, 2, 1, 0) * toMat (1, 1, 1, 2) * toMat (0, 1, 2, 0) * toMat (2, 2, 2, 1) =
      (-1 : Matrix (Fin 2) (Fin 2) (ZMod 3))
    rw [← toMat_mul2F3, ← toMat_mul2F3, ← toMat_mul2F3]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · push Not at hord3
    have hnonab := gl_nonabelian_of_irred_odd G hirred c hcG hc2 hcdet
    have hnot3 : ¬ (3 ∣ Nat.card G) := by
      intro h3
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have : Fintype G := Fintype.ofFinite G
      rw [Nat.card_eq_fintype_card] at h3
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 3 h3
      have hx1 : x.1 ≠ 1 := by
        intro h1
        have : x = 1 := Subtype.ext h1
        rw [this, orderOf_one] at hx
        omega
      have hx3 : x.1 ^ 3 = 1 := by
        have hx3' : x ^ 3 = 1 := pow_eq_one_of_orderOf hx
        exact congrArg Subtype.val hx3'
      exact hord3 x.1 x.2 hx1 hx3
    have hdvd48 : Nat.card G ∣ 48 := by
      rw [← natCard_GL2F3]
      exact Subgroup.card_subgroup_dvd_card G
    have hdvd16 : Nat.card G ∣ 16 := by
      have hcop : Nat.Coprime (Nat.card G) 3 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnot3).symm
      exact hcop.dvd_of_dvd_mul_right hdvd48
    have hcomm_of_le4 : Nat.card G ≤ 4 → False := by
      intro hle
      have hcomm_G : ∀ x y : G, x * y = y * x := by
        rcases dvd_sixteen_cases hdvd16 with h1 | h2 | h4 | h8 | h16
        · have : Subsingleton G := (Nat.card_eq_one_iff_exists.mp h1).elim fun a ha =>
            ⟨fun x y => (ha x).trans (ha y).symm⟩
          intro x y; exact Subsingleton.elim _ _
        · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          have : IsCyclic G := isCyclic_of_prime_card h2
          intro x y; exact isCyclic_comm x y
        · intro x y
          by_cases hcyc : ∃ a : G, orderOf a = 4
          · obtain ⟨a, ha⟩ := hcyc
            have : IsCyclic G := isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨a, by rw [h4]; exact ha⟩
            exact isCyclic_comm x y
          · push Not at hcyc
            have hexp2 : ∀ z : G, z * z = 1 := by
              intro z
              have hdz : orderOf z ∣ 4 := by rw [← h4]; exact orderOf_dvd_natCard z
              rcases dvd_four_cases hdz with h1' | h2' | h4'
              · simp [orderOf_eq_one_iff.mp h1']
              · have hsq : z ^ 2 = 1 := pow_eq_one_of_orderOf h2'
                simpa [sq] using hsq
              · exact absurd h4' (hcyc z)
            have hinv : ∀ z : G, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (hexp2 z)
            calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
              _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
              _ = y * x := by rw [hinv y, hinv x]
        · omega
        · omega
      obtain ⟨g, hg, h, hh, hne⟩ := hnonab
      exact hne (congrArg Subtype.val (hcomm_G ⟨g, hg⟩ ⟨h, hh⟩))
    rcases dvd_sixteen_cases hdvd16 with h1 | h2 | h4 | h8 | h16
    · exact absurd (by omega) hcomm_of_le4
    · exact absurd (by omega) hcomm_of_le4
    · exact absurd (by omega) hcomm_of_le4
    · obtain ⟨hcomm, hA⟩ := gl_card8_case G h8 hnonab
      exact ⟨hcomm, Or.inl hA⟩
    · obtain ⟨hcomm, hA⟩ := gl_card16_case G h16 hnonab c hcG hc2 hcdet
      exact ⟨hcomm, Or.inl hA⟩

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

end GL2Classification

open scoped Classical in
/-- Existence of the mod-3 Galois representation `ρ̄_{W,3} : Gal(L/ℚ) → GL₂(𝔽₃)` attached to the
3-torsion of a globally minimal semistable integral elliptic curve `W` with no rational root of
`Ψ₃`: `L ⊆ ℂ` is a finite Galois extension closed under complex conjugation containing `√(-3)`,
`ρ̄` is irreducible on `𝔽₃²`, has cyclotomic determinant `χ_{-3}`, and at every prime `p ∤ 3 * N`
is unramified with Frobenius trace `a_p(W) mod 3`. -/
def H1 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∀ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x ≠ 0) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    ∃ (L : Subfield ℂ) (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
      (c : L ≃ₐ[ℚ] L) (ρbar : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)),
      (∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ)) ∧
      (∃ hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
        ∀ σ : L ≃ₐ[ℚ] L,
          (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
            (if Matrix.det (ρbar σ).1 = 1 then (1 : ℂ) else -1) *
              (Complex.I * (Real.sqrt 3 : ℂ))) ∧
      (∀ v : Fin 2 → ZMod 3, v ≠ 0 →
        ∃ σ : L ≃ₐ[ℚ] L, ∀ a : ZMod 3, (ρbar σ).1.mulVec v ≠ a • v) ∧
      (∀ p : ℕ, p.Prime → ¬ (p ∣ 3 * N) →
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
/-- Hecke dihedral weight-1 modularity (1926): every 2-dimensional odd irreducible complex Artin
representation `ρ : Gal(L/ℚ) → GL₂(ℂ)` with determinant `χ_{-3}` and an index-2 subgroup on which
`ρ` has abelian image corresponds to a normalized weight-1 cusp Hecke eigenform on `Γ₁(K)`
(`3 ∣ K`) with nebentypus `χ_{-3}` and algebraic-integer `q`-expansion matching `tr(ρ(Frob_p))`
at all unramified primes `p ∤ K`. -/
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
    (∃ A : Subgroup (L ≃ₐ[ℚ] L), A.index = 2 ∧
      ∀ g ∈ A, ∀ h ∈ A, ρ g * ρ h = ρ h * ρ g) →
    ∃ (K : ℕ), 0 < K ∧ 3 ∣ K ∧
      ∃ (f₁ : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (lam : ℕ → ℂ),
        (∀ γ ∈ Gamma0 K, ∀ τ : ℍ,
          ((f₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
            (if (γ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) * f₁ τ) ∧
        (∀ n : ℕ, IsIntegral ℤ ((qExpansion 1 f₁).coeff n)) ∧
        (qExpansion 1 f₁).coeff 1 = 1 ∧
        (∀ p : ℕ, p.Prime → ¬ (p ∣ K) → ∀ τ : ℍ,
          (if p % 3 = 1 then (1 : ℂ) else -1) * f₁ (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f₁ (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            lam p * f₁ τ) ∧
        (∀ p : ℕ, p.Prime → ¬ (p ∣ K) →
          ∀ (P : Ideal (integralClosure ℤ L)), P.IsMaximal →
            ((p : ℤ) : integralClosure ℤ L) ∈ P →
            (∀ τ : L ≃ₐ[ℚ] L,
              (∀ x : integralClosure ℤ L,
                ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) →
            ∀ σ : L ≃ₐ[ℚ] L,
              (∀ x : integralClosure ℤ L,
                ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) →
              lam p = Matrix.trace (ρ σ).1)

open scoped Classical in
/-- Langlands-Tunnell octahedral weight-1 modularity (1980-1981): every 2-dimensional odd
irreducible complex Artin representation `ρ : Gal(L/ℚ) → GL₂(ℂ)` with determinant `χ_{-3}` and
image isomorphic to `GL₂(𝔽₃)` (projective image `S₄`) corresponds to a normalized weight-1 cusp
Hecke eigenform on `Γ₁(K)` (`3 ∣ K`) with nebentypus `χ_{-3}` and algebraic-integer `q`-expansion
matching `tr(ρ(Frob_p))` at all unramified primes `p ∤ K`. -/
def H3 : Prop :=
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
    ∃ (K : ℕ), 0 < K ∧ 3 ∣ K ∧
      ∃ (f₁ : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (lam : ℕ → ℂ),
        (∀ γ ∈ Gamma0 K, ∀ τ : ℍ,
          ((f₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
            (if (γ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) * f₁ τ) ∧
        (∀ n : ℕ, IsIntegral ℤ ((qExpansion 1 f₁).coeff n)) ∧
        (qExpansion 1 f₁).coeff 1 = 1 ∧
        (∀ p : ℕ, p.Prime → ¬ (p ∣ K) → ∀ τ : ℍ,
          (if p % 3 = 1 then (1 : ℂ) else -1) * f₁ (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f₁ (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            lam p * f₁ τ) ∧
        (∀ p : ℕ, p.Prime → ¬ (p ∣ K) →
          ∀ (P : Ideal (integralClosure ℤ L)), P.IsMaximal →
            ((p : ℤ) : integralClosure ℤ L) ∈ P →
            (∀ τ : L ≃ₐ[ℚ] L,
              (∀ x : integralClosure ℤ L,
                ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) →
            ∀ σ : L ≃ₐ[ℚ] L,
              (∀ x : integralClosure ℤ L,
                ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) →
              lam p = Matrix.trace (ρ σ).1)

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  intro hgal hdihed hoct W hΔ hcop hpsi
  let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
  obtain ⟨L, hfin, hgalL, c, ρbar, hc_conj, ⟨hs3, hs3_act⟩, hirred_bar, hfrob_bar⟩ :=
    hgal W hΔ hcop hpsi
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
  have hc_sq : c * c = 1 := by
    ext x
    change ((c (c x) : L) : ℂ) = (x : ℂ)
    rw [hc_conj (c x), hc_conj x]
    exact Complex.conj_conj (x : ℂ)
  have hcdet : Matrix.det (ρbar c).1 = 2 := by
    have hcs3 : (c ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
        -(Complex.I * (Real.sqrt 3 : ℂ)) := by
      rw [hc_conj]
      simp [Complex.conj_I, Complex.conj_ofReal]
    have hact := hs3_act c
    rw [hcs3] at hact
    have hs3_ne : Complex.I * (Real.sqrt 3 : ℂ) ≠ 0 := by
      apply mul_ne_zero Complex.I_ne_zero
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)))
    have hne1 : Matrix.det (ρbar c).1 ≠ 1 := by
      intro h1
      rw [if_pos h1, one_mul] at hact
      have h2 : (2 : ℂ) * (Complex.I * (Real.sqrt 3 : ℂ)) = 0 := by linear_combination -hact
      exact mul_ne_zero two_ne_zero hs3_ne h2
    have hne0 : Matrix.det (ρbar c).1 ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det (ρbar c).1).mp (ρbar c).isUnit).ne_zero
    have hz : ∀ d : ZMod 3, d ≠ 0 → d ≠ 1 → d = 2 := by decide
    exact hz (Matrix.det (ρbar c).1) hne0 hne1
  let G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := MonoidHom.range ρbar
  have hirred_G : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ g ∈ G, ∀ a : ZMod 3, g.1.mulVec v ≠ a • v := by
    intro v hv0
    obtain ⟨σ, hσ⟩ := hirred_bar v hv0
    exact ⟨ρbar σ, ⟨σ, rfl⟩, hσ⟩
  have hcG : ρbar c ∈ G := ⟨c, rfl⟩
  have hrc2 : ρbar c * ρbar c = 1 := by rw [← map_mul, hc_sq, map_one]
  obtain ⟨⟨g0, hg0, h0, hh0, hcomm0⟩, hstruct⟩ :=
    exists_commutator_neg_one_and_structure G hirred_G (ρbar c) hcG hrc2 hcdet
  obtain ⟨σg, rfl⟩ := hg0
  obtain ⟨σh, rfl⟩ := hh0
  have hirred_ρ : ∀ v : Fin 2 → ℂ, v ≠ 0 → ∃ σ : L ≃ₐ[ℚ] L, ∀ a : ℂ, (ρ σ).1.mulVec v ≠ a • v := by
    refine irred_complex_of_commutator_neg_one ρ σg σh ?_
    change liftComplex (ρbar (σg * σh * σg⁻¹ * σh⁻¹)) = -1
    simp only [map_mul, map_inv, hcomm0, liftComplex_neg_one]
  have hmod_form :
      ∃ (K : ℕ), 0 < K ∧ 3 ∣ K ∧
        ∃ (f₁ : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (lam : ℕ → ℂ),
          (∀ γ ∈ Gamma0 K, ∀ τ : ℍ,
            ((f₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
              (if (γ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) * f₁ τ) ∧
          (∀ n : ℕ, IsIntegral ℤ ((qExpansion 1 f₁).coeff n)) ∧
          (qExpansion 1 f₁).coeff 1 = 1 ∧
          (∀ p : ℕ, p.Prime → ¬ (p ∣ K) → ∀ τ : ℍ,
            (if p % 3 = 1 then (1 : ℂ) else -1) * f₁ (ofComplex ((p : ℂ) * (τ : ℂ))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f₁ (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              lam p * f₁ τ) ∧
          (∀ p : ℕ, p.Prime → ¬ (p ∣ K) →
            ∀ (P : Ideal (integralClosure ℤ L)), P.IsMaximal →
              ((p : ℤ) : integralClosure ℤ L) ∈ P →
              (∀ τ : L ≃ₐ[ℚ] L,
                (∀ x : integralClosure ℤ L,
                  ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) →
              ∀ σ : L ≃ₐ[ℚ] L,
                (∀ x : integralClosure ℤ L,
                  ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) →
                lam p = Matrix.trace (ρ σ).1) := by
    rcases hstruct with ⟨B, hB_idx, hB_ab⟩ | hG_top
    · let A : Subgroup (L ≃ₐ[ℚ] L) := B.comap ρbar.rangeRestrict
      have hA_idx : A.index = 2 := by
        rw [Subgroup.index_comap_of_surjective _ ρbar.rangeRestrict_surjective, hB_idx]
      have hA_ab : ∀ x ∈ A, ∀ y ∈ A, ρ x * ρ y = ρ y * ρ x := by
        intro x hx y hy
        have hxy : ρbar x * ρbar y = ρbar y * ρbar x := by
          have := hB_ab (ρbar.rangeRestrict x) hx (ρbar.rangeRestrict y) hy
          exact congrArg Subtype.val this
        simp only [ρ, MonoidHom.comp_apply, ← map_mul, hxy]
      exact hdihed L c ρ hc_conj hdet_ρ hirred_ρ ⟨A, hA_idx, hA_ab⟩
    · have heq_range : Nonempty ((MonoidHom.range ρ) ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := by
        have hsurj : Function.Surjective ρbar := by
          intro g
          have hg : g ∈ G := hG_top ▸ Subgroup.mem_top g
          exact hg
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
      exact hoct L c ρ hc_conj hdet_ρ hirred_ρ heq_range
  obtain ⟨K, hK_pos, h3K, f₁, lam, hf₁_neb, hf₁_int, hf₁_1, hf₁_hecke, hlam_frob⟩ := hmod_form
  let R : Subring ℂ := (integralClosure ℤ ℂ).toSubring
  obtain ⟨I, hI_max, h3I, hI_mod3⟩ := Zw.exists_maximal_ideal_over_mod3
  refine ⟨K, hK_pos, h3K, f₁, lam, R, I, hf₁_neb, fun n => hf₁_int n, hf₁_1, hf₁_hecke, hI_max, h3I, ?_⟩
  intro p hp hpS
  have hp3N : ¬ (p ∣ 3 * N) := fun h => hpS (dvd_trans h ⟨K, by ring⟩)
  have hpK : ¬ (p ∣ K) := fun h => hpS (dvd_trans h ⟨3 * N, by ring⟩)
  obtain ⟨P, hP_max, hpP, hP_unram, σ, hσ_frob, hσ_trace⟩ := hfrob_bar p hp hp3N
  have hlam_eq : lam p = Matrix.trace (ρ σ).1 := hlam_frob p hp hpK P hP_max hpP hP_unram σ hσ_frob
  let trZw : Zw := Matrix.trace (liftZw (ρbar σ)).1
  have hlam_zw : lam p = Zw.toComplex trZw := by
    rw [hlam_eq]
    exact trace_liftComplex (ρbar σ)
  have hmem : lam p ∈ R := by
    rw [hlam_zw]
    exact Zw.isIntegral_toComplex trZw
  refine ⟨hmem, ?_⟩
  let ap : ℤ := (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)
  have hmod : Zw.mod3 trZw = (ap : ZMod 3) := by
    rw [trace_mod3_liftZw, hσ_trace]
    simp only [ap, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
  have hsub : Zw.toIntClosure trZw - (ap : R) ∈ I := hI_mod3 trZw ap hmod
  have heq_sub : (⟨lam p, hmem⟩ : R) = Zw.toIntClosure trZw := by
    apply Subtype.ext
    exact hlam_zw
  rw [heq_sub]
  simpa only [ap, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one] using hsub

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
