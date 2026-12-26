import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_nonsingular_nsmul_eq_zero_and_two_nsmul_ne_zero_of_eval_prePsi_eq_zero.lean
-- The quadratic in the ordinate follows Fermat's Last Theorem in Lean 4,
-- copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# A common lift of arithmetic Frobenius

Take the integral closure of ℤ[1/5] in the algebraic closure of ℚ. The
absolute Galois group acts continuously on this discrete ring because
each element has open stabiliser. Its invariant ring is ℤ[1/5] by the
infinite Galois correspondence. At a prime above p, profinite
surjectivity of the decomposition group therefore supplies one lift
of residue Frobenius, independent of the curve.
-/

namespace FrobeniusTrace

open scoped Pointwise

set_option maxHeartbeats 1000000 in
private lemma residue_lift (A B G : Type) [CommRing A] [CommRing B] [IsDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] [FaithfulSMul A B]
    [Group G] [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
    [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B]
    (p : ℕ) [Fact p.Prime] (f : A →+* ZMod p) :
    ∃ (φ : B →+* AlgebraicClosure (ZMod p)) (g : G), ∀ b : B, φ (g • b) = φ b ^ p := by
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective y
    exact ⟨n, map_natCast f n⟩
  let P : Ideal A := RingHom.ker f
  haveI : P.IsMaximal := RingHom.ker_isMaximal_of_surjective f hf
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) P
  haveI : Q.IsMaximal := hQ
  haveI : Q.LiesOver P := hQP
  letI : Field (A ⧸ P) := Ideal.Quotient.field P
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  let e : (A ⧸ P) ≃+* ZMod p := RingHom.quotientKerEquivOfSurjective hf
  letI : Fintype (A ⧸ P) := Fintype.ofEquiv (ZMod p) e.symm.toEquiv
  have hc : Fintype.card (A ⧸ P) = p := (Fintype.card_congr e.toEquiv).trans (ZMod.card p)
  let L := AlgebraicClosure (ZMod p)
  letI : Algebra (A ⧸ P) L := ((algebraMap (ZMod p) L).comp e.toRingHom).toAlgebra
  let ι : (B ⧸ Q) →ₐ[A ⧸ P] L := IsAlgClosed.lift
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic (A ⧸ P) (B ⧸ Q)
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) P Q F
  refine ⟨ι.toRingHom.comp (Ideal.Quotient.mk Q), g.val, ?_⟩
  intro b
  have he := DFunLike.congr_fun hg (Ideal.Quotient.mk Q b)
  change Ideal.Quotient.mk Q (g.val • b) = (Ideal.Quotient.mk Q b) ^ Fintype.card (A ⧸ P) at he
  change ι (Ideal.Quotient.mk Q (g.val • b)) = ι (Ideal.Quotient.mk Q b) ^ p
  rw [he, hc, map_pow]

private abbrev Kbar := AlgebraicClosure ℚ

private lemma canonical (F : Type) [Field F] : IsAlgClosure F (AlgebraicClosure F) :=
  inferInstance

private instance : IsAlgClosure ℚ Kbar := by
  convert! canonical ℚ using 1
  all_goals exact Subsingleton.elim _ _

private lemma invariants (A : Subalgebra ℤ ℚ) [IsIntegrallyClosed A] :
    Algebra.IsInvariant A (integralClosure A Kbar) (Kbar ≃ₐ[ℚ] Kbar) := by
  refine ⟨fun b hb => ?_⟩
  have hfix (σ : Kbar ≃ₐ[ℚ] Kbar) : σ b.val = b.val := congrArg Subtype.val (hb σ)
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) b.val).mpr hfix
  have hint : IsIntegral A q := by
    apply (isIntegral_algebraMap_iff (R := A) (algebraMap ℚ Kbar).injective).mp
    rw [hq]
    exact b.property
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  exact ⟨a, Subtype.ext ((congrArg (algebraMap ℚ Kbar) ha).trans hq)⟩

private lemma continuous_action (A : Subalgebra ℤ ℚ)
    [TopologicalSpace (integralClosure A Kbar)] [DiscreteTopology (integralClosure A Kbar)] :
    ContinuousSMul (Kbar ≃ₐ[ℚ] Kbar) (integralClosure A Kbar) := by
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro b
  have eq : (MulAction.stabilizer (Kbar ≃ₐ[ℚ] Kbar) b : Set (Kbar ≃ₐ[ℚ] Kbar)) =
      (MulAction.stabilizer (Kbar ≃ₐ[ℚ] Kbar) b.val : Set (Kbar ≃ₐ[ℚ] Kbar)) := by
    ext σ
    change σ • b = b ↔ σ b.val = b.val
    exact Subtype.ext_iff
  rw [eq]
  exact stabilizer_isOpen_of_isIntegral (K := ℚ) b.val

private lemma inverse_five (A : Subalgebra ℤ ℚ) [IsLocalization.Away (5 : ℤ) A] :
    (5 : Kbar)⁻¹ ∈ integralClosure A Kbar := by
  let a : A := IsLocalization.Away.invSelf (5 : ℤ)
  have ha : (5 : A) * a = 1 := by
    simpa only [map_ofNat] using IsLocalization.Away.mul_invSelf (S := A) (5 : ℤ)
  have h : (5 : Kbar) * algebraMap A Kbar a = 1 := by
    simpa only [map_mul, map_one, map_ofNat] using congrArg (algebraMap A Kbar) ha
  rw [inv_eq_of_mul_eq_one_right h]
  exact (integralClosure A Kbar).algebraMap_mem a

set_option maxHeartbeats 1000000 in
theorem exists_frobenius_lift (p : ℕ) [Fact p.Prime] (hp : p ≠ 5) :
    let K := AlgebraicClosure ℚ
    let L := AlgebraicClosure (ZMod p)
    ∃ (R : Subring K) (φ : R →+* L) (σ : K ≃ₐ[ℚ] K),
      (5 : K)⁻¹ ∈ R ∧ (∀ x : K, IsIntegral R x → x ∈ R) ∧
      ∀ x y : R, σ x.val = y.val → φ y = φ x ^ p := by
  have nd := powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num : (5 : ℤ) ≠ 0)
  let A := Localization.subalgebra ℚ (Submonoid.powers (5 : ℤ)) nd
  haveI : IsIntegrallyClosed A :=
    isIntegrallyClosed_of_isLocalization A (Submonoid.powers (5 : ℤ)) nd
  have hu : IsUnit (Int.castRingHom (ZMod p) (5 : ℤ)) := by
    simpa [isUnit_iff_ne_zero] using
      CharP.cast_ne_zero_of_ne_of_prime (ZMod p) (by decide : Nat.Prime 5) hp
  let f : A →+* ZMod p := IsLocalization.Away.lift (5 : ℤ) (g := Int.castRingHom (ZMod p)) hu
  let B := integralClosure A Kbar
  haveI : FaithfulSMul A B := FaithfulSMul.tower_bot A B Kbar
  haveI : Algebra.IsInvariant A B (Kbar ≃ₐ[ℚ] Kbar) := invariants A
  letI : TopologicalSpace B := ⊥
  haveI : DiscreteTopology B := ⟨rfl⟩
  haveI : ContinuousSMul (Kbar ≃ₐ[ℚ] Kbar) B := continuous_action A
  haveI : SMulCommClass (Kbar ≃ₐ[ℚ] Kbar) A B :=
    ⟨fun g a b => Subtype.ext (smul_comm g a (b : Kbar))⟩
  obtain ⟨φ, σ, hσ⟩ := residue_lift A B (Kbar ≃ₐ[ℚ] Kbar) p f
  refine ⟨B.toSubring, φ, σ, inverse_five A, ?_, ?_⟩
  · intro x hx
    exact Subring.isIntegrallyClosedIn_iff.mp
      (inferInstance : IsIntegrallyClosedIn B.toSubring Kbar) hx
  · change ∀ x y : B, σ x.val = y.val → φ y = φ x ^ p
    intro x y h
    have he : σ • x = y := Subtype.ext h
    rw [← he, hσ]

end FrobeniusTrace

namespace GoodReductionFive

open Polynomial WeierstrassCurve
open scoped Classical

noncomputable section

section Doubling

variable {K : Type} [Field K] [CharZero K] (E : WeierstrassCurve K)

private def tangent (x : K) := 6 * x ^ 2 + E.b₂ * x + E.b₄

private lemma relation (x : K) :
    4 * E.Ψ₃.eval x = (12 * x + E.b₂) * E.Ψ₂Sq.eval x - tangent E x ^ 2 := by
  simp only [Ψ₃, Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  linear_combination E.b_relation

variable [DecidableEq K]

private lemma double_x {x y : K} (h : E.toAffine.Nonsingular x y)
    (hn : Affine.Point.some x y h + Affine.Point.some x y h ≠ 0) :
    E.Ψ₂Sq.eval x ≠ 0 ∧
    ∃ (z : K) (hz : E.toAffine.Nonsingular (x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x) z),
      Affine.Point.some x y h + Affine.Point.some x y h = Affine.Point.some _ z hz := by
  have hy : y ≠ E.toAffine.negY x y := fun he =>
    hn (Affine.Point.add_self_of_Y_eq (h₁ := h) he)
  have hg : y - E.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have hd : E.Ψ₂Sq.eval x = (y - E.toAffine.negY x y) ^ 2 := by
    have he := (Affine.equation_iff ..).mp h.1
    simp only [Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_X, eval_C, b₂, b₄, b₆, Affine.negY]
    linear_combination -4 * he
  refine ⟨by rw [hd]; exact pow_ne_zero 2 hg, ?_⟩
  have hx : E.toAffine.addX x x (E.toAffine.slope x x y y) =
      x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x := by
    rw [Affine.addX, Affine.slope_of_Y_ne rfl hy, hd]
    have hr := relation E x
    rw [hd] at hr
    simp only [tangent, b₂, b₄, Affine.negY] at hr
    field_simp
    unfold Affine.negY
    linear_combination (1 / 4 : K) * hr
  rw [← hx]
  exact ⟨_, _, Affine.Point.add_self_of_Y_ne (h₁ := h) hy⟩

private lemma clear_shift {u d r l : K} (hu : u ≠ 0) (hr : u = -(r * d))
    (hs : u + 2 * d * r + l * r ^ 2 - r ^ 4 = 0) :
    d ^ 4 - l * u * d ^ 2 + u ^ 3 = 0 := by
  apply mul_left_cancel₀ hu
  subst u
  linear_combination -d ^ 4 * hs

-- For an affine point killed by five, x(2P) differs from x(P),
-- whereas x(4P) = x(P). Clear the two duplication denominators.
private lemma period_zero {x y : K} (h : E.toAffine.Nonsingular x y)
    (ht : (5 : ℕ) • Affine.Point.some x y h = 0) :
    E.Ψ₂Sq.eval x ^ 4 - tangent E x * E.Ψ₃.eval x * E.Ψ₂Sq.eval x ^ 2 +
      E.Ψ₃.eval x ^ 3 = 0 := by
  let P := Affine.Point.some x y h
  have hp : P ≠ 0 := Affine.Point.some_ne_zero h
  have hfour : P + P + (P + P) = -P := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = (5 : ℕ) • P := by abel
      _ = 0 := ht
  have hn4 : P + P + (P + P) ≠ 0 := by rw [hfour]; exact neg_ne_zero.mpr hp
  have hn2 : P + P ≠ 0 := by
    intro he
    exact hn4 (by rw [he, add_zero])
  obtain ⟨hd, z, hz, htwo⟩ := double_x E h hn2
  have hu : E.Ψ₃.eval x ≠ 0 := by
    intro he
    have hx : x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x = x := by rw [he, zero_div, sub_zero]
    rcases (Affine.Point.X_eq_iff (h₁ := hz) (h₂ := h)).mp hx with hpos | hneg
    · have hh : P + P = P := htwo.trans hpos
      exact hp (add_left_cancel (hh.trans (add_zero P).symm))
    · have hh : P + P + (P + P) = P + P := hfour.trans (htwo.trans hneg).symm
      exact hn2 (add_left_cancel (hh.trans (add_zero (P + P)).symm))
  have hn : Affine.Point.some _ z hz + Affine.Point.some _ z hz ≠ 0 := by
    rw [← htwo]
    exact hn4
  obtain ⟨hd', w, hw, htwice⟩ := double_x E hz hn
  let r := -(E.Ψ₃.eval x / E.Ψ₂Sq.eval x)
  have he : x + r - E.Ψ₃.eval (x + r) / E.Ψ₂Sq.eval (x + r) = x := by
    have hx := (Affine.Point.X_eq_iff (h₁ := hw) (h₂ := h)).mpr (Or.inr (by
      rw [← htwice, ← htwo]
      exact hfour))
    simpa only [r, sub_eq_add_neg] using hx
  have hr : E.Ψ₃.eval x = -(r * E.Ψ₂Sq.eval x) := by
    unfold r
    rw [neg_mul, div_mul_cancel₀ _ hd, neg_neg]
  have hd2 : E.Ψ₂Sq.eval (x + r) ≠ 0 := by simpa only [r, sub_eq_add_neg] using hd'
  have hh : E.Ψ₃.eval (x + r) = r * E.Ψ₂Sq.eval (x + r) := by
    apply (div_eq_iff hd2).mp
    linear_combination -he
  apply clear_shift hu hr
  have hshift : E.Ψ₃.eval (x + r) - r * E.Ψ₂Sq.eval (x + r) =
      E.Ψ₃.eval x + 2 * E.Ψ₂Sq.eval x * r + tangent E x * r ^ 2 - r ^ 4 := by
    simp only [Ψ₃, Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  rw [← hshift, hh, sub_self]

end Doubling

private def period (W : WeierstrassCurve ℤ) : ℤ[X] :=
  W.Ψ₂Sq ^ 4 - (6 * X ^ 2 + C W.b₂ * X + C W.b₄) * W.Ψ₃ * W.Ψ₂Sq ^ 2 + W.Ψ₃ ^ 3

private lemma period_leading (W : WeierstrassCurve ℤ) : (period W).leadingCoeff = -5 := by
  have hd : (period W).natDegree = 12 := by
    unfold period
    rw [Ψ₂Sq, Ψ₃]
    compute_degree!
  rw [leadingCoeff, hd]
  unfold period
  rw [Ψ₂Sq, Ψ₃]
  compute_degree!

-- Normalisation of the integral polynomial first gives integrality of -5x.
private lemma integral_x {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve ℤ) {x y : K} (h : (W.baseChange K).toAffine.Nonsingular x y)
    (ht : (5 : ℕ) • Affine.Point.some x y h = 0) : _root_.IsIntegral ℤ (-(5 : K) * x) := by
  have he : aeval x (period W) = 0 := by
    rw [← eval_map_algebraMap]
    simp only [period, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat,
      eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    simpa only [tangent, WeierstrassCurve.baseChange, map_b₂, map_b₄, map_Ψ₂Sq, map_Ψ₃]
      using period_zero (W.baseChange K) h ht
  have hi := isIntegral_leadingCoeff_smul (period W) x he
  rw [period_leading, zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat] at hi
  exact hi

private lemma integral_y {K : Type} [Field K] (R : Subring K) (W : WeierstrassCurve ℤ)
    {x y : K} (h : (W.baseChange K).toAffine.Nonsingular x y) (hx : x ∈ R) :
    _root_.IsIntegral R y := by
  let z : R := ⟨x, hx⟩
  let a : R := (W.a₁ : R) * z + W.a₃
  let b : R := z ^ 3 + (W.a₂ : R) * z ^ 2 + (W.a₄ : R) * z + W.a₆
  refine ⟨X ^ 2 + C a * X - C b, by monicity!, ?_⟩
  change aeval y (X ^ 2 + C a * X - C b) = 0
  simp only [a, b, map_sub, map_add, map_mul, map_pow, map_intCast, aeval_X, aeval_C]
  change y ^ 2 + ((W.a₁ : K) * x + W.a₃) * y -
      (x ^ 3 + (W.a₂ : K) * x ^ 2 + (W.a₄ : K) * x + W.a₆) = 0
  rw [add_mul, ← add_assoc, sub_eq_zero]
  exact (Affine.equation_iff ..).mp h.1

theorem integral_coords (R : Subring (AlgebraicClosure ℚ))
    (h5 : (5 : AlgebraicClosure ℚ)⁻¹ ∈ R)
    (hInt : ∀ x : AlgebraicClosure ℚ, _root_.IsIntegral R x → x ∈ R)
    (W : WeierstrassCurve ℤ) (_hΔ : W.Δ ≠ 0) {x y : AlgebraicClosure ℚ}
    (h : (W.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular x y)
    (ht : (5 : ℕ) • Affine.Point.some x y h = 0) : x ∈ R ∧ y ∈ R := by
  have hx : x ∈ R := by
    have hn := hInt _ (integral_x W h ht).tower_top
    have hm := R.mul_mem (R.neg_mem h5) hn
    rw [← mul_assoc, neg_mul_neg, inv_mul_cancel₀ (by norm_num), one_mul] at hm
    exact hm
  exact ⟨hx, hInt y (integral_y R W h hx)⟩

end
end GoodReductionFive

/-!
# Reduction of integral subgroups on a smooth Weierstrass cubic

The abscissa of the sum gives a monic quadratic for the slope. Two
polynomial identities for this integral slope survive arbitrary reduction.
At coincident abscissae the first identity identifies the ordinates and
the second gives the tangent, since the reduced point is smooth.
-/

namespace IntegralSubgroup

open Polynomial WeierstrassCurve

private def Chord {F : Type} [CommRing F] (E : Affine F) (x z y w m : F) : Prop :=
  m * (x - z) = y - w ∧
  m * (y + w + E.a₁ * z + E.a₃) =
    x ^ 2 + x * z + z ^ 2 + E.a₂ * (x + z) + E.a₄ - E.a₁ * y

section Field
variable {F : Type} [Field F] [DecidableEq F] {E : Affine F} {x z y w : F}

private lemma chord_of_slope (a : E.Nonsingular x y) (b : E.Nonsingular z w)
    (h : ¬ (x = z ∧ y = E.negY z w)) : Chord E x z y w (E.slope x z y w) := by
  by_cases hx : x = z
  · have hy : y ≠ E.negY z w := fun e => h ⟨hx,e⟩
    have he := Affine.Y_eq_of_Y_ne a.1 b.1 hx hy
    subst z w
    rw [Affine.slope_of_Y_ne rfl hy]
    refine ⟨by ring, ?_⟩
    rw [show y + y + E.a₁ * x + E.a₃ = y - E.negY x y by rw [Affine.negY]; ring,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
    ring
  · have hm : E.slope x z y w * (x - z) = y - w := by
      rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    refine ⟨hm, mul_left_cancel₀ (sub_ne_zero.mpr hx) ?_⟩
    have ha := (Affine.equation_iff ..).mp a.1
    have hb := (Affine.equation_iff ..).mp b.1
    linear_combination (y + w + E.a₁ * z + E.a₃) * hm + ha - hb

private lemma slope_of_chord (a : E.Nonsingular x y) {m : F} (h : Chord E x z y w m) :
    ¬ (x = z ∧ y = E.negY z w) ∧ E.slope x z y w = m := by
  obtain ⟨h₁,h₂⟩ := h
  by_cases hx : x = z
  · subst z
    rw [sub_self, mul_zero, eq_comm, sub_eq_zero] at h₁
    subst w
    have hy : y ≠ E.negY x y := by
      intro e
      have hx' := ((Affine.nonsingular_iff ..).mp a).2.resolve_right (not_not.mpr e)
      apply hx'
      rw [Affine.negY] at e
      linear_combination h₂ - m * e
    refine ⟨fun k => hy k.2, ?_⟩
    rw [Affine.slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.mpr hy), Affine.negY]
    linear_combination -h₂
  · exact ⟨fun k => hx k.1, by
      rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
      exact h₁.symm⟩

end Field

variable {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable {R : Subring K} {φ : R →+* L} {W : Affine R}

private lemma chord_specialises {x z y w m : R}
    (h : Chord (W.map R.subtype) x z y w m) :
    Chord (W.map φ) (φ x) (φ z) (φ y) (φ w) (φ m) := by
  have hr : Chord W x z y w m := by
    constructor
    · apply R.subtype_injective
      simp only [map_mul, map_sub]
      exact h.1
    · apply R.subtype_injective
      simp only [map_mul, map_add, map_sub, map_pow]
      exact h.2
  constructor
  · simpa only [map_mul, map_sub] using congrArg φ hr.1
  · have hφ := congrArg φ hr.2
    simp only [map_mul, map_sub, map_add, map_pow] at hφ
    exact hφ

private lemma slope_mem (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    (x z : R) (m : K) (hs : (W.map R.subtype).addX x z m ∈ R) : m ∈ R := by
  let b : R := W.a₂ + x + z + ⟨_, hs⟩
  apply hi
  refine ⟨X ^ 2 + C W.a₁ * X - C b, by monicity!, ?_⟩
  change aeval m (X ^ 2 + C W.a₁ * X - C b) = 0
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
  change m ^ 2 + (W.a₁ : K) * m - ((W.a₂ : K) + x + z +
    (m ^ 2 + (W.a₁ : K) * m - (W.a₂ : K) - x - z)) = 0
  ring

private def Red (W : Affine R) (φ : R →+* L)
    (P : (W.map R.subtype).Point) (Q : (W.map φ).Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨
    ∃ (x y : R) (a : (W.map R.subtype).Nonsingular x y) (b : (W.map φ).Nonsingular (φ x) (φ y)),
      P = Affine.Point.some _ _ a ∧ Q = Affine.Point.some _ _ b

private lemma red_unique {P : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P Q') : Q = Q' := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩ <;>
    rcases h' with ⟨e,rfl⟩ | ⟨x',y',a',b',e,rfl⟩
  · rfl
  · cases e
  · cases e
  · rw [Affine.Point.some.injEq] at e
    have hx : x = x' := Subtype.ext e.1
    have hy : y = y' := Subtype.ext e.2
    subst x' y'
    rfl

private lemma red_some (hd : (W.map φ).Δ ≠ 0) (x y : R)
    (a : (W.map R.subtype).Nonsingular x y) :
    (W.map φ).Nonsingular (φ x) (φ y) := by
  have he : W.Equation x y := (W.map_equation R.subtype_injective x y).mp a.1
  exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp (he.map φ)

private lemma red_of_values {x y : K} {z w : L}
    {a : (W.map R.subtype).Nonsingular x y} {b : (W.map φ).Nonsingular z w}
    (r s : R) (hx : x = r) (hy : y = s) (hz : z = φ r) (hw : w = φ s) :
    Red W φ (Affine.Point.some _ _ a) (Affine.Point.some _ _ b) := by
  subst x y z w
  exact Or.inr ⟨r,s,a,b,rfl,rfl⟩

set_option maxHeartbeats 380000 in
private lemma red_add (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    {P P' : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P' Q')
    (hc : ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      P + P' = Affine.Point.some _ _ a → x ∈ R) :
    Red W φ (P + P') (Q + Q') := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩
  · simpa only [zero_add] using h'
  rcases h' with ⟨rfl,rfl⟩ | ⟨z,w,c,d,rfl,rfl⟩
  · rw [add_zero, add_zero]
    exact Or.inr ⟨x,y,a,b,rfl,rfl⟩
  by_cases hv : (x : K) = z ∧ (y : K) = (W.map R.subtype).negY z w
  · have hx : x = z := Subtype.ext hv.1
    have hy : y = W.negY z w := by
      apply R.subtype_injective
      rw [← Affine.map_negY]
      exact hv.2
    exact Or.inl ⟨Affine.Point.add_of_Y_eq hv.1 hv.2,
      Affine.Point.add_of_Y_eq (congrArg φ hx) (by rw [hy, Affine.map_negY])⟩
  let m : K := (W.map R.subtype).slope x z y w
  have hm : m ∈ R := slope_mem hi x z m (W := W) (hc _ _ _ (Affine.Point.add_some hv))
  let r : R := ⟨m,hm⟩
  have ht : Chord (W.map R.subtype) x z y w r := chord_of_slope a c hv
  obtain ⟨hv',he⟩ := slope_of_chord b (chord_specialises (φ := φ) (m := r) ht)
  rw [Affine.Point.add_some hv, Affine.Point.add_some hv']
  apply red_of_values (W.addX x z r) (W.addY x z y r)
  · exact Affine.map_addX (W' := W) R.subtype x z r
  · exact Affine.map_addY (W' := W) R.subtype x y z r
  · rw [he, Affine.map_addX]
  · rw [he, Affine.map_addY]

private theorem lift_points (W : Affine R) (φ : R →+* L)
    (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R) (hd : (W.map φ).Δ ≠ 0)
    (T : AddSubgroup (W.map R.subtype).Point)
    (hc : ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      Affine.Point.some _ _ a ∈ T → x ∈ R ∧ y ∈ R) :
    ∃ r : T →+ (W.map φ).Point, Function.Injective r ∧
      ∀ (P : T) (x y : R) (a : (W.map R.subtype).Nonsingular x y),
        P.val = Affine.Point.some _ _ a →
          ∃ b : (W.map φ).Nonsingular (φ x) (φ y), r P = Affine.Point.some _ _ b := by
  have hred (P : T) : ∃ Q, Red W φ P.val Q := by
    cases he : P.val with
    | zero => exact ⟨0,Or.inl ⟨rfl,rfl⟩⟩
    | some x y a =>
      obtain ⟨hx,hy⟩ := hc x y a (he ▸ P.property)
      have b := red_some hd ⟨x,hx⟩ ⟨y,hy⟩ a
      exact ⟨Affine.Point.some _ _ b, Or.inr ⟨⟨x,hx⟩,⟨y,hy⟩,a,b,rfl,rfl⟩⟩
  choose f hf using hred
  let r : T →+ (W.map φ).Point :=
    { toFun := f
      map_zero' := red_unique (hf 0) (Or.inl ⟨rfl,rfl⟩)
      map_add' := by
        intro P Q
        apply red_unique (hf (P + Q))
        apply red_add hi (hf P) (hf Q)
        intro x y a he
        exact (hc x y a (he ▸ T.add_mem P.property Q.property)).1 }
  refine ⟨r, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero r).mpr
    intro P e
    rcases hf P with ⟨h,_⟩ | ⟨_,_,_,_,_,h⟩
    · exact Subtype.ext h
    · change f P = 0 at e
      rw [h] at e
      cases e
  · intro P x y a he
    have b := red_some hd x y a
    exact ⟨b, red_unique (hf P) (Or.inr ⟨x,y,a,b,he,rfl⟩)⟩

end IntegralSubgroup

open WeierstrassCurve

private theorem reduceIntegral :
  ∀ (K L : Type) [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    (R : Subring K) (φ : R →+* L), (∀ x : K, _root_.IsIntegral R x → x ∈ R) →
    ∀ (W : WeierstrassCurve ℤ) (V : WeierstrassCurve L), V = W.baseChange L → V.Δ ≠ 0 →
    ∀ T : AddSubgroup (W.baseChange K).toAffine.Point,
      (∀ x y : K, ∀ h : (W.baseChange K).toAffine.Nonsingular x y,
        Affine.Point.some x y h ∈ T → x ∈ R ∧ y ∈ R) →
      ∃ r : T →+ V.toAffine.Point, Function.Injective r ∧
        ∀ (P : T) (x y : R) (h : (W.baseChange K).toAffine.Nonsingular (x : K) (y : K)),
          P.val = Affine.Point.some _ _ h →
            ∃ h' : V.toAffine.Nonsingular (φ x) (φ y),
              r P = Affine.Point.some _ _ h' := by
  intro K L _ _ _ _ R φ hi W V he
  subst V
  have hK : (W.baseChange R).map R.subtype = W.baseChange K := by
    unfold WeierstrassCurve.baseChange
    rw [map_map]
    congr 1
  have hL : (W.baseChange R).map φ = W.baseChange L := by
    unfold WeierstrassCurve.baseChange
    rw [map_map]
    congr 1
    exact Subsingleton.elim _ _
  rw [← hK, ← hL]
  exact IntegralSubgroup.lift_points (W.baseChange R).toAffine φ hi

open scoped Classical

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro p hp h5 K L
  obtain ⟨R, φ, σ, hu, hi, hf⟩ := FrobeniusTrace.exists_frobenius_lift p h5
  refine ⟨σ, ?_⟩
  intro W hgood T E
  have hΔ : W.Δ ≠ 0 := fun h => hgood (by rw [h]; exact dvd_zero _)
  have hV : E.baseChange L = W.baseChange L := by
    unfold E WeierstrassCurve.baseChange
    rw [map_map]
    congr 1
  have hd : (E.baseChange L).Δ ≠ 0 := by
    have he : E.Δ ≠ 0 := by
      unfold E
      rw [map_Δ]
      exact fun h => hgood ((ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p).mp h)
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) L).injective).mpr he
  have hc (x y : K) (h : (W.baseChange K).toAffine.Nonsingular x y)
      (hmem : Affine.Point.some _ _ h ∈ T) : x ∈ R ∧ y ∈ R :=
    GoodReductionFive.integral_coords R hu hi W hΔ h ((AddSubgroup.torsionBy.nsmul_iff (n := 5)).mp hmem)
  obtain ⟨r₀, hr, hr'⟩ := reduceIntegral K L R φ hi W (E.baseChange L) hV hd T hc
  let r : T →+ (E.baseChange L).toAffine.Point := r₀
  refine ⟨r, hr, ?_⟩
  intro P Q e
  cases eP : P.val with
  | zero =>
    have hP : P = 0 := Subtype.ext eP
    rw [hP] at e
    have hQ : Q = 0 := Subtype.ext (e.symm.trans (map_zero _))
    rw [hP, hQ, map_zero, map_zero]
  | some x y h =>
    obtain ⟨hx,hy⟩ := hc x y h (eP ▸ P.property)
    rw [eP, Affine.Point.map_some] at e
    have hxy := ((W.toAffine.baseChange_nonsingular σ.toAlgHom.injective ..).mpr h)
    obtain ⟨hx',hy'⟩ := hc (σ x) (σ y) hxy (e.symm ▸ Q.property)
    obtain ⟨a, ha⟩ := hr' P ⟨x,hx⟩ ⟨y,hy⟩ h eP
    obtain ⟨b, hb⟩ := hr' Q ⟨σ x,hx'⟩ ⟨σ y,hy'⟩ hxy e.symm
    erw [ha, hb, Affine.Point.map_some, Affine.Point.some.injEq]
    change (φ ⟨x,hx⟩) ^ Fintype.card (ZMod p) = _ ∧ (φ ⟨y,hy⟩) ^ Fintype.card (ZMod p) = _
    rw [ZMod.card]
    exact ⟨(hf _ _ rfl).symm, (hf _ _ rfl).symm⟩
