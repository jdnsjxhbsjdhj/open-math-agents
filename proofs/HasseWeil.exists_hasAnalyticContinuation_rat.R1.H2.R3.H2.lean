import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3
import Mathlib.Algebra.Polynomial.Splits

-- Credit: @bigdegenenergy

/-!
Proof of `HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H2`:
`WeierstrassCurve.LFunction` over `ℚ` is invariant under admissible `VariableChange ℚ`.

We prove local invariance `(D • W).localPolynomial R = W.localPolynomial R` for any elliptic
Weierstrass curve `W` over the fraction field `K` of a discrete valuation ring `R`:
1. Two minimal integral models `W₁, W₂` of isomorphic elliptic curves satisfy `W₂ = C • W₁` with
   `v(C.u) = 1`, and by Silverman Prop. VII.1.3(b) (`exists_integral_variableChange`) we have
   `C.r, C.s, C.t ∈ R`, so `C` descends to a `VariableChange R` relating their integral models.
2. Reducing modulo the maximal ideal yields a `VariableChange (ResidueField R)` relating the
   reduced curves, which preserves `HasGoodReduction`, `HasMultiplicativeReduction`,
   `HasSplitMultiplicativeReduction` (via the exact polynomial transformation of the tangent-cone
   quadratic), and `Nat.card (W.reduction R).toAffine.Point`.
-/

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H2

open Polynomial IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open scoped Classical

/- ### Part 1: Tangent-cone polynomial identity and `Splits` invariance -/

private lemma splits_comp_linear {κ : Type*} [Field κ] {f : κ[X]} (u : κˣ) (s : κ)
    (hf : f.Splits) : (f.comp (C (u : κ) * X + C s)).Splits := by
  refine Submonoid.closure_induction (motive := fun g _ => (g.comp (C (u : κ) * X + C s)).Splits)
    ?_ ?_ ?_ hf
  · rintro g (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · simp [Polynomial.Splits.C]
    · have hlin : (X + C a).comp (C (u : κ) * X + C s) =
          C (u : κ) * (X + C ((u⁻¹ : κˣ) * (s + a))) := by
        simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, mul_add, ← C_mul]
        have hu : (u : κ) * ((u⁻¹ : κˣ) : κ) = 1 := u.mul_inv
        have hcoeff : (u : κ) * (((u⁻¹ : κˣ) : κ) * s) + (u : κ) * (((u⁻¹ : κˣ) : κ) * a) = s + a := by
          linear_combination (s + a) * hu
        rw [hcoeff, map_add, add_assoc]
      rw [hlin]
      exact (Polynomial.Splits.X_add_C _).C_mul (u : κ)
  · simp [Polynomial.Splits.one]
  · intro g₁ g₂ _ _ ih₁ ih₂
    rw [Polynomial.mul_comp]
    exact ih₁.mul ih₂

private lemma splits_comp_linear_iff {κ : Type*} [Field κ] {f : κ[X]} (u : κˣ) (s : κ) :
    (f.comp (C (u : κ) * X + C s)).Splits ↔ f.Splits := by
  refine ⟨fun h => ?_, fun h => splits_comp_linear u s h⟩
  have hback := splits_comp_linear u⁻¹ (-((u⁻¹ : κˣ) : κ) * s) h
  rw [Polynomial.comp_assoc] at hback
  have hid : (C (u : κ) * X + C s).comp (C ((u⁻¹ : κˣ) : κ) * X + C (-((u⁻¹ : κˣ) : κ) * s)) = X := by
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    have hu : (u : κ) * ((u⁻¹ : κˣ) : κ) = 1 := u.mul_inv
    have hc1 : C (u : κ) * (C ((u⁻¹ : κˣ) : κ) * X) = X := by
      rw [← mul_assoc, ← C_mul, hu, map_one, one_mul]
    have hc2 : C (u : κ) * C (-((u⁻¹ : κˣ) : κ) * s) + C s = 0 := by
      rw [← C_mul, ← C_add]
      have : (u : κ) * (-((u⁻¹ : κˣ) : κ) * s) + s = 0 := by
        linear_combination -s * hu
      rw [this, map_zero]
    rw [mul_add, hc1, add_assoc, hc2, add_zero]
  rwa [hid, Polynomial.comp_X] at hback

private noncomputable def tangentPoly {R : Type*} [CommRing R] (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X - C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

private lemma tangentPoly_variableChange {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (V : WeierstrassCurve.VariableChange R) :
    tangentPoly (V • W) =
      C (((V.u⁻¹ : Rˣ) : R) ^ 6) * (tangentPoly W).comp (C (V.u : R) * X + C V.s) := by
  have hu : ((V.u⁻¹ : Rˣ) : R) * (V.u : R) = 1 := V.u.inv_mul
  have h2 : (V • W).c₄ = ((V.u⁻¹ : Rˣ) : R) ^ 6 * (W.c₄ * (V.u : R) ^ 2) := by
    rw [WeierstrassCurve.variableChange_c₄]
    linear_combination -W.c₄ * ((V.u⁻¹ : Rˣ) : R) ^ 4 * pow_mul_pow_eq_one 2 hu
  have h1 : (V • W).a₁ * (V • W).c₄ =
      ((V.u⁻¹ : Rˣ) : R) ^ 6 * (2 * W.c₄ * (V.u : R) * V.s + W.a₁ * W.c₄ * (V.u : R)) := by
    rw [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_c₄]
    linear_combination -W.c₄ * (W.a₁ + 2 * V.s) * ((V.u⁻¹ : Rˣ) : R) ^ 5 * hu
  have h0 : -(54 * (V • W).b₆ - 3 * (V • W).b₂ * (V • W).b₄ + (V • W).a₂ * (V • W).c₄) =
      ((V.u⁻¹ : Rˣ) : R) ^ 6 *
        (W.c₄ * V.s ^ 2 + W.a₁ * W.c₄ * V.s - (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    rw [WeierstrassCurve.variableChange_b₂, WeierstrassCurve.variableChange_b₄,
      WeierstrassCurve.variableChange_b₆, WeierstrassCurve.variableChange_c₄,
      WeierstrassCurve.variableChange_a₂]
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂]
    ring
  unfold tangentPoly
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp]
  have h1' : C ((V • W).a₁ * (V • W).c₄) =
      C (((V.u⁻¹ : Rˣ) : R) ^ 6) * C (2 * W.c₄ * (V.u : R) * V.s + W.a₁ * W.c₄ * (V.u : R)) := by
    rw [h1, map_mul]
  have h2' : C (V • W).c₄ =
      C (((V.u⁻¹ : Rˣ) : R) ^ 6) * C (W.c₄ * (V.u : R) ^ 2) := by
    rw [h2, map_mul]
  have h0' : -C (54 * (V • W).b₆ - 3 * (V • W).b₂ * (V • W).b₄ + (V • W).a₂ * (V • W).c₄) =
      C (((V.u⁻¹ : Rˣ) : R) ^ 6) *
        C (W.c₄ * V.s ^ 2 + W.a₁ * W.c₄ * V.s - (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    rw [← map_neg, h0, map_mul]
  rw [sub_eq_add_neg, h2', h1', h0']
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

/- ### Part 2: Point count invariance under `VariableChange` over a field -/

private lemma equation_variableChange_iff {κ : Type*} [Field κ] (W : WeierstrassCurve κ)
    (V : WeierstrassCurve.VariableChange κ) (x y : κ) :
    (V • W).toAffine.Equation x y ↔
      W.toAffine.Equation ((V.u : κ) ^ 2 * x + V.r)
        ((V.u : κ) ^ 3 * y + (V.u : κ) ^ 2 * V.s * x + V.t) := by
  rw [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.equation_iff]
  have hu : (V.u : κ) * ((V.u⁻¹ : κˣ) : κ) = 1 := V.u.mul_inv
  have hu_ne : (V.u : κ) ≠ 0 := V.u.ne_zero
  have hpoly :
      ((V.u : κ) ^ 3 * y + (V.u : κ) ^ 2 * V.s * x + V.t) ^ 2 +
        W.a₁ * ((V.u : κ) ^ 2 * x + V.r) *
          ((V.u : κ) ^ 3 * y + (V.u : κ) ^ 2 * V.s * x + V.t) +
        W.a₃ * ((V.u : κ) ^ 3 * y + (V.u : κ) ^ 2 * V.s * x + V.t) -
      (((V.u : κ) ^ 2 * x + V.r) ^ 3 + W.a₂ * ((V.u : κ) ^ 2 * x + V.r) ^ 2 +
        W.a₄ * ((V.u : κ) ^ 2 * x + V.r) + W.a₆) =
      (V.u : κ) ^ 6 * (y ^ 2 + (V • W).a₁ * x * y + (V • W).a₃ * y -
        (x ^ 3 + (V • W).a₂ * x ^ 2 + (V • W).a₄ * x + (V • W).a₆)) := by
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆]
    linear_combination
      -(W.a₁ + 2 * V.s) * x * y * (V.u : κ) ^ 5 * hu
      + (W.a₂ - V.s * W.a₁ + 3 * V.r - V.s ^ 2) * x ^ 2 * (V.u : κ) ^ 4 * pow_mul_pow_eq_one 2 hu
      - (W.a₃ + V.r * W.a₁ + 2 * V.t) * y * (V.u : κ) ^ 3 * pow_mul_pow_eq_one 3 hu
      + (W.a₄ - V.s * W.a₃ + 2 * V.r * W.a₂ - (V.t + V.r * V.s) * W.a₁ + 3 * V.r ^ 2
          - 2 * V.s * V.t) * x * (V.u : κ) ^ 2 * pow_mul_pow_eq_one 4 hu
      + (W.a₆ + V.r * W.a₄ + V.r ^ 2 * W.a₂ + V.r ^ 3 - V.t * W.a₃ - V.t ^ 2
          - V.r * V.t * W.a₁) * pow_mul_pow_eq_one 6 hu
  constructor
  · intro h
    have h0 : y ^ 2 + (V • W).a₁ * x * y + (V • W).a₃ * y -
        (x ^ 3 + (V • W).a₂ * x ^ 2 + (V • W).a₄ * x + (V • W).a₆) = 0 := sub_eq_zero.mpr h
    rw [h0, mul_zero] at hpoly
    exact sub_eq_zero.mp hpoly
  · intro h
    have h0 : (V.u : κ) ^ 6 * (y ^ 2 + (V • W).a₁ * x * y + (V • W).a₃ * y -
        (x ^ 3 + (V • W).a₂ * x ^ 2 + (V • W).a₄ * x + (V • W).a₆)) = 0 := by
      rw [← hpoly, sub_eq_zero]
      exact h
    rcases mul_eq_zero.mp h0 with hpow | hrhs
    · exact (pow_ne_zero 6 hu_ne hpow).elim
    · exact sub_eq_zero.mp hrhs

private lemma card_point_variableChange {κ : Type*} [Field κ] (W : WeierstrassCurve κ)
    [W.IsElliptic] (V : WeierstrassCurve.VariableChange κ) :
    Nat.card (V • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hu : (V.u : κ) * ((V.u⁻¹ : κˣ) : κ) = 1 := V.u.mul_inv
  have hu' : ((V.u⁻¹ : κˣ) : κ) * (V.u : κ) = 1 := V.u.inv_mul
  let eEq : {xy : κ × κ // (V • W).toAffine.Equation xy.1 xy.2} ≃
      {xy : κ × κ // W.toAffine.Equation xy.1 xy.2} :=
    { toFun := fun p =>
        ⟨((V.u : κ) ^ 2 * p.1.1 + V.r, (V.u : κ) ^ 3 * p.1.2 + (V.u : κ) ^ 2 * V.s * p.1.1 + V.t),
          (equation_variableChange_iff W V p.1.1 p.1.2).mp p.2⟩
      invFun := fun q =>
        ⟨(((V.u⁻¹ : κˣ) : κ) ^ 2 * (q.1.1 - V.r),
          ((V.u⁻¹ : κˣ) : κ) ^ 3 * (q.1.2 - V.s * (q.1.1 - V.r) - V.t)), by
          rw [equation_variableChange_iff W V]
          have hx : (V.u : κ) ^ 2 * (((V.u⁻¹ : κˣ) : κ) ^ 2 * (q.1.1 - V.r)) + V.r = q.1.1 := by
            linear_combination (q.1.1 - V.r) * pow_mul_pow_eq_one 2 hu
          have hy : (V.u : κ) ^ 3 * (((V.u⁻¹ : κˣ) : κ) ^ 3 * (q.1.2 - V.s * (q.1.1 - V.r) - V.t)) +
              (V.u : κ) ^ 2 * V.s * (((V.u⁻¹ : κˣ) : κ) ^ 2 * (q.1.1 - V.r)) + V.t = q.1.2 := by
            linear_combination (q.1.2 - V.s * (q.1.1 - V.r) - V.t) * pow_mul_pow_eq_one 3 hu +
              V.s * (q.1.1 - V.r) * pow_mul_pow_eq_one 2 hu
          rw [hx, hy]
          exact q.2⟩
      left_inv := fun ⟨(x, y), _⟩ => by
        ext <;> dsimp only
        · linear_combination x * pow_mul_pow_eq_one 2 hu'
        · linear_combination y * pow_mul_pow_eq_one 3 hu'
      right_inv := fun ⟨(X, Y), _⟩ => by
        ext <;> dsimp only
        · linear_combination (X - V.r) * pow_mul_pow_eq_one 2 hu
        · linear_combination (Y - V.s * (X - V.r) - V.t) * pow_mul_pow_eq_one 3 hu +
            V.s * (X - V.r) * pow_mul_pow_eq_one 2 hu }
  have e1 : (V • W).toAffine.Point ≃
      WithZero {xy : κ × κ // (V • W).toAffine.Equation xy.1 xy.2} :=
    (V • W).toAffine.nonsingularPointEquiv.trans
      (Equiv.subtypeEquivProp (by ext ⟨x, y⟩; exact (V • W).toAffine.equation_iff_nonsingular.symm)).optionCongr
  have e2 : W.toAffine.Point ≃ WithZero {xy : κ × κ // W.toAffine.Equation xy.1 xy.2} :=
    W.toAffine.nonsingularPointEquiv.trans
      (Equiv.subtypeEquivProp (by ext ⟨x, y⟩; exact W.toAffine.equation_iff_nonsingular.symm)).optionCongr
  exact Nat.card_congr ((e1.trans eEq.optionCongr).trans e2.symm)

/- ### Part 3: Silverman Prop. VII.1.3(b) for integral variable changes over a DVR -/

private lemma val_coeff_le_one {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsIntegral R] :
    valuation K (maximalIdeal R) W.a₁ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₂ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₃ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₄ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₆ ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← WeierstrassCurve.integralModel_a₁_eq R W]; exact valuation_le_one (maximalIdeal R) _
  · rw [← WeierstrassCurve.integralModel_a₂_eq R W]; exact valuation_le_one (maximalIdeal R) _
  · rw [← WeierstrassCurve.integralModel_a₃_eq R W]; exact valuation_le_one (maximalIdeal R) _
  · rw [← WeierstrassCurve.integralModel_a₄_eq R W]; exact valuation_le_one (maximalIdeal R) _
  · rw [← WeierstrassCurve.integralModel_a₆_eq R W]; exact valuation_le_one (maximalIdeal R) _

private lemma val_natCast_le_one {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (n : ℕ) :
    valuation K (maximalIdeal R) (n : K) ≤ 1 := by
  rw [← map_natCast (algebraMap R K) n]
  exact valuation_le_one (maximalIdeal R) (n : R)

private lemma exists_integral_variableChange {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W₁ W₂ : WeierstrassCurve K) [W₁.IsIntegral R] [W₂.IsIntegral R]
    (V : WeierstrassCurve.VariableChange K) (hVW : V • W₁ = W₂)
    (hu : valuation K (maximalIdeal R) (V.u : K) = 1) :
    ∃ V₀ : WeierstrassCurve.VariableChange R, V₀.baseChange K = V := by
  let v := valuation K (maximalIdeal R)
  have hu_eq : v (V.u : K) = 1 := hu
  obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := val_coeff_le_one (R := R) W₁
  obtain ⟨h2a, h2b, h2c, h2d, h2e⟩ := val_coeff_le_one (R := R) W₂
  have ha1 : (V.u : K) * W₂.a₁ = W₁.a₁ + 2 * V.s := by
    rw [← hVW, WeierstrassCurve.variableChange_a₁, ← mul_assoc, V.u.mul_inv, one_mul]
  have ha2 : (V.u : K) ^ 2 * W₂.a₂ = W₁.a₂ - V.s * W₁.a₁ + 3 * V.r - V.s ^ 2 := by
    rw [← hVW, WeierstrassCurve.variableChange_a₂, ← mul_assoc, ← mul_pow, V.u.mul_inv, one_pow, one_mul]
  have ha3 : (V.u : K) ^ 3 * W₂.a₃ = W₁.a₃ + V.r * W₁.a₁ + 2 * V.t := by
    rw [← hVW, WeierstrassCurve.variableChange_a₃, ← mul_assoc, ← mul_pow, V.u.mul_inv, one_pow, one_mul]
  have ha4 : (V.u : K) ^ 4 * W₂.a₄ =
      W₁.a₄ - V.s * W₁.a₃ + 2 * V.r * W₁.a₂ - (V.t + V.r * V.s) * W₁.a₁ + 3 * V.r ^ 2 - 2 * V.s * V.t := by
    rw [← hVW, WeierstrassCurve.variableChange_a₄, ← mul_assoc, ← mul_pow, V.u.mul_inv, one_pow, one_mul]
  have ha6 : (V.u : K) ^ 6 * W₂.a₆ =
      W₁.a₆ + V.r * W₁.a₄ + V.r ^ 2 * W₁.a₂ + V.r ^ 3 - V.t * W₁.a₃ - V.t ^ 2 - V.r * V.t * W₁.a₁ := by
    rw [← hVW, WeierstrassCurve.variableChange_a₆, ← mul_assoc, ← mul_pow, V.u.mul_inv, one_pow, one_mul]
  have hv2_le : v (2 : K) ≤ 1 := by simpa using val_natCast_le_one (R := R) (K := K) 2
  have hrst : v V.r ≤ 1 ∧ v V.s ≤ 1 ∧ v V.t ≤ 1 := by
    rcases lt_or_eq_of_le hv2_le with hv2_lt | hv2_eq
    · -- Residue characteristic 2: v(2) < 1, so v(3) = 1.
      have hv3 : v (3 : K) = 1 := by
        have h3eq : (3 : K) = 2 + 1 := by norm_num
        rw [h3eq, v.map_add_eq_of_lt_right (by simpa using hv2_lt), map_one]
      let N : WithZero (Multiplicative ℤ) := max (max (v V.r ^ 3) (v V.s ^ 6)) (v V.t ^ 2)
      have hN_le : N ≤ 1 := by
        by_contra hN_gt
        push Not at hN_gt
        have hN_pos : 0 < N := lt_trans zero_lt_one hN_gt
        have hr_le : v V.r ^ 3 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
        have hs_le : v V.s ^ 6 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
        have ht_le : v V.t ^ 2 ≤ N := le_max_right _ _
        -- Step 2a: v(s)^6 ≤ max 1 (v(r)^3)
        have hs6_le : v V.s ^ 6 ≤ max 1 (v V.r ^ 3) := by
          by_contra hs_gt
          push Not at hs_gt
          have h1s6 : 1 < v V.s ^ 6 := lt_of_le_of_lt (le_max_left _ _) hs_gt
          have hrs6 : v V.r ^ 3 < v V.s ^ 6 := lt_of_le_of_lt (le_max_right _ _) hs_gt
          have h1s : 1 < v V.s := by
            by_contra hle; push Not at hle
            exact not_le_of_gt h1s6 (pow_le_one₀ zero_le hle)
          have h1s2 : 1 < v V.s ^ 2 := one_lt_pow₀ h1s (by decide)
          have hss2 : v V.s < v V.s ^ 2 := by
            simpa [sq] using mul_lt_mul_of_pos_left h1s (lt_trans zero_lt_one h1s)
          have hrs2 : v V.r < v V.s ^ 2 := by
            by_contra hle; push Not at hle
            have hpow : (v V.s ^ 2) ^ 3 ≤ v V.r ^ 3 := pow_le_pow_left' hle 3
            rw [← pow_mul] at hpow
            exact not_le_of_gt hrs6 hpow
          have hs2_eq : V.s ^ 2 = W₁.a₂ - V.s * W₁.a₁ + 3 * V.r - (V.u : K) ^ 2 * W₂.a₂ := by
            linear_combination ha2
          have hlt1 : v W₁.a₂ < v V.s ^ 2 := lt_of_le_of_lt h1b h1s2
          have hlt2 : v (V.s * W₁.a₁) < v V.s ^ 2 := by
            rw [map_mul]
            exact lt_of_le_of_lt (mul_le_of_le_one_right' h1a) hss2
          have hlt3 : v (3 * V.r) < v V.s ^ 2 := by
            rw [map_mul, hv3, one_mul]; exact hrs2
          have hlt4 : v ((V.u : K) ^ 2 * W₂.a₂) < v V.s ^ 2 := by
            rw [map_mul, map_pow, hu_eq, one_pow, one_mul]
            exact lt_of_le_of_lt h2b h1s2
          have hlt_all : v (V.s ^ 2) < v V.s ^ 2 := by
            rw [hs2_eq]
            refine v.map_sub_lt ?_ hlt4
            refine v.map_add_lt ?_ hlt3
            exact v.map_sub_lt hlt1 hlt2
          rw [map_pow] at hlt_all
          exact lt_irrefl _ hlt_all
        -- Step 2b: v(r)^3 = N and v(t)^2 = N
        have hdiff_lt : v (V.r ^ 3 - V.t ^ 2) < N := by
          have hdiff_eq : V.r ^ 3 - V.t ^ 2 =
              (V.u : K) ^ 6 * W₂.a₆ - W₁.a₆ - V.r * W₁.a₄ - V.r ^ 2 * W₁.a₂ +
                V.t * W₁.a₃ + V.r * V.t * W₁.a₁ := by
            linear_combination -ha6
          have hpow6_lt : ∀ x : K, v x ^ 6 < N ^ 6 → v x < N := by
            intro x hx
            by_contra hle; push Not at hle
            exact not_le_of_gt hx (pow_le_pow_left' hle 6)
          have h1lt : (1 : WithZero (Multiplicative ℤ)) < N ^ 6 := one_lt_pow₀ hN_gt (by decide)
          have hN2 : N ^ 2 < N ^ 6 := pow_lt_pow_right₀ hN_gt (by decide)
          have hN3 : N ^ 3 < N ^ 6 := pow_lt_pow_right₀ hN_gt (by decide)
          have hN4 : N ^ 4 < N ^ 6 := pow_lt_pow_right₀ hN_gt (by decide)
          have hN5 : N ^ 5 < N ^ 6 := pow_lt_pow_right₀ hN_gt (by decide)
          have t1 : v ((V.u : K) ^ 6 * W₂.a₆) < N := hpow6_lt _ <| by
            rw [map_mul, map_pow, hu_eq, one_pow, one_mul]
            exact lt_of_le_of_lt (pow_le_one₀ zero_le h2e) h1lt
          have t2 : v W₁.a₆ < N := hpow6_lt _ <| lt_of_le_of_lt (pow_le_one₀ zero_le h1e) h1lt
          have t3 : v (V.r * W₁.a₄) < N := hpow6_lt _ <| by
            rw [map_mul, mul_pow]
            have h1 : v V.r ^ 6 * v W₁.a₄ ^ 6 ≤ v V.r ^ 6 :=
              mul_le_of_le_one_right' (pow_le_one₀ zero_le h1d)
            have h2 : v V.r ^ 6 = (v V.r ^ 3) ^ 2 := by rw [← pow_mul]
            exact lt_of_le_of_lt (h1.trans (h2.le.trans (pow_le_pow_left' hr_le 2))) hN2
          have t4 : v (V.r ^ 2 * W₁.a₂) < N := hpow6_lt _ <| by
            rw [map_mul, map_pow, mul_pow]
            have h1 : (v V.r ^ 2) ^ 6 * v W₁.a₂ ^ 6 ≤ (v V.r ^ 2) ^ 6 :=
              mul_le_of_le_one_right' (pow_le_one₀ zero_le h1b)
            have h2 : (v V.r ^ 2) ^ 6 = (v V.r ^ 3) ^ 4 := by rw [← pow_mul, ← pow_mul]
            exact lt_of_le_of_lt (h1.trans (h2.le.trans (pow_le_pow_left' hr_le 4))) hN4
          have t5 : v (V.t * W₁.a₃) < N := hpow6_lt _ <| by
            rw [map_mul, mul_pow]
            have h1 : v V.t ^ 6 * v W₁.a₃ ^ 6 ≤ v V.t ^ 6 :=
              mul_le_of_le_one_right' (pow_le_one₀ zero_le h1c)
            have h2 : v V.t ^ 6 = (v V.t ^ 2) ^ 3 := by rw [← pow_mul]
            exact lt_of_le_of_lt (h1.trans (h2.le.trans (pow_le_pow_left' ht_le 3))) hN3
          have t6 : v (V.r * V.t * W₁.a₁) < N := hpow6_lt _ <| by
            rw [map_mul, map_mul, mul_pow, mul_pow]
            have h1 : v V.r ^ 6 * v V.t ^ 6 * v W₁.a₁ ^ 6 ≤ v V.r ^ 6 * v V.t ^ 6 :=
              mul_le_of_le_one_right' (pow_le_one₀ zero_le h1a)
            have h2 : v V.r ^ 6 * v V.t ^ 6 = (v V.r ^ 3) ^ 2 * (v V.t ^ 2) ^ 3 := by
              rw [← pow_mul, ← pow_mul]
            have h3 : (v V.r ^ 3) ^ 2 * (v V.t ^ 2) ^ 3 ≤ N ^ 2 * N ^ 3 :=
              mul_le_mul' (pow_le_pow_left' hr_le 2) (pow_le_pow_left' ht_le 3)
            rw [← pow_add] at h3
            exact lt_of_le_of_lt (h1.trans (h2.le.trans h3)) hN5
          rw [hdiff_eq]
          exact v.map_add_lt (v.map_add_lt (v.map_sub_lt (v.map_sub_lt (v.map_sub_lt t1 t2) t3) t4) t5) t6
        have hrt_eq : v V.r ^ 3 = v V.t ^ 2 := by
          by_contra hne
          have hmax : v (V.r ^ 3 - V.t ^ 2) = max (v V.r ^ 3) (v V.t ^ 2) := by
            have hne' : v (V.r ^ 3) ≠ v (-(V.t ^ 2)) := by simpa [map_pow] using hne
            rw [sub_eq_add_neg, v.map_add_of_distinct_val hne', v.map_neg, map_pow, map_pow]
          have hmaxN : max (v V.r ^ 3) (v V.t ^ 2) = N := by
            apply le_antisymm (max_le hr_le ht_le)
            dsimp only [N]
            refine max_le (max_le (le_max_left _ _) ?_) (le_max_right _ _)
            refine le_trans hs6_le (max_le ?_ (le_max_left _ _))
            by_contra h1gt
            push Not at h1gt
            have hr1 : v V.r ^ 3 < 1 := lt_of_le_of_lt (le_max_left _ _) h1gt
            have ht1 : v V.t ^ 2 < 1 := lt_of_le_of_lt (le_max_right _ _) h1gt
            have hs1 : v V.s ^ 6 ≤ 1 := le_trans hs6_le (max_le le_rfl hr1.le)
            exact not_le_of_gt hN_gt (max_le (max_le hr1.le hs1) ht1.le)
          rw [hmax, hmaxN] at hdiff_lt
          exact lt_irrefl _ hdiff_lt
        have hr3_eq : v V.r ^ 3 = N := by
          apply le_antisymm hr_le
          dsimp only [N]
          refine max_le (max_le le_rfl ?_) hrt_eq.ge
          refine le_trans hs6_le (max_le ?_ le_rfl)
          by_contra hlt
          push Not at hlt
          have ht1 : v V.t ^ 2 < 1 := hrt_eq ▸ hlt
          have hs1 : v V.s ^ 6 ≤ 1 := le_trans hs6_le (max_le le_rfl hlt.le)
          exact not_le_of_gt hN_gt (max_le (max_le hlt.le hs1) ht1.le)
        -- Step 2c: Contradiction from 3 * r^2 in ha4!
        have h3r2_eq : 3 * V.r ^ 2 =
            (V.u : K) ^ 4 * W₂.a₄ - W₁.a₄ + V.s * W₁.a₃ - 2 * V.r * W₁.a₂ +
              V.t * W₁.a₁ + V.r * V.s * W₁.a₁ + 2 * V.s * V.t := by
          linear_combination -ha4
        have h3r2_val : v (3 * V.r ^ 2) ^ 6 = N ^ 4 := by
          rw [map_mul, map_pow, hv3, one_mul, ← pow_mul]
          have h12 : (2 : ℕ) * 6 = 3 * 4 := rfl
          rw [h12, pow_mul, hr3_eq]
        have hlt_3r2 : ∀ x : K, v x ^ 6 < N ^ 4 → v x < v (3 * V.r ^ 2) := by
          intro x hx
          by_contra hle; push Not at hle
          have hp := pow_le_pow_left' hle 6
          rw [h3r2_val] at hp
          exact not_le_of_gt hx hp
        have h1lt4 : (1 : WithZero (Multiplicative ℤ)) < N ^ 4 := one_lt_pow₀ hN_gt (by decide)
        have hN14 : N < N ^ 4 := by
          simpa using pow_lt_pow_right₀ hN_gt (show 1 < 4 by decide)
        have hN24 : N ^ 2 < N ^ 4 := pow_lt_pow_right₀ hN_gt (by decide)
        have hN34 : N ^ 3 < N ^ 4 := pow_lt_pow_right₀ hN_gt (by decide)
        have s1 : v ((V.u : K) ^ 4 * W₂.a₄) < v (3 * V.r ^ 2) := hlt_3r2 _ <| by
          rw [map_mul, map_pow, hu_eq, one_pow, one_mul]
          exact lt_of_le_of_lt (pow_le_one₀ zero_le h2d) h1lt4
        have s2 : v W₁.a₄ < v (3 * V.r ^ 2) := hlt_3r2 _ <|
          lt_of_le_of_lt (pow_le_one₀ zero_le h1d) h1lt4
        have s3 : v (V.s * W₁.a₃) < v (3 * V.r ^ 2) := hlt_3r2 _ <| by
          rw [map_mul, mul_pow]
          exact lt_of_le_of_lt (le_trans (mul_le_of_le_one_right' (pow_le_one₀ zero_le h1c)) hs_le) hN14
        have s4 : v (2 * V.r * W₁.a₂) < v (3 * V.r ^ 2) := hlt_3r2 _ <| by
          rw [map_mul, map_mul, mul_pow, mul_pow]
          have h1 : v (2 : K) ^ 6 * v V.r ^ 6 * v W₁.a₂ ^ 6 ≤ v V.r ^ 6 := by
            calc v (2 : K) ^ 6 * v V.r ^ 6 * v W₁.a₂ ^ 6
                ≤ v (2 : K) ^ 6 * v V.r ^ 6 := mul_le_of_le_one_right' (pow_le_one₀ zero_le h1b)
              _ ≤ v V.r ^ 6 := mul_le_of_le_one_left' (pow_le_one₀ zero_le hv2_le)
          have h2 : v V.r ^ 6 = (v V.r ^ 3) ^ 2 := by rw [← pow_mul]
          exact lt_of_le_of_lt (h1.trans (h2.le.trans (pow_le_pow_left' hr_le 2))) hN24
        have s5 : v (V.t * W₁.a₁) < v (3 * V.r ^ 2) := hlt_3r2 _ <| by
          rw [map_mul, mul_pow]
          have h1 : v V.t ^ 6 * v W₁.a₁ ^ 6 ≤ v V.t ^ 6 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le h1a)
          have h2 : v V.t ^ 6 = (v V.t ^ 2) ^ 3 := by rw [← pow_mul]
          exact lt_of_le_of_lt (h1.trans (h2.le.trans (pow_le_pow_left' ht_le 3))) hN34
        have s6 : v (V.r * V.s * W₁.a₁) < v (3 * V.r ^ 2) := hlt_3r2 _ <| by
          rw [map_mul, map_mul, mul_pow, mul_pow]
          have h1 : v V.r ^ 6 * v V.s ^ 6 * v W₁.a₁ ^ 6 ≤ v V.r ^ 6 * v V.s ^ 6 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le h1a)
          have h2 : v V.r ^ 6 * v V.s ^ 6 = (v V.r ^ 3) ^ 2 * v V.s ^ 6 := by rw [← pow_mul]
          have h3 : (v V.r ^ 3) ^ 2 * v V.s ^ 6 ≤ N ^ 2 * N :=
            mul_le_mul' (pow_le_pow_left' hr_le 2) hs_le
          have h4 : N ^ 2 * N = N ^ 3 := (pow_succ N 2).symm
          rw [h4] at h3
          exact lt_of_le_of_lt (h1.trans (h2.le.trans h3)) hN34
        have s7 : v (2 * V.s * V.t) < v (3 * V.r ^ 2) := hlt_3r2 _ <| by
          rw [map_mul, map_mul, mul_pow, mul_pow]
          have h26 : v (2 : K) ^ 6 < 1 := pow_lt_one₀ zero_le hv2_lt (by decide)
          have h1 : v V.s ^ 6 * v V.t ^ 6 ≤ N ^ 4 := by
            have h2 : v V.t ^ 6 = (v V.t ^ 2) ^ 3 := by rw [← pow_mul]
            rw [h2]
            have h3 : v V.s ^ 6 * (v V.t ^ 2) ^ 3 ≤ N * N ^ 3 :=
              mul_le_mul' hs_le (pow_le_pow_left' ht_le 3)
            have h4 : N * N ^ 3 = N ^ 4 := (pow_succ' N 3).symm
            rwa [h4] at h3
          have hN4_pos : 0 < N ^ 4 := pow_pos hN_pos 4
          calc v (2 : K) ^ 6 * v V.s ^ 6 * v V.t ^ 6
              = v (2 : K) ^ 6 * (v V.s ^ 6 * v V.t ^ 6) := mul_assoc _ _ _
            _ ≤ v (2 : K) ^ 6 * N ^ 4 := mul_le_mul' le_rfl h1
            _ < 1 * N ^ 4 := mul_lt_mul_of_pos_right h26 hN4_pos
            _ = N ^ 4 := one_mul _
        have hlt_all : v (3 * V.r ^ 2) < v (3 * V.r ^ 2) := by
          conv_lhs => rw [h3r2_eq]
          exact v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_sub_lt
            (v.map_add_lt (v.map_sub_lt s1 s2) s3) s4) s5) s6) s7
        exact lt_irrefl _ hlt_all
      have hr3 : v V.r ^ 3 ≤ 1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_le
      have hs6 : v V.s ^ 6 ≤ 1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_le
      have ht2 : v V.t ^ 2 ≤ 1 := le_trans (le_max_right _ _) hN_le
      refine ⟨?_, ?_, ?_⟩
      · by_contra h; push Not at h; exact not_le_of_gt (one_lt_pow₀ h (by decide)) hr3
      · by_contra h; push Not at h; exact not_le_of_gt (one_lt_pow₀ h (by decide)) hs6
      · by_contra h; push Not at h; exact not_le_of_gt (one_lt_pow₀ h (by decide)) ht2
    · -- Residue characteristic ≠ 2: v(2) = 1.
      have hvs : v V.s ≤ 1 := by
        have hs_eq : 2 * V.s = (V.u : K) * W₂.a₁ - W₁.a₁ := by linear_combination -ha1
        have h2s : v (2 * V.s) ≤ 1 := by
          rw [hs_eq]
          refine le_trans (v.map_sub _ _) (max_le ?_ h1a)
          rw [map_mul, hu_eq, one_mul]; exact h2a
        rwa [map_mul, hv2_eq, one_mul] at h2s
      have hvt_max : v V.t ≤ max 1 (v V.r) := by
        have ht_eq : 2 * V.t = (V.u : K) ^ 3 * W₂.a₃ - W₁.a₃ - V.r * W₁.a₁ := by
          linear_combination -ha3
        have h2t : v (2 * V.t) ≤ max 1 (v V.r) := by
          rw [ht_eq]
          refine le_trans (v.map_sub _ _) (max_le ?_ ?_)
          · refine le_trans (v.map_sub _ _) (max_le ?_ (le_trans h1c (le_max_left _ _)))
            rw [map_mul, map_pow, hu_eq, one_pow, one_mul]
            exact le_trans h2c (le_max_left _ _)
          · rw [map_mul]
            exact le_trans (mul_le_of_le_one_right' h1a) (le_max_right _ _)
        rwa [map_mul, hv2_eq, one_mul] at h2t
      have hvr : v V.r ≤ 1 := by
        by_contra hr_gt
        push Not at hr_gt
        have hvt_le : v V.t ≤ v V.r := le_trans hvt_max (max_le hr_gt.le le_rfl)
        have h1r3 : 1 < v V.r ^ 3 := one_lt_pow₀ hr_gt (by decide)
        have hrr3 : v V.r < v V.r ^ 3 := by
          simpa using pow_lt_pow_right₀ hr_gt (show 1 < 3 by decide)
        have hr2r3 : v V.r ^ 2 < v V.r ^ 3 := pow_lt_pow_right₀ hr_gt (by decide)
        have hr3_eq : V.r ^ 3 =
            (V.u : K) ^ 6 * W₂.a₆ - W₁.a₆ - V.r * W₁.a₄ - V.r ^ 2 * W₁.a₂ +
              V.t * W₁.a₃ + V.t ^ 2 + V.r * V.t * W₁.a₁ := by
          linear_combination -ha6
        have t1 : v ((V.u : K) ^ 6 * W₂.a₆) < v V.r ^ 3 := by
          rw [map_mul, map_pow, hu_eq, one_pow, one_mul]; exact lt_of_le_of_lt h2e h1r3
        have t2 : v W₁.a₆ < v V.r ^ 3 := lt_of_le_of_lt h1e h1r3
        have t3 : v (V.r * W₁.a₄) < v V.r ^ 3 := by
          rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h1d) hrr3
        have t4 : v (V.r ^ 2 * W₁.a₂) < v V.r ^ 3 := by
          rw [map_mul, map_pow]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h1b) hr2r3
        have t5 : v (V.t * W₁.a₃) < v V.r ^ 3 := by
          rw [map_mul]; exact lt_of_le_of_lt (le_trans (mul_le_of_le_one_right' h1c) hvt_le) hrr3
        have t6 : v (V.t ^ 2) < v V.r ^ 3 := by
          rw [map_pow]; exact lt_of_le_of_lt (pow_le_pow_left' hvt_le 2) hr2r3
        have t7 : v (V.r * V.t * W₁.a₁) < v V.r ^ 3 := by
          rw [map_mul, map_mul]
          have h1 : v V.r * v V.t * v W₁.a₁ ≤ v V.r * v V.t := mul_le_of_le_one_right' h1a
          have h2 : v V.r * v V.t ≤ v V.r ^ 2 := by
            rw [sq]; exact mul_le_mul' le_rfl hvt_le
          exact lt_of_le_of_lt (le_trans h1 h2) hr2r3
        have hlt_all : v (V.r ^ 3) < v V.r ^ 3 := by
          rw [hr3_eq]
          exact v.map_add_lt (v.map_add_lt (v.map_add_lt
            (v.map_sub_lt (v.map_sub_lt (v.map_sub_lt t1 t2) t3) t4) t5) t6) t7
        rw [map_pow] at hlt_all
        exact lt_irrefl _ hlt_all
      exact ⟨hvr, hvs, le_trans hvt_max (max_le le_rfl hvr)⟩
  have hu_mem : (V.u : K) ∈ MonoidHom.mker (valuation K (maximalIdeal R)) := hu
  rw [IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid, Submonoid.mem_map] at hu_mem
  obtain ⟨u₀_val, hu₀_unit, hu₀_eq⟩ := hu_mem
  let u₀ : Rˣ := hu₀_unit.unit
  obtain ⟨r₀, hr₀⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hrst.1
  obtain ⟨s₀, hs₀⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hrst.2.1
  obtain ⟨t₀, ht₀⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hrst.2.2
  refine ⟨⟨u₀, r₀, s₀, t₀⟩, ?_⟩
  ext
  · change algebraMap R K (u₀ : R) = (V.u : K)
    exact hu₀_eq
  · exact hr₀
  · exact hs₀
  · exact ht₀

/- ### Part 4: Local polynomial invariance over any DVR -/

private lemma localPolynomial_variableChange {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (D : WeierstrassCurve.VariableChange K) :
    (D • W).localPolynomial R = W.localPolynomial R := by
  let W₁ := W.minimal R
  let W₂ := (D • W).minimal R
  let C₁ : WeierstrassCurve.VariableChange K := (W.exists_isMinimal R).choose
  let C₂ : WeierstrassCurve.VariableChange K := ((D • W).exists_isMinimal R).choose
  have hW₁ : W₁ = C₁ • W := rfl
  have hW₂ : W₂ = C₂ • (D • W) := rfl
  let V : WeierstrassCurve.VariableChange K := C₂ * D * C₁⁻¹
  have hVW : V • W₁ = W₂ := by
    rw [hW₁, hW₂]
    simp only [V, mul_smul, inv_smul_smul]
  have hW₁_min : W₁.IsMinimal R := inferInstance
  have hW₂_min : W₂.IsMinimal R := inferInstance
  have hW₁_int : W₁.IsIntegral R := inferInstance
  have hW₂_int : W₂.IsIntegral R := inferInstance
  have hW₁_ell : W₁.IsElliptic := by rw [hW₁]; infer_instance
  let v := valuation K (maximalIdeal R)
  have hΔ_le1 : v W₂.Δ ≤ v W₁.Δ := by
    have h1 := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W₁
    have h2 := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W₂
    by_contra hgt
    push Not at hgt
    have hle_aux : WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W₁) ≤
        WeierstrassCurve.valuation_Δ_aux R (V • W₁) := by
      change (WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W₁) :
          WithZero (Multiplicative ℤ)) ≤
        (WeierstrassCurve.valuation_Δ_aux R (V • W₁) : WithZero (Multiplicative ℤ))
      rw [one_smul, hVW, h1, h2]
      exact hgt.le
    have hmax := hW₁_min.val_Δ_maximal.2 (by dsimp only; rwa [hVW]) hle_aux
    have hle : (WeierstrassCurve.valuation_Δ_aux R (V • W₁) : WithZero (Multiplicative ℤ)) ≤
        (WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W₁) :
          WithZero (Multiplicative ℤ)) := hmax
    rw [one_smul, hVW, h1, h2] at hle
    exact not_le_of_gt hgt hle
  have hΔ_le2 : v W₁.Δ ≤ v W₂.Δ := by
    have hVinv : V⁻¹ • W₂ = W₁ := by rw [← hVW, inv_smul_smul]
    have h1 := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W₁
    have h2 := WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W₂
    by_contra hgt
    push Not at hgt
    have hle_aux : WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W₂) ≤
        WeierstrassCurve.valuation_Δ_aux R (V⁻¹ • W₂) := by
      change (WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W₂) :
          WithZero (Multiplicative ℤ)) ≤
        (WeierstrassCurve.valuation_Δ_aux R (V⁻¹ • W₂) : WithZero (Multiplicative ℤ))
      rw [one_smul, hVinv, h1, h2]
      exact hgt.le
    have hmax := hW₂_min.val_Δ_maximal.2 (by dsimp only; rwa [hVinv]) hle_aux
    have hle : (WeierstrassCurve.valuation_Δ_aux R (V⁻¹ • W₂) : WithZero (Multiplicative ℤ)) ≤
        (WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W₂) :
          WithZero (Multiplicative ℤ)) := hmax
    rw [one_smul, hVinv, h1, h2] at hle
    exact not_le_of_gt hgt hle
  have hΔ_eq : v W₂.Δ = v W₁.Δ := le_antisymm hΔ_le1 hΔ_le2
  have hu_val : v (V.u : K) = 1 := by
    have hΔ_ne : W₁.Δ ≠ 0 := W₁.isUnit_Δ.ne_zero
    have hvΔ_ne : v W₁.Δ ≠ 0 := (Valuation.ne_zero_iff v).mpr hΔ_ne
    have hΔV : W₂.Δ = ((V.u⁻¹ : Kˣ) : K) ^ 12 * W₁.Δ := by
      rw [← hVW, WeierstrassCurve.variableChange_Δ]
    rw [hΔV, map_mul, map_pow] at hΔ_eq
    have h12 : v ((V.u⁻¹ : Kˣ) : K) ^ 12 = 1 := by
      have hmul : v ((V.u⁻¹ : Kˣ) : K) ^ 12 * v W₁.Δ = 1 * v W₁.Δ := by
        rw [one_mul]; exact hΔ_eq
      exact mul_right_cancel₀ hvΔ_ne hmul
    have huinv : v ((V.u⁻¹ : Kˣ) : K) = 1 := by
      rcases lt_trichotomy (v ((V.u⁻¹ : Kˣ) : K)) 1 with hlt | heq | hgt
      · exact absurd h12 (ne_of_lt (pow_lt_one₀ zero_le hlt (by decide)))
      · exact heq
      · exact absurd h12 (ne_of_gt (one_lt_pow₀ hgt (by decide)))
    have hmul1 : v (V.u : K) * v ((V.u⁻¹ : Kˣ) : K) = 1 := by
      rw [← map_mul, V.u.mul_inv, map_one]
    rwa [huinv, mul_one] at hmul1
  obtain ⟨V₀, hV₀⟩ := exists_integral_variableChange W₁ W₂ V hVW hu_val
  have hI_eq : V₀ • W₁.integralModel R = W₂.integralModel R := by
    have hbase : (V₀ • W₁.integralModel R).map (algebraMap R K) =
        (W₂.integralModel R).map (algebraMap R K) := by
      rw [← WeierstrassCurve.map_variableChange]
      change (V₀.baseChange K) • ((W₁.integralModel R).baseChange K) =
        (W₂.integralModel R).baseChange K
      rw [hV₀, WeierstrassCurve.baseChange_integralModel_eq R W₁,
        WeierstrassCurve.baseChange_integralModel_eq R W₂, hVW]
    have hinj := IsFractionRing.injective R K
    ext
    · exact hinj (by simpa [WeierstrassCurve.map] using congrArg WeierstrassCurve.a₁ hbase)
    · exact hinj (by simpa [WeierstrassCurve.map] using congrArg WeierstrassCurve.a₂ hbase)
    · exact hinj (by simpa [WeierstrassCurve.map] using congrArg WeierstrassCurve.a₃ hbase)
    · exact hinj (by simpa [WeierstrassCurve.map] using congrArg WeierstrassCurve.a₄ hbase)
    · exact hinj (by simpa [WeierstrassCurve.map] using congrArg WeierstrassCurve.a₆ hbase)
  have hred_eq : W₂.reduction R = (V₀.map (residue R)) • W₁.reduction R := by
    simp only [WeierstrassCurve.reduction, ← hI_eq, WeierstrassCurve.map_variableChange]
  have hc4_eq : v W₂.c₄ = v W₁.c₄ := by
    have hc4V : W₂.c₄ = ((V.u⁻¹ : Kˣ) : K) ^ 4 * W₁.c₄ := by
      rw [← hVW, WeierstrassCurve.variableChange_c₄]
    have huinv : v ((V.u⁻¹ : Kˣ) : K) = 1 := by
      have hmul1 : v (V.u : K) * v ((V.u⁻¹ : Kˣ) : K) = 1 := by
        rw [← map_mul, V.u.mul_inv, map_one]
      rwa [hu_val, one_mul] at hmul1
    rw [hc4V, map_mul, map_pow, huinv, one_pow, one_mul]
  have hgood_iff : W₂.HasGoodReduction R ↔ W₁.HasGoodReduction R := by
    simp only [WeierstrassCurve.hasGoodReduction_iff, hW₁_min, hW₂_min, true_and]
    exact ⟨fun h => hΔ_eq.symm.trans h, fun h => hΔ_eq.trans h⟩
  have hmult_iff : W₂.HasMultiplicativeReduction R ↔ W₁.HasMultiplicativeReduction R := by
    simp only [WeierstrassCurve.hasMultiplicativeReduction_iff, hW₁_min, hW₂_min, true_and]
    rw [hΔ_eq, hc4_eq]
  have hsplit_iff : W₂.HasSplitMultiplicativeReduction R ↔ W₁.HasSplitMultiplicativeReduction R := by
    simp only [WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
    have hsp : ((tangentPoly (W₂.integralModel R)).map (residue R)).Splits ↔
        ((tangentPoly (W₁.integralModel R)).map (residue R)).Splits := by
      rw [← hI_eq, tangentPoly_variableChange]
      let uκ : (ResidueField R)ˣ := Units.map (residue R) V₀.u
      let uinvκ : (ResidueField R)ˣ := Units.map (residue R) V₀.u⁻¹
      let sκ : ResidueField R := residue R V₀.s
      have hmap : (C (((V₀.u⁻¹ : Rˣ) : R) ^ 6) *
          (tangentPoly (W₁.integralModel R)).comp (C (V₀.u : R) * X + C V₀.s)).map (residue R) =
          C ((uinvκ : ResidueField R) ^ 6) *
            ((tangentPoly (W₁.integralModel R)).map (residue R)).comp (C (uκ : ResidueField R) * X + C sκ) := by
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp,
          Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Polynomial.map_C, map_pow]
        rfl
      rw [hmap]
      have hc_ne : ((uinvκ : ResidueField R) ^ 6) ≠ 0 := pow_ne_zero 6 uinvκ.ne_zero
      constructor
      · intro h
        have h2 := h.C_mul (((uinvκ : ResidueField R) ^ 6)⁻¹)
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at h2
        exact (splits_comp_linear_iff uκ sκ).mp h2
      · intro h
        exact ((splits_comp_linear_iff uκ sκ).mpr h).C_mul _
    exact ⟨fun ⟨hm, hs⟩ => ⟨hmult_iff.mp hm, hsp.mp hs⟩,
      fun ⟨hm, hs⟩ => ⟨hmult_iff.mpr hm, hsp.mpr hs⟩⟩
  unfold WeierstrassCurve.localPolynomial
  change (if W₂.HasGoodReduction R then _ else if W₂.HasSplitMultiplicativeReduction R then _
      else if W₂.HasMultiplicativeReduction R then _ else _) =
    (if W₁.HasGoodReduction R then _ else if W₁.HasSplitMultiplicativeReduction R then _
      else if W₁.HasMultiplicativeReduction R then _ else _)
  by_cases hg : W₁.HasGoodReduction R
  · rw [if_pos (hgood_iff.mpr hg), if_pos hg]
    have hred_ell : (W₁.reduction R).IsElliptic :=
      (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hg
    rw [hred_eq, card_point_variableChange (W₁.reduction R) (V₀.map (residue R))]
  · rw [if_neg (mt hgood_iff.mp hg), if_neg hg]
    by_cases hs : W₁.HasSplitMultiplicativeReduction R
    · rw [if_pos (hsplit_iff.mpr hs), if_pos hs]
    · rw [if_neg (mt hsplit_iff.mp hs), if_neg hs]
      by_cases hm : W₁.HasMultiplicativeReduction R
      · rw [if_pos (hmult_iff.mpr hm), if_pos hm]
      · rw [if_neg (mt hmult_iff.mp hm), if_neg hm]

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H2

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3.H2 := by
  intro E hE C
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  congr 2
  have hbc : (C • E).baseChange (p.adicCompletion ℚ) =
      (C.baseChange (p.adicCompletion ℚ)) • (E.baseChange (p.adicCompletion ℚ)) :=
    (WeierstrassCurve.map_variableChange E C (algebraMap ℚ (p.adicCompletion ℚ))).symm
  have : (E.baseChange (p.adicCompletion ℚ)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    change IsUnit ((E.map (algebraMap ℚ (p.adicCompletion ℚ))).Δ)
    rw [WeierstrassCurve.map_Δ]
    exact E.isUnit_Δ.map _
  rw [hbc]
  exact congrArg _
    (OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H2.localPolynomial_variableChange
      (R := p.adicCompletionIntegers ℚ)
      (E.baseChange (p.adicCompletion ℚ)) (C.baseChange (p.adicCompletion ℚ)))
