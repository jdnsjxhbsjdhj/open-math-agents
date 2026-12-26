import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/drdedge/open-math-agents/blob/6e4518cb921b0c4cdef1d97e7f9c66ca1f1d3318/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H2.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/23823dd411f02df519f4264c9035d5069683ada7/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H3.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/a9507475e20f1826c85bc4b96b424154c6ae142d/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H4.lean

-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_addEquiv_point_variableChange.lean
-- Change of variables adapted from Fermat's Last Theorem in Lean 4.
-- Copyright 2026 Anthropic, PBC. Apache-2.0.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a51dc7e914b5c91bcc0620e29da9bfbf8e5780a3/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H2.R1.H3.lean

namespace PointDescend

open WeierstrassCurve

section Transport

variable {K : Type} [Field K] (C : VariableChange K) (W : WeierstrassCurve K)

private def ptX (x : K) : K := (↑C.u⁻¹ : K) ^ 2 * (x - C.r)

private def ptY (x y : K) : K := (↑C.u⁻¹ : K) ^ 3 * (y - C.s * x + (C.s * C.r - C.t))

private lemma ptX_injective : Function.Injective (ptX C) := by
  intro x y he
  unfold ptX at he
  have h := mul_left_cancel₀ (pow_ne_zero 2 C.u⁻¹.ne_zero) he
  linear_combination h

private lemma ptY_injective (x : K) : Function.Injective (ptY C x) := by
  intro y z he
  unfold ptY at he
  have h := mul_left_cancel₀ (pow_ne_zero 3 C.u⁻¹.ne_zero) he
  linear_combination h

private lemma negY_pt (x y : K) :
    (C • W).toAffine.negY (ptX C x) (ptY C x y) = ptY C x (W.toAffine.negY x y) := by
  simp only [Affine.negY, ptX, ptY, variableChange_a₁, variableChange_a₃]
  ring

private lemma addX_pt (x₁ x₂ ℓ : K) :
    (C • W).toAffine.addX (ptX C x₁) (ptX C x₂) (↑C.u⁻¹ * (ℓ - C.s)) =
      ptX C (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, ptX, variableChange_a₁, variableChange_a₂]
  ring

private lemma addY_pt (x₁ x₂ y₁ ℓ : K) :
    (C • W).toAffine.addY (ptX C x₁) (ptX C x₂) (ptY C x₁ y₁) (↑C.u⁻¹ * (ℓ - C.s)) =
      ptY C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, ptX, ptY, variableChange_a₁,
    variableChange_a₂, variableChange_a₃]
  ring

private lemma evalEval_polynomial_pt (x y : K) :
    (C • W).toAffine.polynomial.evalEval (ptX C x) (ptY C x y) =
      ↑C.u⁻¹ ^ 6 * W.toAffine.polynomial.evalEval x y := by
  rw [Affine.evalEval_polynomial, Affine.evalEval_polynomial]
  simp only [ptX, ptY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆]
  ring

private lemma evalEval_polynomialX_pt (x y : K) :
    (C • W).toAffine.polynomialX.evalEval (ptX C x) (ptY C x y) =
      ↑C.u⁻¹ ^ 4 * (W.toAffine.polynomialX.evalEval x y
        + C.s * W.toAffine.polynomialY.evalEval x y) := by
  rw [Affine.evalEval_polynomialX, Affine.evalEval_polynomialX, Affine.evalEval_polynomialY]
  simp only [ptX, ptY, variableChange_a₁, variableChange_a₂, variableChange_a₄]
  ring

private lemma evalEval_polynomialY_pt (x y : K) :
    (C • W).toAffine.polynomialY.evalEval (ptX C x) (ptY C x y) =
      ↑C.u⁻¹ ^ 3 * W.toAffine.polynomialY.evalEval x y := by
  rw [Affine.evalEval_polynomialY, Affine.evalEval_polynomialY]
  simp only [ptX, ptY, variableChange_a₁, variableChange_a₃]
  ring

private lemma equation_pt_iff (x y : K) :
    (C • W).toAffine.Equation (ptX C x) (ptY C x y) ↔ W.toAffine.Equation x y := by
  rw [Affine.Equation, Affine.Equation, evalEval_polynomial_pt,
    (C.u⁻¹.isUnit.pow 6).mul_right_eq_zero]

private lemma nonsingular_pt_iff (x y : K) :
    (C • W).toAffine.Nonsingular (ptX C x) (ptY C x y) ↔ W.toAffine.Nonsingular x y := by
  rw [Affine.Nonsingular, Affine.Nonsingular, equation_pt_iff, evalEval_polynomialX_pt,
    evalEval_polynomialY_pt]
  simp only [ne_eq, (C.u⁻¹.isUnit.pow 4).mul_right_eq_zero, (C.u⁻¹.isUnit.pow 3).mul_right_eq_zero]
  refine and_congr_right fun _ => ?_
  by_cases hY : W.toAffine.polynomialY.evalEval x y = 0
  · simp only [hY, mul_zero, add_zero, not_true_eq_false, or_false]
  · simp only [hY, not_false_eq_true, or_true]

variable [DecidableEq K]

private lemma slope_pt {x₁ x₂ y₁ y₂ : K} (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (ptX C x₁) (ptX C x₂) (ptY C x₁ y₁) (ptY C x₂ y₂) =
      ↑C.u⁻¹ * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have hu : (↑C.u⁻¹ : K) ≠ 0 := C.u⁻¹.ne_zero
  have hu' : (↑C.u : K) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    obtain rfl : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx
    have hy' : ptY C x₁ y₁ ≠ (C • W).toAffine.negY (ptX C x₁) (ptY C x₁ y₁) := by
      rw [negY_pt]
      exact fun h => hy (ptY_injective C x₁ h)
    have hB : W.toAffine.polynomialY.evalEval x₁ y₁ ≠ 0 := by
      rw [Affine.evalEval_polynomialY]
      intro h
      apply hy
      simp only [Affine.negY]
      linear_combination h
    rw [Affine.slope_of_Y_ne_eq_evalEval rfl hy', Affine.slope_of_Y_ne_eq_evalEval rfl hy,
      evalEval_polynomialX_pt, evalEval_polynomialY_pt]
    field_simp <;> ring
  · have hx' : ptX C x₁ ≠ ptX C x₂ := fun h => hx (ptX_injective C h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hden : ptX C x₁ - ptX C x₂ = ↑C.u⁻¹ ^ 2 * (x₁ - x₂) := by
      simp only [ptX]
      ring
    have hnum : ptY C x₁ y₁ - ptY C x₂ y₂ = ↑C.u⁻¹ ^ 3 * ((y₁ - y₂) - C.s * (x₁ - x₂)) := by
      simp only [ptY]
      ring
    rw [hden, hnum]
    field_simp <;> ring

private noncomputable def pointFun : W.toAffine.Point → (C • W).toAffine.Point
  | 0 => 0
  | .some x y h => .some (ptX C x) (ptY C x y) ((nonsingular_pt_iff C W x y).mpr h)

private noncomputable def pointMap : W.toAffine.Point →+ (C • W).toAffine.Point where
  toFun := pointFun C W
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
      · rcases hxy with ⟨rfl, rfl⟩
        rw [Affine.Point.add_of_Y_eq rfl rfl]
        simp only [pointFun]
        exact (Affine.Point.add_of_Y_eq rfl (negY_pt C W x₁ y₂).symm).symm
      · have hxy' : ¬(ptX C x₁ = ptX C x₂ ∧ ptY C x₁ y₁ =
            (C • W).toAffine.negY (ptX C x₂) (ptY C x₂ y₂)) := by
          rintro ⟨hx, hy⟩
          obtain rfl := ptX_injective C hx
          rw [negY_pt] at hy
          exact hxy ⟨rfl, ptY_injective C x₁ hy⟩
        rw [Affine.Point.add_some hxy]
        simp only [pointFun]
        rw [Affine.Point.add_some hxy', Affine.Point.some.injEq,
          slope_pt C W h₁.1 h₂.1 hxy, addX_pt, addY_pt]
        exact ⟨rfl, rfl⟩

private lemma pointMap_injective : Function.Injective (pointMap C W) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro (_ | ⟨x, y, h⟩) he
  · rfl
  · exact (Affine.Point.some_ne_zero ((nonsingular_pt_iff C W x y).mpr h) he).elim

end Transport

private lemma transfer {F : Type} [Field F] (E D : WeierstrassCurve F) (C : VariableChange F)
    (h : C • E = D) (L : Type) [Field L] [Algebra F L] [DecidableEq L] :
    ∃ j : (E.baseChange L).toAffine.Point →+ (D.baseChange L).toAffine.Point,
      Function.Injective j ∧ ∀ (σ : L →ₐ[F] L) P,
      Affine.Point.map (W' := D.toAffine) σ (j P) =
        j (Affine.Point.map (W' := E.toAffine) σ P) := by
  let A := C.map (algebraMap F L)
  let M := E.baseChange L
  have he : D.baseChange L = A • M := by
    unfold A M WeierstrassCurve.baseChange
    rw [map_variableChange, h]
  have hex : ∃ j : (E.baseChange L).toAffine.Point →+ (D.baseChange L).toAffine.Point,
      Function.Injective j ∧ ∀ (x y : L) (hx : M.toAffine.Nonsingular x y),
      ∃ hy : (D.baseChange L).toAffine.Nonsingular (ptX A x) (ptY A x y),
        j (.some x y hx) = .some _ _ hy := by
    rw [he]
    exact ⟨pointMap A M, pointMap_injective A M, fun x y hx =>
      ⟨(nonsingular_pt_iff A M x y).mpr hx, rfl⟩⟩
  obtain ⟨j, hi, hj⟩ := hex
  refine ⟨j, hi, ?_⟩
  rintro σ (_ | ⟨x,y,hx⟩)
  · change Affine.Point.map (W' := D.toAffine) σ (j 0) = j 0
    rw [map_zero, map_zero]
  obtain ⟨hy,hy'⟩ := hj x y hx
  have hx' := ((E.toAffine.baseChange_nonsingular σ.injective ..).mpr hx)
  obtain ⟨hy₂,hy₂'⟩ := hj (σ x) (σ y) hx'
  erw [hy', Affine.Point.map_some, Affine.Point.map_some, hy₂', Affine.Point.some.injEq]
  simp [ptX, ptY, A, VariableChange.map, Units.val_inv_eq_inv_val]

end PointDescend

namespace GoodPrimePointCount

open IsDedekindDomain NumberField WeierstrassCurve IsDiscreteValuationRing IsLocalRing
open IsDedekindDomain.HeightOneSpectrum Polynomial
open scoped Classical

private lemma variableChange_integral_of_integral_val_le_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (C : VariableChange K)
    [hW : W.IsIntegral R] [hCW : (C • W).IsIntegral R]
    (hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) ≤ 1) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) C.r ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.s ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.t ≤ 1 := by
  let val : Valuation K (WithZero (Multiplicative ℤ)) :=
    valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hmem : ∀ a : K, (∃ x : R, algebraMap R K x = a) → val a ≤ 1 := by
    rintro a ⟨x, rfl⟩
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) x
  have ha1 : val W.a₁ ≤ 1 := hmem _ ⟨(W.integralModel R).a₁, integralModel_a₁_eq R W⟩
  have ha2 : val W.a₂ ≤ 1 := hmem _ ⟨(W.integralModel R).a₂, integralModel_a₂_eq R W⟩
  have ha3 : val W.a₃ ≤ 1 := hmem _ ⟨(W.integralModel R).a₃, integralModel_a₃_eq R W⟩
  have ha4 : val W.a₄ ≤ 1 := hmem _ ⟨(W.integralModel R).a₄, integralModel_a₄_eq R W⟩
  have ha6 : val W.a₆ ≤ 1 := hmem _ ⟨(W.integralModel R).a₆, integralModel_a₆_eq R W⟩
  have ha1' : val (C • W).a₁ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₁, integralModel_a₁_eq R (C • W)⟩
  have ha2' : val (C • W).a₂ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₂, integralModel_a₂_eq R (C • W)⟩
  have ha3' : val (C • W).a₃ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₃, integralModel_a₃_eq R (C • W)⟩
  have ha4' : val (C • W).a₄ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₄, integralModel_a₄_eq R (C • W)⟩
  have ha6' : val (C • W).a₆ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₆, integralModel_a₆_eq R (C • W)⟩
  have hmul_le : ∀ n : ℕ, ∀ x : K, val x ≤ 1 → val ((C.u : K) ^ n * x) ≤ 1 := by
    intro n x hx; rw [map_mul, map_pow]; exact mul_le_one' (pow_le_one₀ zero_le' hu) hx
  have heq1 : val (W.a₁ + 2 * C.s) ≤ 1 := by
    have h : (C.u : K) * (C • W).a₁ = W.a₁ + 2 * C.s := by
      simp [WeierstrassCurve.variableChange_a₁, ← mul_assoc]
    rw [← h]; simpa using hmul_le 1 _ ha1'
  have heq2 : val (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) ≤ 1 := by
    have h : (C.u : K) ^ 2 * (C • W).a₂ = W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2 := by
      simp only [WeierstrassCurve.variableChange_a₂, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
    rw [← h]; exact hmul_le 2 _ ha2'
  have heq3 : val (W.a₃ + C.r * W.a₁ + 2 * C.t) ≤ 1 := by
    have h : (C.u : K) ^ 3 * (C • W).a₃ = W.a₃ + C.r * W.a₁ + 2 * C.t := by
      simp only [WeierstrassCurve.variableChange_a₃, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
    rw [← h]; exact hmul_le 3 _ ha3'
  have heq4 : val (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
      3 * C.r ^ 2 - 2 * C.s * C.t) ≤ 1 := by
    have h : (C.u : K) ^ 4 * (C • W).a₄ = W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
        (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t := by
      simp only [WeierstrassCurve.variableChange_a₄, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
    rw [← h]; exact hmul_le 4 _ ha4'
  have heq6 : val (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
      C.r * C.t * W.a₁) ≤ 1 := by
    have h : (C.u : K) ^ 6 * (C • W).a₆ = W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 -
        C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁ := by
      simp only [WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
    rw [← h]; exact hmul_le 6 _ ha6'
  have h2le : val (2 : K) ≤ 1 := hmem _ ⟨(2 : R), map_ofNat _ 2⟩
  have h3le : val (3 : K) ≤ 1 := hmem _ ⟨(3 : R), map_ofNat _ 3⟩
  have hadd_lt : ∀ {a b c : K}, val a < val c → val b < val c → val (a + b) < val c :=
    fun {a b _} ha hb => (val.map_add a b).trans_lt (max_lt ha hb)
  have hsub_lt : ∀ {a b c : K}, val a < val c → val b < val c → val (a - b) < val c :=
    fun {a b _} ha hb => (val.map_sub a b).trans_lt (max_lt ha hb)
  have hs_le_r : val C.s > 1 → val C.s ^ 2 ≤ val C.r := by
    intro hs; by_contra hlt; push Not at hlt
    have h1 : val (3 * C.r) < val (C.s ^ 2) := by
      rw [map_mul, map_pow]; exact (mul_le_of_le_one_left zero_le' h3le).trans_lt hlt
    have h2 : val (W.a₂ - C.s * W.a₁) < val (C.s ^ 2) := by
      refine hsub_lt (ha2.trans_lt (by rw [map_pow]; exact one_lt_pow₀ hs (by norm_num))) ?_
      rw [map_mul, map_pow, sq]
      exact (mul_le_of_le_one_right zero_le' ha1).trans_lt (lt_mul_of_one_lt_right (zero_lt_one.trans hs) hs)
    have hsum : val (W.a₂ - C.s * W.a₁ + 3 * C.r) < val (-(C.s ^ 2)) := by
      rw [Valuation.map_neg]; exact hadd_lt h2 h1
    have hdom : val (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) = val (C.s ^ 2) := by
      rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_right val hsum, Valuation.map_neg]
    rw [hdom, map_pow] at heq2; exact not_lt_of_ge heq2 (one_lt_pow₀ hs (by norm_num))
  have ht_le_r : val C.t > 1 → val C.t ^ 2 ≤ val C.r ^ 3 := by
    intro ht; by_contra hlt; push Not at hlt
    have hr_lt_t : val C.r < val C.t := by
      by_contra hge; push Not at hge
      have h3 : val C.t ^ 3 ≤ val C.r ^ 3 := pow_le_pow_left' hge 3
      have h23 : val C.t ^ 2 < val C.t ^ 3 := pow_lt_pow_right₀ ht (by norm_num)
      exact not_lt_of_ge (h23.le.trans h3) hlt
    have h_a6 : val W.a₆ < val (C.t ^ 2) := ha6.trans_lt (by rw [map_pow]; exact one_lt_pow₀ ht (by norm_num))
    have h_ra4 : val (C.r * W.a₄) < val (C.t ^ 2) := by
      rw [map_mul, map_pow, sq]
      exact (mul_le_of_le_one_right zero_le' ha4).trans_lt
        (hr_lt_t.trans (lt_mul_of_one_lt_right (zero_lt_one.trans ht) ht))
    have h_r2a2 : val (C.r ^ 2 * W.a₂) < val (C.t ^ 2) := by
      rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_right zero_le' ha2).trans_lt (pow_lt_pow_left₀ hr_lt_t zero_le' (by norm_num))
    have h_r3 : val (C.r ^ 3) < val (C.t ^ 2) := by rw [map_pow, map_pow]; exact hlt
    have h_ta3 : val (C.t * W.a₃) < val (C.t ^ 2) := by
      rw [map_mul, map_pow, sq]
      exact (mul_le_of_le_one_right zero_le' ha3).trans_lt (lt_mul_of_one_lt_right (zero_lt_one.trans ht) ht)
    have h_rta1 : val (C.r * C.t * W.a₁) < val (C.t ^ 2) := by
      rw [map_mul, map_mul, map_pow, sq]
      exact (mul_le_of_le_one_right zero_le' ha1).trans_lt (mul_lt_mul_of_pos_right hr_lt_t (zero_lt_one.trans ht))
    have hrest : val (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) < val (-(C.t ^ 2)) := by
      rw [Valuation.map_neg]
      exact hsub_lt (hsub_lt (hadd_lt (hadd_lt (hadd_lt h_a6 h_ra4) h_r2a2) h_r3) h_ta3) h_rta1
    have hrew : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
        C.r * C.t * W.a₁ =
        (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.r * C.t * W.a₁) +
          (-(C.t ^ 2)) := by ring
    rw [hrew, Valuation.map_add_eq_of_lt_right val hrest, Valuation.map_neg, map_pow] at heq6
    exact not_lt_of_ge heq6 (one_lt_pow₀ ht (by norm_num))
  have hr : val C.r ≤ 1 := by
    by_contra hr_gt; push Not at hr_gt
    have hs_sq_le : val C.s ^ 2 ≤ val C.r := by
      by_cases hs : val C.s > 1
      · exact hs_le_r hs
      · push Not at hs; exact (pow_le_one₀ zero_le' hs).trans hr_gt.le
    have ht_sq_le : val C.t ^ 2 ≤ val C.r ^ 3 := by
      by_cases ht : val C.t > 1
      · exact ht_le_r ht
      · push Not at ht; exact (pow_le_one₀ zero_le' ht).trans (one_lt_pow₀ hr_gt (by norm_num)).le
    by_cases h3unit : val (3 : K) = 1
    · have h2lt : val (2 : K) < 1 ∨ val (2 : K) = 1 := lt_or_eq_of_le h2le
      have h_2st : val (2 * C.s * C.t) < val (3 * C.r ^ 2) := by
        rw [map_mul, map_mul, map_mul, map_pow, h3unit, one_mul]
        rcases h2lt with h2l | h2e
        · have hst2 : (val C.s * val C.t) ^ 2 ≤ (val C.r ^ 2) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            calc val C.s ^ 2 * val C.t ^ 2 ≤ val C.r * val C.r ^ 3 := mul_le_mul' hs_sq_le ht_sq_le
              _ = val C.r ^ 4 := by rw [← pow_succ']
          have hst : val C.s * val C.t ≤ val C.r ^ 2 := by
            by_contra hgt; push Not at hgt
            exact not_lt_of_ge hst2 (pow_lt_pow_left₀ hgt zero_le' (by norm_num))
          calc val (2 : K) * val C.s * val C.t = val (2 : K) * (val C.s * val C.t) := mul_assoc _ _ _
            _ ≤ val (2 : K) * val C.r ^ 2 := mul_le_mul_of_nonneg_left hst zero_le'
            _ < 1 * val C.r ^ 2 := mul_lt_mul_of_pos_right h2l (pow_pos (zero_lt_one.trans hr_gt) 2)
            _ = val C.r ^ 2 := one_mul _
        · have hs1 : val C.s ≤ 1 := by
            by_contra hs_gt; push Not at hs_gt
            have h2s : val (2 * C.s) = val C.s := by rw [map_mul, h2e, one_mul]
            have hlt_a1 : val W.a₁ < val (2 * C.s) := by rw [h2s]; exact ha1.trans_lt hs_gt
            have hdom : val (W.a₁ + 2 * C.s) = val (2 * C.s) :=
              Valuation.map_add_eq_of_lt_right val hlt_a1
            rw [hdom, h2s] at heq1; exact not_lt_of_ge heq1 hs_gt
          have hst2 : (val C.s * val C.t) ^ 2 < (val C.r ^ 2) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            calc val C.s ^ 2 * val C.t ^ 2 ≤ 1 * val C.r ^ 3 :=
                  mul_le_mul' (pow_le_one₀ zero_le' hs1) ht_sq_le
              _ = val C.r ^ 3 := one_mul _
              _ < val C.r ^ 4 := pow_lt_pow_right₀ hr_gt (by norm_num)
          have hst : val C.s * val C.t < val C.r ^ 2 := by
            by_contra hge; push Not at hge
            exact not_lt_of_ge (pow_le_pow_left' hge 2) hst2
          rw [h2e, one_mul]; exact hst
      have h3r2 : val (3 * C.r ^ 2) = val C.r ^ 2 := by rw [map_mul, map_pow, h3unit, one_mul]
      have hs_lt_r : val C.s < val C.r := by
        by_contra hge; push Not at hge
        have : val C.r ^ 2 ≤ val C.s ^ 2 := pow_le_pow_left' hge 2
        have hlt : val C.r < val C.r ^ 2 := by
          simpa using pow_lt_pow_right₀ hr_gt (by norm_num : 1 < 2)
        exact not_lt_of_ge (this.trans hs_sq_le) hlt
      have ht_lt_r2 : val C.t < val C.r ^ 2 := by
        by_contra hge; push Not at hge
        have : val C.r ^ 4 ≤ val C.t ^ 2 := by have := pow_le_pow_left' hge 2; rwa [← pow_mul] at this
        have hlt : val C.r ^ 3 < val C.r ^ 4 := pow_lt_pow_right₀ hr_gt (by norm_num)
        exact not_lt_of_ge (this.trans ht_sq_le) hlt
      have hrs_lt_r2 : val (C.r * C.s) < val C.r ^ 2 := by
        rw [map_mul, sq]; exact mul_lt_mul_of_pos_left hs_lt_r (zero_lt_one.trans hr_gt)
      have h_a4 : val W.a₄ < val (3 * C.r ^ 2) := by
        rw [h3r2]; exact ha4.trans_lt (one_lt_pow₀ hr_gt (by norm_num))
      have h_sa3 : val (C.s * W.a₃) < val (3 * C.r ^ 2) := by
        rw [h3r2, map_mul]
        exact (mul_le_of_le_one_right zero_le' ha3).trans_lt
          (hs_lt_r.trans (by simpa using pow_lt_pow_right₀ hr_gt (by norm_num : 1 < 2)))
      have h_2ra2 : val (2 * C.r * W.a₂) < val (3 * C.r ^ 2) := by
        rw [h3r2, map_mul, map_mul]
        exact (mul_le_of_le_one_right zero_le' ha2).trans_lt
          ((mul_le_of_le_one_left zero_le' h2le).trans_lt
            (by simpa using pow_lt_pow_right₀ hr_gt (by norm_num : 1 < 2)))
      have h_ta1 : val ((C.t + C.r * C.s) * W.a₁) < val (3 * C.r ^ 2) := by
        rw [h3r2, map_mul]
        exact (mul_le_of_le_one_right zero_le' ha1).trans_lt
          ((val.map_add C.t (C.r * C.s)).trans_lt (max_lt ht_lt_r2 hrs_lt_r2))
      have hrest4 : val (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ -
          2 * C.s * C.t) < val (3 * C.r ^ 2) :=
        hsub_lt (hsub_lt (hadd_lt (hsub_lt h_a4 h_sa3) h_2ra2) h_ta1) h_2st
      have hrew4 : W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
          2 * C.s * C.t =
          (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ - 2 * C.s * C.t) +
            3 * C.r ^ 2 := by ring
      rw [hrew4, Valuation.map_add_eq_of_lt_right val hrest4, h3r2] at heq4
      exact not_lt_of_ge heq4 (one_lt_pow₀ hr_gt (by norm_num))
    · have h3lt : val (3 : K) < 1 := lt_of_le_of_ne h3le h3unit
      have h2unit : val (2 : K) = 1 := by
        refine le_antisymm h2le (le_of_not_gt fun h2lt => ?_)
        have h1lt : val (1 : K) < 1 := by
          have : (1 : K) = 3 - 2 := by norm_num
          rw [this]; exact (val.map_sub (3 : K) (2 : K)).trans_lt (max_lt h3lt h2lt)
        exact h1lt.ne (map_one val)
      have ht_le_r1 : val C.t ≤ val C.r := by
        by_contra ht_gt; push Not at ht_gt
        have h2t : val (2 * C.t) = val C.t := by rw [map_mul, h2unit, one_mul]
        have h_a3 : val W.a₃ < val (2 * C.t) := by rw [h2t]; exact ha3.trans_lt (hr_gt.trans ht_gt)
        have h_ra1 : val (C.r * W.a₁) < val (2 * C.t) := by
          rw [h2t, map_mul]; exact (mul_le_of_le_one_right zero_le' ha1).trans_lt ht_gt
        have hrest3 : val (W.a₃ + C.r * W.a₁) < val (2 * C.t) := hadd_lt h_a3 h_ra1
        have hdom3 : val (W.a₃ + C.r * W.a₁ + 2 * C.t) = val (2 * C.t) :=
          Valuation.map_add_eq_of_lt_right val hrest3
        rw [hdom3, h2t] at heq3; exact not_lt_of_ge heq3 (hr_gt.trans ht_gt)
      have hr3 : val (C.r ^ 3) = val C.r ^ 3 := map_pow val C.r 3
      have hr13 : val C.r < val C.r ^ 3 := by simpa using pow_lt_pow_right₀ hr_gt (by norm_num : 1 < 3)
      have hr23 : val C.r ^ 2 < val C.r ^ 3 := pow_lt_pow_right₀ hr_gt (by norm_num)
      have h_a6 : val W.a₆ < val (C.r ^ 3) := ha6.trans_lt (by rw [hr3]; exact one_lt_pow₀ hr_gt (by norm_num))
      have h_ra4 : val (C.r * W.a₄) < val (C.r ^ 3) := by
        rw [map_mul, hr3]; exact (mul_le_of_le_one_right zero_le' ha4).trans_lt hr13
      have h_r2a2 : val (C.r ^ 2 * W.a₂) < val (C.r ^ 3) := by
        rw [map_mul, map_pow, hr3]; exact (mul_le_of_le_one_right zero_le' ha2).trans_lt hr23
      have h_ta3 : val (C.t * W.a₃) < val (C.r ^ 3) := by
        rw [map_mul, hr3]; exact (mul_le_of_le_one_right zero_le' ha3).trans_lt (ht_le_r1.trans_lt hr13)
      have h_t2 : val (C.t ^ 2) < val (C.r ^ 3) := by
        rw [map_pow, hr3]; exact (pow_le_pow_left' ht_le_r1 2).trans_lt hr23
      have h_rta1 : val (C.r * C.t * W.a₁) < val (C.r ^ 3) := by
        rw [map_mul, map_mul, hr3]
        exact (mul_le_of_le_one_right zero_le' ha1).trans_lt
          ((mul_le_mul_of_nonneg_left ht_le_r1 zero_le').trans_lt (by rwa [← sq]))
      have hrest6 : val (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁) < val (C.r ^ 3) :=
        hsub_lt (hsub_lt (hsub_lt (hadd_lt (hadd_lt h_a6 h_ra4) h_r2a2) h_ta3) h_t2) h_rta1
      have hrew6 : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁ =
          (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁) +
            C.r ^ 3 := by ring
      rw [hrew6, Valuation.map_add_eq_of_lt_right val hrest6, hr3] at heq6
      exact not_lt_of_ge heq6 (one_lt_pow₀ hr_gt (by norm_num))
  have hs : val C.s ≤ 1 := by
    by_contra hs_gt; push Not at hs_gt
    exact not_lt_of_ge ((hs_le_r hs_gt).trans hr) (one_lt_pow₀ hs_gt (by norm_num))
  have ht : val C.t ≤ 1 := by
    by_contra ht_gt; push Not at ht_gt
    exact not_lt_of_ge ((ht_le_r ht_gt).trans (pow_le_one₀ zero_le' hr)) (one_lt_pow₀ ht_gt (by norm_num))
  exact ⟨hr, hs, ht⟩

end GoodPrimePointCount

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/244c5f674fb8dd409f90f8647a5e5e488ba245c3/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H2.R1.H3.R1.lean#L29-L97
-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicGeometry/EllipticCurve/VariableChange.lean#L137-L144
-- Polynomial change of variables adapted from Mathlib, copyright 2024 Jz Pan, Apache-2.0.

/-!
# An integral equation at a multiplicative prime

Use the inverse scale as the first coordinate of a change of variables.
The transformed coefficients are then polynomial in four parameters.
A rational approximation preserves integrality and the value of the scale.
Clearing the remaining denominators by a local unit preserves both
the valuation of the discriminant and that of the fourth invariant.
-/

namespace NodalModel

open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing NumberField Filter
open scoped Classical WithZero Topology

private lemma residueField_card_eq_prime (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

private lemma prime_mem (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℤ) :
    ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ z ↔
      (z : v.adicCompletionIntegers ℚ) ∈ (maximalIdeal (v.adicCompletionIntegers ℚ)).asIdeal := by
  let R := v.adicCompletionIntegers ℚ
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (q : ℕ).Prime := ⟨q.2⟩
  let e₁ : R ≃+* ℤ_[q] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField R ≃+* ZMod q :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  change ((q : ℕ) : ℤ) ∣ z ↔ (z : R) ∈ IsLocalRing.maximalIdeal R
  rw [← IsLocalRing.residue_eq_zero_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd z q]
  constructor
  · intro hz
    apply e.injective
    simpa using hz
  · intro hz
    have he : e (IsLocalRing.residue R (z : R)) = 0 := by rw [hz, map_zero]
    simpa using he

private lemma rat_bound {R : Type} [CommRing R] [IsDedekindDomain R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℚ K]
    (v : HeightOneSpectrum R) (x : ℚ) :
    v.valuation K (algebraMap ℚ K x) ≤ 1 ↔ (x.den : R) ∉ v.asIdeal := by
  have hd : (x.den : R) ≠ 0 := by
    intro h
    have hh := congrArg (algebraMap R K) h
    rw [map_natCast, map_zero] at hh
    haveI : CharZero K := algebraRat.charZero K
    exact (Nat.cast_ne_zero.mpr x.den_ne_zero) hh
  have hc : IsCoprime (x.den : R) (x.num : R) := by
    simpa only [Int.cast_natCast] using (x.isCoprime_num_den.symm.intCast (R := R))
  have hx : algebraMap ℚ K x =
      algebraMap R K (x.num : R) / algebraMap R K (x.den : R) := by
    simpa only [map_div₀, map_intCast, map_natCast] using
      congrArg (algebraMap ℚ K) x.num_div_den.symm
  rw [hx]
  exact v.valuation_div_le_one_iff K (x.num : R) hd
    (Ideal.IsPrime.notMem_of_isCoprime_of_mem hc)

private def bounded {K : Type} [Field K] (u : Valuation K ℤᵐ⁰) (A : WeierstrassCurve K) : Prop :=
  u A.a₁ ≤ 1 ∧ u A.a₂ ≤ 1 ∧ u A.a₃ ≤ 1 ∧ u A.a₄ ≤ 1 ∧ u A.a₆ ≤ 1

private abbrev Params (K : Type) := K × K × K × K

private def changed {K : Type} [Field K] (A : WeierstrassCurve K) (z : Params K) :
    WeierstrassCurve K :=
  let d := z.1
  let r := z.2.1
  let s := z.2.2.1
  let t := z.2.2.2
  ⟨d * (A.a₁ + 2 * s),
   d ^ 2 * (A.a₂ - s * A.a₁ + 3 * r - s ^ 2),
   d ^ 3 * (A.a₃ + r * A.a₁ + 2 * t),
   d ^ 4 * (A.a₄ - s * A.a₃ + 2 * r * A.a₂ - (t + r * s) * A.a₁ + 3 * r ^ 2 - 2 * s * t),
   d ^ 6 * (A.a₆ + r * A.a₄ + r ^ 2 * A.a₂ + r ^ 3 - t * A.a₃ - t ^ 2 - r * t * A.a₁)⟩

private lemma changed_eq {K : Type} [Field K] (A : WeierstrassCurve K) (C : VariableChange K) :
    changed A (((C.u⁻¹ : Kˣ) : K), C.r, C.s, C.t) = C • A := rfl

set_option maxHeartbeats 600000 in
private lemma approximate {K : Type} [Field K] [Valued K ℤᵐ⁰]
    (ι : ℚ →+* K) (hd : DenseRange ι) (u : Valuation K ℤᵐ⁰)
    (hu : (Valued.v : Valuation K ℤᵐ⁰).IsEquiv u)
    (A : WeierstrassCurve K) (C : VariableChange K) (hi : bounded u (C • A)) :
    ∃ B : VariableChange ℚ,
      u (((B.map ι).u⁻¹ : Kˣ) : K) = u ((C.u⁻¹ : Kˣ) : K) ∧ bounded u (B.map ι • A) := by
  let z₀ : Params K := (((C.u⁻¹ : Kˣ) : K), C.r, C.s, C.t)
  have keep (f : Params K → K) (hf : Continuous f) (h : u (f z₀) ≤ 1) :
      ∀ᶠ z in 𝓝 z₀, u (f z) ≤ 1 := by
    have h' : Valued.v (f z₀) ≤ 1 := hu.le_one_iff_le_one.mpr h
    have ho : IsOpen {x : K | Valued.v x ≤ 1} := Valued.isOpen_integer K
    have hs : {x : K | Valued.v x ≤ 1} ∈ 𝓝 (f z₀) := ho.mem_nhds h'
    have ht : ∀ᶠ z in 𝓝 z₀, Valued.v (f z) ≤ 1 := (hf.tendsto z₀).eventually_mem hs
    exact ht.mono fun _ hz => hu.le_one_iff_le_one.mp hz
  have hn : Valued.v z₀.1 ≠ 0 :=
    (Valued.v : Valuation K ℤᵐ⁰).ne_zero_iff.mpr C.u⁻¹.ne_zero
  have h₀ : ∀ᶠ z in 𝓝 z₀, Valued.v z.1 = Valued.v z₀.1 :=
    (continuous_fst.tendsto z₀).eventually_mem (Valued.locally_const hn)
  rw [← changed_eq] at hi
  change bounded u (changed A z₀) at hi
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := hi
  have h₁ := keep (fun z => (changed A z).a₁) (by dsimp only [changed]; fun_prop) a₁
  have h₂ := keep (fun z => (changed A z).a₂) (by dsimp only [changed]; fun_prop) a₂
  have h₃ := keep (fun z => (changed A z).a₃) (by dsimp only [changed]; fun_prop) a₃
  have h₄ := keep (fun z => (changed A z).a₄) (by dsimp only [changed]; fun_prop) a₄
  have h₆ := keep (fun z => (changed A z).a₆) (by dsimp only [changed]; fun_prop) a₆
  have hit : {z : Params K | Valued.v z.1 = Valued.v z₀.1 ∧ bounded u (changed A z)} ∈ 𝓝 z₀ :=
    h₀.and (h₁.and (h₂.and (h₃.and (h₄.and h₆))))
  have hd₄ := hd.prodMap (hd.prodMap (hd.prodMap hd))
  obtain ⟨⟨d, r, s, t⟩, hs⟩ := hd₄.mem_nhds hit
  change Valued.v (ι d) = Valued.v z₀.1 ∧ bounded u (changed A (ι d, ι r, ι s, ι t)) at hs
  have hd₀ : d ≠ 0 := by
    intro e
    apply hn
    rw [← hs.1, e, map_zero, map_zero]
  let B : VariableChange ℚ := ⟨(Units.mk0 d hd₀)⁻¹, r, s, t⟩
  have he : (((B.map ι).u⁻¹ : Kˣ) : K) = ι d := rfl
  refine ⟨B, ?_, ?_⟩
  · rw [he]
    exact hu.eq_iff.mp hs.1
  · rw [← changed_eq, he]
    exact hs.2

private lemma scaled_coeff (x : ℚ) (d n : ℕ) (hn : n ≠ 0) (h : x.den ∣ d) :
    ∃ z : ℤ, algebraMap ℤ ℚ z = (d : ℚ) ^ n * x := by
  obtain ⟨k, hk⟩ := h.trans (dvd_pow_self d hn)
  refine ⟨(k : ℤ) * x.num, ?_⟩
  change (((k : ℤ) * x.num : ℤ) : ℚ) = _
  rw [Int.cast_mul, Int.cast_natCast, ← Nat.cast_pow, hk, Nat.cast_mul, ← x.den_mul_eq_num]
  ring

private lemma clear_denominators {R : Type} [CommRing R] [IsDedekindDomain R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℚ K]
    (w : HeightOneSpectrum R) (X : WeierstrassCurve ℚ)
    (hx : bounded (w.valuation K) (X.baseChange K)) :
    ∃ T : VariableChange ℚ, w.valuation K (algebraMap ℚ K ((T.u⁻¹ : ℚˣ) : ℚ)) = 1 ∧
      (T • X).IsIntegral ℤ := by
  have den (x : ℚ) (h : w.valuation K (algebraMap ℚ K x) ≤ 1) :
      w.valuation K (algebraMap ℚ K (x.den : ℚ)) = 1 := by
    have h' := (w.valuation_eq_one_iff_notMem (K := K)).mpr ((rat_bound K w x).mp h)
    simpa only [map_natCast] using h'
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := hx
  let d := X.a₁.den * X.a₂.den * X.a₃.den * X.a₄.den * X.a₆.den
  have hd : w.valuation K (algebraMap ℚ K (d : ℚ)) = 1 := by
    simp only [d, Nat.cast_mul, map_mul, den X.a₁ a₁, den X.a₂ a₂, den X.a₃ a₃,
      den X.a₄ a₄, den X.a₆ a₆, one_mul]
  have hn : (d : ℚ) ≠ 0 := by
    intro e
    rw [e, map_zero, map_zero] at hd
    exact zero_ne_one hd
  let T : VariableChange ℚ := ⟨(Units.mk0 (d : ℚ) hn)⁻¹, 0, 0, 0⟩
  have ht : ((T.u⁻¹ : ℚˣ) : ℚ) = d := rfl
  have h₁ : X.a₁.den ∣ d :=
    (((dvd_mul_right X.a₁.den X.a₂.den).mul_right X.a₃.den).mul_right X.a₄.den).mul_right X.a₆.den
  have h₂ : X.a₂.den ∣ d :=
    (((dvd_mul_left X.a₂.den X.a₁.den).mul_right X.a₃.den).mul_right X.a₄.den).mul_right X.a₆.den
  have h₃ : X.a₃.den ∣ d :=
    ((dvd_mul_left X.a₃.den (X.a₁.den * X.a₂.den)).mul_right X.a₄.den).mul_right X.a₆.den
  have h₄ : X.a₄.den ∣ d :=
    (dvd_mul_left X.a₄.den (X.a₁.den * X.a₂.den * X.a₃.den)).mul_right X.a₆.den
  have h₆ : X.a₆.den ∣ d := dvd_mul_left _ _
  refine ⟨T, hd, ?_⟩
  apply isIntegral_of_exists_lift ℤ
  all_goals
    simp only [variableChange_def, ht, show T.r = 0 from rfl, show T.s = 0 from rfl,
      show T.t = 0 from rfl, mul_zero, zero_mul, add_zero, sub_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  · simpa only [pow_one] using scaled_coeff X.a₁ d 1 one_ne_zero h₁
  · exact scaled_coeff X.a₂ d 2 (by decide) h₂
  · exact scaled_coeff X.a₃ d 3 (by decide) h₃
  · exact scaled_coeff X.a₄ d 4 (by decide) h₄
  · exact scaled_coeff X.a₆ d 6 (by decide) h₆

private lemma integral_change {R : Type} [CommRing R] [IsDedekindDomain R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra ℚ K] [Valued K ℤᵐ⁰]
    (w : HeightOneSpectrum R) (hd : DenseRange (algebraMap ℚ K))
    (hu : (Valued.v : Valuation K ℤᵐ⁰).IsEquiv (w.valuation K))
    (E : WeierstrassCurve ℚ) (C : VariableChange K) (hc : (C • E.baseChange K).IsIntegral R) :
    ∃ (W : WeierstrassCurve ℤ) (S : VariableChange ℚ), S • E = W.baseChange ℚ ∧
      w.valuation K (((S.map (algebraMap ℚ K)).u⁻¹ : Kˣ) : K) =
        w.valuation K ((C.u⁻¹ : Kˣ) : K) := by
  have hi : bounded (w.valuation K) (C • E.baseChange K) := by
    obtain ⟨A, hA⟩ := hc.integral
    rw [hA]
    exact ⟨w.valuation_le_one A.a₁, w.valuation_le_one A.a₂, w.valuation_le_one A.a₃,
      w.valuation_le_one A.a₄, w.valuation_le_one A.a₆⟩
  obtain ⟨B, hB, hb⟩ := approximate (algebraMap ℚ K) hd (w.valuation K) hu (E.baseChange K) C hi
  have hb' : bounded (w.valuation K) ((B • E).baseChange K) := by
    rw [WeierstrassCurve.baseChange, ← map_variableChange]
    exact hb
  obtain ⟨T, ht, hT⟩ := clear_denominators K w (B • E) hb'
  obtain ⟨W, hW⟩ := hT.integral
  refine ⟨W, T * B, ?_, ?_⟩
  · rw [mul_smul, hW]
  · change w.valuation K (algebraMap ℚ K (((T.u * B.u)⁻¹ : ℚˣ) : ℚ)) = _
    rw [mul_inv_rev, Units.val_mul, map_mul, map_mul, ht, mul_one]
    exact hB

set_option maxHeartbeats 800000 in
theorem exists_model (E : WeierstrassCurve ℚ) (he : E.Δ ≠ 0) (v : HeightOneSpectrum (𝓞 ℚ)) :
    let R := v.adicCompletionIntegers ℚ
    let p := Nat.card (IsLocalRing.ResidueField R)
    ((E.baseChange (v.adicCompletion ℚ)).minimal R).HasMultiplicativeReduction R →
      ∃ (W : WeierstrassCurve ℤ) (C : VariableChange ℚ), C • W.baseChange ℚ = E ∧
        W.Δ ≠ 0 ∧ (p : ℤ) ∣ W.Δ ∧ ¬ (p : ℤ) ∣ W.c₄ := by
  intro R p hm
  let K := v.adicCompletion ℚ
  let C := ((E.baseChange K).exists_isMinimal R).choose
  have hc : (C • E.baseChange K).IsIntegral R := by
    change ((E.baseChange K).minimal R).IsIntegral R
    infer_instance
  have hu : (Valued.v : Valuation K ℤᵐ⁰).IsEquiv ((maximalIdeal R).valuation K) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    constructor
    · intro h
      exact (maximalIdeal R).valuation_le_one (⟨x, h⟩ : R)
    · intro h
      obtain ⟨r, rfl⟩ := exists_lift_of_le_one h
      exact r.2
  obtain ⟨W, B, hW, hB⟩ :=
    integral_change K (maximalIdeal R) (v.denseRange_algebraMap ℚ) hu E C hc
  have hmodel : (W.baseChange ℚ).baseChange K = B.map (algebraMap ℚ K) • E.baseChange K := by
    rw [← hW]
    exact (map_variableChange E B (algebraMap ℚ K)).symm
  have hmem (z : ℤ) : (p : ℤ) ∣ z ↔ (z : R) ∈ (maximalIdeal R).asIdeal := by
    have hp : p = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := residueField_card_eq_prime v
    rw [hp]
    exact prime_mem v z
  refine ⟨W, B⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [← hW, inv_smul_smul]
  · have hn : (W.baseChange ℚ).Δ ≠ 0 := by
      rw [← hW, variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero 12 B.u⁻¹.ne_zero) he
    intro hz
    exact hn (by simp [WeierstrassCurve.baseChange, hz])
  · apply (hmem W.Δ).mpr
    apply ((maximalIdeal R).valuation_lt_one_iff_mem (K := K) _).mp
    have eq : algebraMap R K (W.Δ : R) = ((W.baseChange ℚ).baseChange K).Δ := by
      simp [WeierstrassCurve.baseChange]
    change (maximalIdeal R).valuation K (algebraMap R K (W.Δ : R)) < 1
    erw [eq, hmodel, variableChange_Δ, map_mul, map_pow, hB]
    have h : (maximalIdeal R).valuation K (C • E.baseChange K).Δ < 1 := hm.badReduction
    rwa [variableChange_Δ, map_mul, map_pow] at h
  · apply (hmem W.c₄).not.mpr
    apply ((maximalIdeal R).valuation_eq_one_iff_notMem (K := K)).mp
    have eq : algebraMap R K (W.c₄ : R) = ((W.baseChange ℚ).baseChange K).c₄ := by
      simp [WeierstrassCurve.baseChange]
    erw [eq, hmodel, variableChange_c₄, map_mul, map_pow, hB]
    have h : (maximalIdeal R).valuation K (C • E.baseChange K).c₄ = 1 := hm.multiplicativeReduction
    rwa [variableChange_c₄, map_mul, map_pow] at h

end NodalModel


namespace TransportResidue

open WeierstrassCurve NumberField IsDedekindDomain IsDiscreteValuationRing
open scoped Classical WithZero

set_option maxHeartbeats 1100000 in
private lemma change_model (U : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (W : WeierstrassCurve ℤ)
    (B : VariableChange ℚ) (hB : B • U = W.baseChange ℚ) :
    let R := v.adicCompletionIntegers ℚ
    let p := Nat.card (IsLocalRing.ResidueField R)
    let M := (U.baseChange (v.adicCompletion ℚ)).minimal R
    M.HasMultiplicativeReduction R → ¬ (p : ℤ) ∣ W.c₄ →
      ∃ C : VariableChange (IsLocalRing.ResidueField R),
        M.reduction R = C • (W.map (Int.castRingHom (IsLocalRing.ResidueField R))) := by
  intro R p M hm hnd
  let K := v.adicCompletion ℚ
  let WK : WeierstrassCurve K := (W.baseChange ℚ).baseChange K
  let Wmin : WeierstrassCurve K := (U.baseChange K).minimal R
  have hIntWK : WK.IsIntegral R := by
    refine WeierstrassCurve.isIntegral_of_exists_lift R
      ⟨(W.a₁ : R), ?_⟩ ⟨(W.a₂ : R), ?_⟩ ⟨(W.a₃ : R), ?_⟩ ⟨(W.a₄ : R), ?_⟩ ⟨(W.a₆ : R), ?_⟩
    all_goals simp [WK, WeierstrassCurve.baseChange]
  let A := B.map (algebraMap ℚ K)
  let C : WeierstrassCurve.VariableChange K := ((U.baseChange K).exists_isMinimal R).choose * A⁻¹
  have hA : A • U.baseChange K = WK := by
    unfold WK A WeierstrassCurve.baseChange
    rw [map_variableChange, hB]
    rfl
  have hCW : C • WK = Wmin := by
    rw [← hA, show C = _ * A⁻¹ from rfl, mul_smul, inv_smul_smul]
    rfl

  have hCW_int : (C • WK).IsIntegral R := by rw [hCW]; infer_instance
  let val := (maximalIdeal R).valuation K
  have hc : val WK.c₄ = 1 := by
    have hmem : (W.c₄ : R) ∉ (maximalIdeal R).asIdeal := by
      apply (NodalModel.prime_mem v _).not.mp
      rwa [← NodalModel.residueField_card_eq_prime v]
    have e := ((maximalIdeal R).valuation_eq_one_iff_notMem (K := K)).mpr hmem
    simpa [WK, WeierstrassCurve.baseChange, val] using e
  have hu_inv_val : val ((C.u⁻¹ : Kˣ) : K) = 1 := by
    have h : val Wmin.c₄ = 1 := hm.multiplicativeReduction
    rw [← hCW, variableChange_c₄,val.map_mul,val.map_pow,hc,mul_one] at h
    rcases lt_trichotomy (val ((C.u⁻¹ : Kˣ) : K)) 1 with hlt | heq | hgt
    · exact absurd h (pow_lt_one₀ zero_le hlt (by decide)).ne
    · exact heq
    · exact absurd h (one_lt_pow₀ hgt (by decide)).ne'
  have hu_val : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 := by
    have hprod : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) *
        IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rwa [hu_inv_val, mul_one] at hprod
  have hCrst := GoodPrimePointCount.variableChange_integral_of_integral_val_le_one
    (R := R) WK C hu_val.le
  obtain ⟨uR, huR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hu_val.le
  obtain ⟨uInvR, huInvR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hu_inv_val.le
  obtain ⟨rR, hrR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hCrst.1
  obtain ⟨sR, hsR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hCrst.2.1
  obtain ⟨tR, htR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hCrst.2.2
  have huUnit : uR * uInvR = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_one, huR, huInvR, Units.mul_inv]
  let uUnit : Rˣ := ⟨uR, uInvR, huUnit, by rw [mul_comm]; exact huUnit⟩
  let CR : WeierstrassCurve.VariableChange R := ⟨uUnit, rR, sR, tR⟩
  let CRes : WeierstrassCurve.VariableChange (IsLocalRing.ResidueField R) :=
    CR.map (IsLocalRing.residue R)
  have hWmin_int_eq : Wmin.integralModel R = CR • (W.map (Int.castRingHom R)) := by
    have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
    have hbase : (Wmin.integralModel R).baseChange K = (CR • (W.map (Int.castRingHom R))).baseChange K := by
      rw [WeierstrassCurve.baseChange_integralModel_eq, WeierstrassCurve.baseChange,
        ← WeierstrassCurve.map_variableChange, ← hCW]
      have hCRK : CR.map (algebraMap R K) = C := by
        apply WeierstrassCurve.VariableChange.ext
        · exact Units.ext huR
        · exact hrR
        · exact hsR
        · exact htR
      have hWK_eq : (W.map (Int.castRingHom R)).map (algebraMap R K) = WK := by
        apply WeierstrassCurve.ext <;> simp [WK, WeierstrassCurve.baseChange]
      rw [hCRK, hWK_eq]
    apply WeierstrassCurve.ext
    · exact hinj (congrArg WeierstrassCurve.a₁ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₂ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₃ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₄ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₆ hbase)
  have hred_eq : Wmin.reduction R = CRes • ((W.map (Int.castRingHom R)).map (IsLocalRing.residue R)) := by
    unfold WeierstrassCurve.reduction
    rw [hWmin_int_eq, ← WeierstrassCurve.map_variableChange]

  refine ⟨CRes,?_⟩
  change Wmin.reduction R = _
  rw [hred_eq,WeierstrassCurve.map_map]
  exact congrArg (CRes • ·) (congrArg W.map (RingHom.ext_int _ _))

end TransportResidue

namespace ValRes

open NumberField IsDedekindDomain

theorem specialise (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] [Finite (𝓞 L ⧸ w.asIdeal)] :
    let R : Subring L := (w.valuation L).valuationSubring.toSubring
    let σ := arithFrobAt ℤ (L ≃ₐ[ℚ] L) w.asIdeal
    ∃ φ : R →+* K, (∀ x : L, _root_.IsIntegral R x → x ∈ R) ∧
      ∀ x y : R, (y : L) = σ (x : L) → φ y = φ x ^ p := by
  intro R σ
  have hi (x : L) (hx : _root_.IsIntegral R x) : x ∈ R :=
    (Valuation.integer.integers (w.valuation L)).mem_of_integral hx
  suffices h : ∃ φ : R →+* K,
      ∀ x y : R, (y : L) = σ (x : L) → φ y = φ x ^ p by
    obtain ⟨φ, hφ⟩ := h
    exact ⟨φ, hi, hφ⟩
  change ∃ φ : (w.valuation L).valuationSubring →+* K,
    ∀ x y : (w.valuation L).valuationSubring, (y : L) = σ (x : L) → φ y = φ x ^ p
  rw [← w.valuationSubringAtPrime_eq_valuationSubring (K := L)]
  let V := w.valuationSubringAtPrime L
  let k := 𝓞 L ⧸ w.asIdeal
  letI : Field k := Ideal.Quotient.field w.asIdeal
  let q : 𝓞 L →+* k := Ideal.Quotient.mk w.asIdeal
  have hpm : (p : 𝓞 L) ∈ w.asIdeal := by
    have h := (Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
    simpa only [map_natCast] using h
  haveI : CharP k p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast q p]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpm
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  let ι : k →ₐ[ZMod p] K := IsAlgClosed.lift
  let f : 𝓞 L →+* K := ι.toRingHom.comp q
  have hd (d : w.asIdeal.primeCompl) : IsUnit (f d) := by
    apply isUnit_iff_ne_zero.mpr
    change ι (q d) ≠ 0
    intro h
    have hz : q d = 0 := ι.injective (h.trans (map_zero ι).symm)
    exact d.property (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hp : Nat.card (ℤ ⧸ w.asIdeal.under ℤ) = p := by
    rw [← Ideal.over_def w.asIdeal (Ideal.span {(p : ℤ)}),
      Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  have hf (a : 𝓞 L) : f (σ • a) = f a ^ p := by
    have hσ : IsArithFrobAt ℤ σ w.asIdeal :=
      IsArithFrobAt.arithFrobAt ℤ (L ≃ₐ[ℚ] L) w.asIdeal
    have ht := hσ a
    rw [hp] at ht
    change σ • a - a ^ p ∈ w.asIdeal at ht
    have he : q (σ • a) = q (a ^ p) := Ideal.Quotient.eq.mpr ht
    change ι (q (σ • a)) = ι (q a) ^ p
    rw [he, map_pow, map_pow]
  let φ : V →+* K := IsLocalization.lift hd
  let j := algebraMap (𝓞 L) V
  have hj (a : 𝓞 L) : φ (j a) = f a := IsLocalization.lift_eq (S := V) hd a
  refine ⟨φ, ?_⟩
  intro x y hxy
  obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj w.asIdeal.primeCompl x
  change x * j d = j a at h
  have hy : y * j (σ • (d : 𝓞 L)) = j (σ • a) := by
    apply Subtype.ext
    have hL : (x : L) * ((d : 𝓞 L) : L) = (a : L) := congrArg (fun z : V => (z : L)) h
    change (y : L) * σ ((d : 𝓞 L) : L) = σ (a : L)
    rw [hxy, ← map_mul, hL]
  have e₁ := congrArg φ h
  have e₂ := congrArg φ hy
  rw [map_mul, hj, hj] at e₁
  rw [map_mul, hj, hj, hf, hf] at e₂
  apply mul_right_cancel₀ (pow_ne_zero p (hd d).ne_zero)
  rw [e₂, ← mul_pow, e₁]

end ValRes

-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_addEquiv_point_variableChange.lean
-- Point addition argument adapted from Fermat's Last Theorem in Lean 4,
-- copyright 2026 Anthropic, PBC. Apache-2.0.
-- Specialised to dilations with zero translation and shear.

open WeierstrassCurve
open scoped WithZero

namespace NodeScale

section
variable {K : Type} [Field K]

private def model (E : WeierstrassCurve K) (a : K) : WeierstrassCurve K :=
  ⟨a * E.a₁, a ^ 2 * E.a₂, a ^ 3 * E.a₃, a ^ 4 * E.a₄, a ^ 6 * E.a₆⟩

private lemma on_model {E : WeierstrassCurve K} {a x y : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0)
    (h : E.toAffine.Nonsingular x y) :
    (model E a).toAffine.Nonsingular (a ^ 2 * x) (a ^ 3 * y) := by
  have hc : model E a = (⟨(Units.mk0 a ha)⁻¹, 0, 0, 0⟩ : VariableChange K) • E := by
    simp [model, variableChange_def]
  have hd' : (model E a).Δ ≠ 0 := by
    rw [hc, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hd
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd').mp
  have he := (Affine.equation_iff x y).mp h.1
  simp only [Affine.equation_iff, model, toAffine]
  linear_combination a ^ 6 * he

private lemma neg_y (E : WeierstrassCurve K) (a x y : K) :
    (model E a).toAffine.negY (a ^ 2 * x) (a ^ 3 * y) = a ^ 3 * E.toAffine.negY x y := by
  simp only [Affine.negY, model, toAffine]
  ring

private lemma ratio {u : K} (hu : u ≠ 0) (a x y : K) :
    u * (a * x) / (u * y) = a * (x / y) := by
  rw [mul_div_mul_left _ _ hu, mul_div_assoc]

variable [DecidableEq K]

private lemma slope (E : WeierstrassCurve K) {a : K} (ha : a ≠ 0) (x z y w : K) :
    (model E a).toAffine.slope (a ^ 2 * x) (a ^ 2 * z) (a ^ 3 * y) (a ^ 3 * w) =
      a * E.toAffine.slope x z y w := by
  simp only [Affine.slope, neg_y, mul_right_inj' (pow_ne_zero 2 ha),
    mul_right_inj' (pow_ne_zero 3 ha)]
  split_ifs
  · rw [mul_zero]
  · rw [← mul_sub, ← ratio (pow_ne_zero 3 ha) a]
    congr 1
    simp only [model, toAffine]
    ring
  · rw [← mul_sub, ← mul_sub, ← ratio (pow_ne_zero 2 ha) a]
    congr 1
    ring

private def liftPoint {E : WeierstrassCurve K} {a : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0) :
    E.toAffine.Point → (model E a).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ (on_model hd ha h)

private noncomputable def liftHom {E : WeierstrassCurve K} {a : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0) :
    E.toAffine.Point →+ (model E a).toAffine.Point where
  toFun := liftPoint hd ha
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x, y, h⟩) (_ | ⟨z, w, g⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x = z ∧ y = E.toAffine.negY z w
      · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        simp only [liftPoint, Affine.Point.zero_def]
        exact (Affine.Point.add_of_Y_eq (congrArg (a ^ 2 * ·) hxy.1)
          (by rw [neg_y, hxy.2])).symm
      · have hxy' : ¬(a ^ 2 * x = a ^ 2 * z ∧ a ^ 3 * y =
            (model E a).toAffine.negY (a ^ 2 * z) (a ^ 3 * w)) := by
          simpa only [neg_y, mul_right_inj' (pow_ne_zero 2 ha),
            mul_right_inj' (pow_ne_zero 3 ha)] using hxy
        rw [Affine.Point.add_some hxy]
        simp only [liftPoint]
        rw [Affine.Point.add_some hxy', Affine.Point.some.injEq, slope E ha]
        simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, model, toAffine]
        constructor <;> ring

private lemma injective {E : WeierstrassCurve K} {a : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0) :
    Function.Injective (liftHom hd ha) := by
  change Function.Injective (liftPoint hd ha)
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨z, w, g⟩) he
  · rfl
  · cases he
  · cases he
  · simpa only [liftPoint, Affine.Point.some.injEq, mul_right_inj' (pow_ne_zero 2 ha),
      mul_right_inj' (pow_ne_zero 3 ha)] using he
end

section
variable {K : Type} [Field K]

-- Outside the integral chart the leading monomials must have equal value.
private lemma bounds (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K)
    (hl : ∀ t ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v t ≤ 1)
    {x y : K} (h : E.toAffine.Nonsingular x y) :
    (v x ≤ 1 ∧ v y ≤ 1) ∨ (1 < v x ∧ v x < v y ∧ v y ^ 2 = v x ^ 3) := by
  have h₁ : v (E.a₁ * x) ≤ v x := by
    rw [v.map_mul]
    exact mul_le_of_le_one_left zero_le (hl _ (by simp))
  have h₂ : v (E.a₂ * x ^ 2) ≤ v x ^ 2 := by
    rw [v.map_mul, v.map_pow]
    exact mul_le_of_le_one_left zero_le (hl _ (by simp))
  have h₄ : v (E.a₄ * x) ≤ v x := by
    rw [v.map_mul]
    exact mul_le_of_le_one_left zero_le (hl _ (by simp))
  have h₆ : v E.a₆ ≤ 1 := hl _ (by simp)
  let m := E.a₁ * x + E.a₃
  let r := E.a₂ * x ^ 2 + E.a₄ * x + E.a₆
  have he : y ^ 2 + m * y = x ^ 3 + r := by
    unfold m r
    rw [add_mul, ← add_assoc, ← add_assoc (x ^ 3), ← add_assoc (x ^ 3)]
    exact (Affine.equation_iff x y).mp h.1
  have hm : v m ≤ max (v x) 1 :=
    v.map_add_le (h₁.trans (le_max_left _ _)) ((hl E.a₃ (by simp)).trans (le_max_right _ _))
  have hbig (hy : max (v x) 1 < v y) : v (x ^ 3 + r) = v y ^ 2 := by
    have ht : v (m * y) < v (y ^ 2) := by
      rw [v.map_mul, v.map_pow, pow_two]
      exact mul_lt_mul_of_pos_right (hm.trans_lt hy) (lt_of_le_of_lt zero_le hy)
    rw [← he, v.map_add_eq_of_lt_left ht, v.map_pow]
  rcases le_or_gt (v x) 1 with hx | hx
  · left
    refine ⟨hx, le_of_not_gt fun hy => ?_⟩
    have hr : v (x ^ 3 + r) ≤ 1 := by
      refine v.map_add_le ?_ (v.map_add_le
        (v.map_add_le (h₂.trans (pow_le_one₀ zero_le hx)) (h₄.trans hx)) h₆)
      rw [v.map_pow]
      exact pow_le_one₀ zero_le hx
    rw [hbig (by rwa [max_eq_right hx])] at hr
    exact (one_lt_pow₀ hy (by decide : (2 : ℕ) ≠ 0)).not_ge hr
  · have h2 : v x < v x ^ 2 := lt_self_pow₀ hx (by decide)
    have h3 : v x ^ 2 < v x ^ 3 := pow_lt_pow_right₀ hx (by decide)
    have hr : v (x ^ 3 + r) = v x ^ 3 := by
      have ht : v r < v (x ^ 3) := by
        rw [v.map_pow]
        exact v.map_add_lt (v.map_add_lt (h₂.trans_lt h3) (h₄.trans_lt (h2.trans h3)))
          (h₆.trans_lt (hx.trans (h2.trans h3)))
      rw [v.map_add_eq_of_lt_left ht, v.map_pow]
    rw [max_eq_left hx.le] at hm hbig
    have hy : v x < v y := by
      by_contra! hy
      have hw : v (y ^ 2 + m * y) ≤ v x ^ 2 := by
        apply v.map_add_le
        · rw [v.map_pow]
          exact pow_le_pow_left₀ zero_le hy _
        · rw [v.map_mul, pow_two]
          exact mul_le_mul hm hy zero_le zero_le
      rw [he, hr] at hw
      exact h3.not_ge hw
    exact .inr ⟨hx, hy, (hbig hy).symm.trans hr⟩

private def size (v : Valuation K ℤᵐ⁰) {E : Affine K} : E.Point → ℤᵐ⁰
  | .zero => 0
  | .some x _ _ => v x

private lemma small (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K)
    (hl : ∀ t ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v t ≤ 1)
    {a : K} (ha : v a < 1) :
    ∀ t ∈ ({(model E a).a₁, (model E a).a₂, (model E a).a₃,
             (model E a).a₄, (model E a).a₆} : Set K), v t < 1 := by
  intro t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · simp only [model, v.map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le ha (hl _ (by simp))
  all_goals
    simp only [model, v.map_mul, v.map_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (pow_lt_one₀ zero_le ha (by decide))
      (hl _ (by simp))
end

theorem scale (K : Type) [Field K] [CharZero K] [DecidableEq K] (v : Valuation K ℤᵐ⁰)
    (E : WeierstrassCurve K)
    (hl : ∀ x ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v x ≤ 1)
    (hd : E.Δ ≠ 0) (l : ℕ) [Fact l.Prime]
    (T : (Fin 2 → ZMod l) →+ E.toAffine.Point) (ht : Function.Injective T)
    (hb : ¬ ∀ (i : Fin 2 → ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1) :
    ∃ (D : WeierstrassCurve K) (U : (Fin 2 → ZMod l) →+ D.toAffine.Point),
      Function.Injective U ∧
      (∀ x ∈ ({D.a₁, D.a₂, D.a₃, D.a₄, D.a₆} : Set K), v x < 1) ∧
      (∀ (i : Fin 2 → ZMod l) (x y : K) (h : D.toAffine.Nonsingular x y),
        U i = .some x y h → v x ≤ 1 ∧ v y ≤ 1) ∧
      ∃ (i : Fin 2 → ZMod l) (x y : K) (h : D.toAffine.Nonsingular x y),
        U i = .some x y h ∧ v x = 1 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => size v (T j)) Finset.univ_nonempty
  have hmax : 1 < size v (T i) := by
    by_contra! hle
    apply hb
    intro j x y h he
    have hx := (hi j (Finset.mem_univ j)).trans hle
    rw [he] at hx
    exact (bounds v E hl h).resolve_right fun hh => hh.1.not_ge hx
  cases he : T i with
  | zero =>
    rw [he] at hmax
    exact False.elim (hmax.not_ge zero_le_one)
  | some x y h =>
    rw [he] at hmax
    change 1 < v x at hmax
    obtain ⟨_, hxy, hy⟩ := (bounds v E hl h).resolve_left fun hh => hmax.not_ge hh.1
    have hx0 := zero_lt_one.trans hmax
    have hy0 := hx0.trans hxy
    let a := x / y
    have ha : a ≠ 0 := div_ne_zero (v.ne_zero_iff.mp hx0.ne') (v.ne_zero_iff.mp hy0.ne')
    have hva : v a < 1 := by
      rw [show a = x / y from rfl, v.map_div]
      exact (div_lt_one₀ hy0).mpr hxy
    have hu : v a ^ 2 * v x = 1 := by
      rw [show a = x / y from rfl, v.map_div, div_pow, hy, div_mul_eq_mul_div₀, ← pow_succ]
      exact div_self_eq_one₀.mpr (pow_ne_zero 3 hx0.ne')
    have hs := small v E hl hva
    refine ⟨model E a, (liftHom hd ha).comp T, (injective hd ha).comp ht, hs, ?_, ?_⟩
    · intro j z w g hj
      apply (bounds v (model E a) (fun t ht' => (hs t ht').le) g).resolve_right
      intro hz
      apply hz.1.not_ge
      change liftPoint hd ha (T j) = .some z w g at hj
      have hj' := hi j (Finset.mem_univ j)
      rw [he] at hj'
      cases hp : T j with
      | zero =>
        rw [hp] at hj
        cases hj
      | some r s f =>
        rw [hp] at hj hj'
        simp only [liftPoint, Affine.Point.some.injEq] at hj
        rw [← hj.1, v.map_mul, v.map_pow]
        exact (mul_le_mul_of_nonneg_left hj' zero_le).trans hu.le
    · refine ⟨i, a ^ 2 * x, a ^ 3 * y, on_model hd ha h, ?_, ?_⟩
      · change liftPoint hd ha (T i) = _
        simp only [he, liftPoint]
      · rw [v.map_mul, v.map_pow, hu]

end NodeScale


namespace NodeCard

open WeierstrassCurve

section
variable {K : Type} [Field K]

private lemma singular_coordinates (W : WeierstrassCurve K) (hd : W.Δ = 0) (hu : W.c₄ ≠ 0) :
    ∃ x y : K,
      y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0 ∧
      W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 0 ∧
      2 * y + W.a₁ * x + W.a₃ = 0 := by
  by_cases h2 : (2 : K) = 0
  · haveI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
    have ha : W.a₁ ≠ 0 := by
      intro h
      apply hu
      rw [c₄_of_char_two, h]
      norm_num
    let x := W.a₃ / W.a₁
    let y := (x ^ 2 + W.a₄) / W.a₁
    have hx : W.a₁ * x = W.a₃ := by unfold x; field_simp
    have hy : W.a₁ * y = x ^ 2 + W.a₄ := by unfold y; field_simp
    refine ⟨x, y, ?_, ?_, ?_⟩
    · rw [Δ_of_char_two, b₈_of_char_two, ← hx] at hd
      rw [← hx]
      apply mul_left_cancel₀ (pow_ne_zero 6 ha)
      rw [mul_zero]
      linear_combination -hd + W.a₁ ^ 4 * (W.a₁ * y + x ^ 2 + W.a₄) * hy +
        W.a₁ ^ 4 * (W.a₁ ^ 3 * x * y + x ^ 4 + x ^ 2 * W.a₄ + W.a₄ ^ 2) * h2
    · linear_combination hy + (-(x ^ 2) - W.a₂ * x) * h2
    · linear_combination hx + (y + W.a₃) * h2
  · have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    have hδ : -W.b₂ ^ 3 * W.b₆ + W.b₂ ^ 2 * W.b₄ ^ 2 - 32 * W.b₄ ^ 3 -
        108 * W.b₆ ^ 2 + 36 * W.b₂ * W.b₄ * W.b₆ = 0 := by
      rw [Δ] at hd
      linear_combination 4 * hd + W.b₂ ^ 2 * W.b_relation
    let x := (18 * W.b₆ - W.b₂ * W.b₄) / W.c₄
    let y := -(W.a₁ * x + W.a₃) / 2
    have hy : 2 * y + W.a₁ * x + W.a₃ = 0 := by unfold y; field_simp; ring
    have hf : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
      unfold x
      field_simp [hu]
      simp only [c₄]
      linear_combination (-W.b₂ ^ 3 + 36 * W.b₂ * W.b₄ - 216 * W.b₆) * hδ
    have hg : 6 * x ^ 2 + W.b₂ * x + W.b₄ = 0 := by
      unfold x
      field_simp [hu]
      simp only [c₄]
      linear_combination -18 * hδ
    refine ⟨x, y, ?_, ?_, hy⟩
    · apply mul_left_cancel₀ h4
      rw [mul_zero]
      simp only [b₂, b₄, b₆] at hf
      linear_combination (2 * y + W.a₁ * x + W.a₃) * hy - hf
    · apply mul_left_cancel₀ h2
      rw [mul_zero]
      simp only [b₂, b₄] at hg
      linear_combination W.a₁ * hy - hg

private structure Frame (W : WeierstrassCurve K) (x₀ y₀ α : K) : Prop where
  he : y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀ - (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) = 0
  hFX : W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄) = 0
  hFY : 2 * y₀ + W.a₁ * x₀ + W.a₃ = 0
  hα : α ^ 2 + W.a₁ * α - (3 * x₀ + W.a₂) = 0

private lemma exists_frame [IsAlgClosed K] (W : WeierstrassCurve K)
    (hd : W.Δ = 0) (hu : W.c₄ ≠ 0) :
    ∃ x y α : K, Frame W x y α ∧ α ≠ -W.a₁ - α := by
  obtain ⟨x, y, he, hx, hy⟩ := singular_coordinates W hd hu
  let q : Polynomial K := Polynomial.X ^ 2 + Polynomial.C W.a₁ * Polynomial.X -
    Polynomial.C (3 * x + W.a₂)
  have hq : q.degree = 2 := by unfold q; compute_degree!
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root q (by rw [hq]; norm_num)
  have ha : α ^ 2 + W.a₁ * α - (3 * x + W.a₂) = 0 := by simpa [q] using hα
  refine ⟨x, y, α, ⟨he, hx, hy, ha⟩, ?_⟩
  intro h
  have hb : W.b₂ + 12 * x = 0 := by
    rw [b₂]
    linear_combination (2 * α + W.a₁) * h - 4 * ha
  have hc : W.c₄ = (W.b₂ + 12 * x) ^ 2 := by
    simp only [c₄, b₂, b₄]
    linear_combination 48 * hx - 24 * W.a₁ * hy
  exact hu (by rw [hc, hb]; norm_num)

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {W : WeierstrassCurve K} {x₀ y₀ α : K}

private noncomputable def tc (W : WeierstrassCurve K) (x₀ y₀ α : K) : W.toAffine.Point → K
  | .zero => 1
  | .some x y _ => (y - y₀ - α * (x - x₀)) / (y - y₀ - (-W.a₁ - α) * (x - x₀))

private lemma tc_zero : tc W x₀ y₀ α 0 = 1 := rfl

private lemma tc_some {x y : K} (h : W.toAffine.Nonsingular x y) :
    tc W x₀ y₀ α (.some x y h) =
      (y - y₀ - α * (x - x₀)) / (y - y₀ - (-W.a₁ - α) * (x - x₀)) := rfl

variable (hd : Frame W x₀ y₀ α)
include hd

private lemma factor_eq {x y : K} (h : W.toAffine.Equation x y) :
    (y - y₀ - α * (x - x₀)) * (y - y₀ - (-W.a₁ - α) * (x - x₀)) = (x - x₀) ^ 3 := by
  simp only [equation_iff, toAffine] at h
  linear_combination h - hd.he - (x - x₀) * hd.hFX - (y - y₀) * hd.hFY -
    (x - x₀) ^ 2 * hd.hα

private lemma x_ne {x y : K} (h : W.toAffine.Nonsingular x y) : x ≠ x₀ := by
  intro hx
  have hf := factor_eq hd h.1
  simp only [hx, sub_self, mul_zero, sub_zero, zero_pow (by decide : 3 ≠ 0)] at hf
  have hy := sub_eq_zero.mp (mul_self_eq_zero.mp hf)
  rw [hx, hy, nonsingular_iff'] at h
  exact h.2.elim (fun e => e hd.hFX) (fun e => e hd.hFY)

private lemma factors_ne_zero {x y : K} (h : W.toAffine.Nonsingular x y) :
    y - y₀ - α * (x - x₀) ≠ 0 ∧ y - y₀ - (-W.a₁ - α) * (x - x₀) ≠ 0 := by
  rw [← mul_ne_zero_iff, factor_eq hd h.1]
  exact pow_ne_zero _ (sub_ne_zero.mpr (x_ne hd h))

private lemma tc_ne_zero (P : W.toAffine.Point) : tc W x₀ y₀ α P ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact one_ne_zero
  · obtain ⟨h₁, h₂⟩ := factors_ne_zero hd h
    exact div_ne_zero h₁ h₂

private lemma eq_zero_of_tc_eq_one (hαβ : α ≠ -W.a₁ - α) (P : W.toAffine.Point)
    (hP : tc W x₀ y₀ α P = 1) : P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [tc_some, div_eq_one_iff_eq (factors_ne_zero hd h).2] at hP
    exfalso
    apply mul_ne_zero (sub_ne_zero.mpr hαβ) (sub_ne_zero.mpr (x_ne hd h))
    linear_combination -hP

variable [DecidableEq K]

private lemma tc_neg (P : W.toAffine.Point) : tc W x₀ y₀ α (-P) = (tc W x₀ y₀ α P)⁻¹ := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← zero_def, _root_.neg_zero, tc_zero, inv_one]
  · rw [neg_some, tc_some, tc_some, negY, inv_div]
    have eA : -y - W.a₁ * x - W.a₃ - y₀ - α * (x - x₀) = -(y - y₀ - (-W.a₁ - α) * (x - x₀)) := by
      linear_combination -hd.hFY
    have eB : -y - W.a₁ * x - W.a₃ - y₀ - (-W.a₁ - α) * (x - x₀) = -(y - y₀ - α * (x - x₀)) := by
      linear_combination -hd.hFY
    rw [eA, eB, neg_div_neg_eq]

private lemma tc_add (P Q : W.toAffine.Point) :
    tc W x₀ y₀ α (P + Q) = tc W x₀ y₀ α P * tc W x₀ y₀ α Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rw [← zero_def, zero_add, tc_zero, one_mul]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rw [← zero_def, add_zero, tc_zero, mul_one]
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · have e := add_of_Y_eq (h₁ := h₁) (h₂ := h₂) hxy.1 hxy.2
    rw [e, tc_zero, eq_neg_of_add_eq_zero_left e, tc_neg hd, inv_mul_cancel₀ (tc_ne_zero hd _)]
  rw [add_some hxy]
  set L := W.toAffine.slope x₁ x₂ y₁ y₂ with hL
  set x₃ := W.toAffine.addX x₁ x₂ L with hx₃
  set μ := y₁ - L * x₁ with hμ
  have hcubic : Cubic.mk (1 : K) (-L ^ 2 - W.a₁ * L + W.a₂)
      (2 * x₁ * L ^ 2 + (W.a₁ * x₁ - 2 * y₁ - W.a₃) * L + (-W.a₁ * y₁ + W.a₄))
      (-x₁ ^ 2 * L ^ 2 + (2 * x₁ * y₁ + W.a₃ * x₁) * L - (y₁ ^ 2 + W.a₃ * y₁ - W.a₆)) =
      Cubic.mk 1 (-(x₁ + x₂ + x₃)) (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) (-(x₁ * x₂ * x₃)) := by
    have key := addPolynomial_slope h₁.left h₂.left hxy
    rw [addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at key
    exact key
  simp only [Cubic.mk.injEq, true_and] at hcubic
  obtain ⟨hv₁, hv₂, hv₃⟩ := hcubic
  set ν := L * x₀ + μ - y₀ with hν
  have hs₁ : -L ^ 2 - W.a₁ * L + (3 * x₀ + W.a₂) = -((x₁ - x₀) + (x₂ - x₀) + (x₃ - x₀)) := by
    linear_combination hv₁
  have hs₂ : -(2 * L + W.a₁) * ν =
      (x₁ - x₀) * (x₂ - x₀) + (x₁ - x₀) * (x₃ - x₀) + (x₂ - x₀) * (x₃ - x₀) := by
    linear_combination hv₂ + 2 * x₀ * hv₁ + L * hd.hFY + hd.hFX
  have hs₃ : -ν ^ 2 = -((x₁ - x₀) * (x₂ - x₀) * (x₃ - x₀)) := by
    linear_combination hv₃ + x₀ * hv₂ + x₀ ^ 2 * hv₁ + ν * hd.hFY + hd.he
  have hy₂ : y₂ = L * x₂ + μ := by
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      have := Y_eq_of_Y_ne h₁.left h₂.left hx hy
      rw [hμ, ← hx, this]; ring
    · have hL' : L * (x₁ - x₂) = y₁ - y₂ := by
        rw [hL, slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
      rw [hμ]
      linear_combination hL'
  have h₃ : W.toAffine.Nonsingular x₃ (W.toAffine.negAddY x₁ x₂ y₁ L) :=
    nonsingular_negAdd h₁ h₂ hxy
  have hneg : W.toAffine.negAddY x₁ x₂ y₁ L = L * x₃ + μ := by
    simp only [negAddY, hμ]; ring
  have hy₁ : y₁ = L * x₁ + μ := by rw [hμ]; ring
  have hprod (t : K) (ht : t ^ 2 + W.a₁ * t - (3 * x₀ + W.a₂) = 0) :
      (y₁ - y₀ - t * (x₁ - x₀)) * (y₂ - y₀ - t * (x₂ - x₀)) *
        (W.toAffine.negAddY x₁ x₂ y₁ L - y₀ - t * (x₃ - x₀)) = ν ^ 3 := by
    rw [hneg, hy₂, hy₁]
    linear_combination (L - t) ^ 3 * hs₃ - ((L - t) ^ 2 * ν) * hs₂ +
      ((L - t) * ν ^ 2) * hs₁ + (ν ^ 2 * (L - t)) * ht
  have hβ : (-W.a₁ - α) ^ 2 + W.a₁ * (-W.a₁ - α) - (3 * x₀ + W.a₂) = 0 := by
    linear_combination hd.hα
  change tc W x₀ y₀ α (-Affine.Point.some _ _ h₃) = _
  rw [tc_neg hd, tc_some, tc_some, tc_some, inv_div, div_mul_div_comm,
    div_eq_div_iff (factors_ne_zero hd h₃).1
      (mul_ne_zero (factors_ne_zero hd h₁).2 (factors_ne_zero hd h₂).2)]
  linear_combination hprod _ hβ - hprod _ hd.hα

private lemma tc_nsmul (P : W.toAffine.Point) (n : ℕ) :
    tc W x₀ y₀ α (n • P) = tc W x₀ y₀ α P ^ n := by
  induction n with
  | zero => rw [zero_smul, tc_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, tc_add hd, ih, pow_succ]

private lemma bound_of_frame (hαβ : α ≠ -W.a₁ - α) {n : ℕ} (hn : 0 < n) :
    {P : W.toAffine.Point | n • P = 0}.Finite ∧ {P : W.toAffine.Point | n • P = 0}.ncard ≤ n := by
  let S := {P : W.toAffine.Point | n • P = 0}
  have hinj : Set.InjOn (tc W x₀ y₀ α) S := by
    intro P _ Q _ hPQ
    apply sub_eq_zero.mp
    apply eq_zero_of_tc_eq_one hd hαβ
    rw [sub_eq_add_neg, tc_add hd, tc_neg hd, hPQ, mul_inv_cancel₀ (tc_ne_zero hd Q)]
  let T := (Polynomial.nthRoots n (1 : K)).toFinset
  have himage : tc W x₀ y₀ α '' S ⊆ ↑T := by
    rintro _ ⟨P, hP, rfl⟩
    change n • P = 0 at hP
    unfold T
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn, ← tc_nsmul hd,
      hP, tc_zero]
  refine ⟨Set.Finite.of_finite_image (T.finite_toSet.subset himage) hinj, ?_⟩
  calc S.ncard = (tc W x₀ y₀ α '' S).ncard := (hinj.ncard_image).symm
    _ ≤ (↑T : Set K).ncard := Set.ncard_le_ncard himage T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ ≤ Multiset.card (Polynomial.nthRoots n (1 : K)) := Multiset.toFinset_card_le _
    _ ≤ n := Polynomial.card_nthRoots n 1

end

theorem bound (k : Type) [Field k] [DecidableEq k] (E : WeierstrassCurve k)
    (hd : E.Δ = 0) (hu : E.c₄ ≠ 0) (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) :
    {P : E.toAffine.Point | l • P = 0}.Finite ∧ {P : E.toAffine.Point | l • P = 0}.ncard ≤ l := by
  classical
  let K := AlgebraicClosure k
  let W := E.baseChange K
  have hΔ : W.Δ = 0 := by simp [W, WeierstrassCurve.baseChange, hd]
  have hc : W.c₄ ≠ 0 := by
    rw [show W = E.map (algebraMap k K) from rfl, map_c₄]
    exact fun h => hu ((algebraMap k K).injective (h.trans (map_zero _).symm))
  obtain ⟨x, y, α, hf, hα⟩ := exists_frame W hΔ hc
  have hpos : 0 < l := Nat.pos_of_ne_zero fun h => hl (by rw [h, Nat.cast_zero])
  obtain ⟨hfin, hcard⟩ := bound_of_frame hf hα hpos
  let g : E.toAffine.Point →+ W.toAffine.Point := Affine.Point.baseChange (W' := E.toAffine) k K
  have hg : Function.Injective g :=
    Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId k K)
  have himage : g '' {P : E.toAffine.Point | l • P = 0} ⊆ {P | l • P = 0} := by
    rintro _ ⟨P, hP, rfl⟩
    rw [Set.mem_setOf_eq] at hP ⊢
    rw [← map_nsmul, hP, map_zero]
  have hinj : Set.InjOn g {P : E.toAffine.Point | l • P = 0} := hg.injOn
  refine ⟨Set.Finite.of_finite_image (hfin.subset himage) hinj, ?_⟩
  rw [← hinj.ncard_image]
  exact (Set.ncard_le_ncard himage hfin).trans hcard

end NodeCard

namespace NodeCusp

open WeierstrassCurve

private def cusp (k : Type) [Field k] : Affine k := ⟨0, 0, 0, 0, 0⟩

section
variable {k : Type} [Field k]

private lemma parametrise {x y : k} (h : (cusp k).Nonsingular x y) :
    ∃ r : k, r ≠ 0 ∧ x = r ^ 2 ∧ y = r ^ 3 := by
  have he : y ^ 2 = x ^ 3 := by
    simpa [cusp] using (Affine.equation_iff x y).mp h.1
  have hx : x ≠ 0 := by
    rintro rfl
    have hy : y = 0 := by simpa using he
    subst y
    simp [cusp] at h
  have hr : (y / x) ^ 2 = x := by
    rw [div_pow, he, show x ^ 3 = x * x ^ 2 by ring,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hx)]
  refine ⟨y / x, ?_, hr.symm, ?_⟩
  · intro e
    apply hx
    rw [← hr, e, zero_pow (by decide)]
  · rw [pow_succ, hr, mul_div_cancel₀ y hx]

private lemma power_ratio {r : k} (hr : r ≠ 0) : r ^ 2 / r ^ 3 = 1 / r := by
  rw [div_eq_div_iff (pow_ne_zero 3 hr) hr, one_mul, ← pow_succ]

-- If the line has slope m, its third intersection has parameter m - r - s.
private lemma sum_parameter {r s m : k} (hr : r ≠ 0) (hs : s ≠ 0)
    (hm : m * (r + s) = r ^ 2 + r * s + s ^ 2) :
    (cusp k).addX (r ^ 2) (s ^ 2) m / (cusp k).addY (r ^ 2) (s ^ 2) (r ^ 3) m =
      r ^ 2 / r ^ 3 + s ^ 2 / s ^ 3 := by
  let p := r + s - m
  have hps : p * (r + s) = r * s := by
    unfold p
    linear_combination -hm
  have hp : p ≠ 0 := by
    intro e
    rw [e, zero_mul] at hps
    exact mul_ne_zero hr hs hps.symm
  have hx : (cusp k).addX (r ^ 2) (s ^ 2) m = p ^ 2 := by
    simp only [p, cusp, Affine.addX]
    linear_combination 2 * hm
  have hy : (cusp k).addY (r ^ 2) (s ^ 2) (r ^ 3) m = p ^ 3 := by
    simp only [p, cusp, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX]
    linear_combination (2 * r + s - 3 * m) * hm
  rw [hx, hy, power_ratio hp, power_ratio hr, power_ratio hs, one_div_add_one_div hr hs,
    div_eq_div_iff hp (mul_ne_zero hr hs), one_mul, mul_comm (r + s), hps]

variable [DecidableEq k]

private lemma slope_relation {r s : k} (hr : r ≠ 0)
    (h : ¬ (r ^ 2 = s ^ 2 ∧ r ^ 3 = (cusp k).negY (s ^ 2) (s ^ 3))) :
    (cusp k).slope (r ^ 2) (s ^ 2) (r ^ 3) (s ^ 3) * (r + s) =
      r ^ 2 + r * s + s ^ 2 := by
  by_cases hx : r ^ 2 = s ^ 2
  · have hy : r ^ 3 ≠ (cusp k).negY (s ^ 2) (s ^ 3) := fun e => h ⟨hx, e⟩
    have hrs : r = s := by
      apply (sq_eq_sq_iff_eq_or_eq_neg.mp hx).resolve_right
      intro e
      apply hy
      rw [e]
      simp only [Affine.negY, cusp]
      ring
    subst s
    have ht : (cusp k).slope (r ^ 2) (r ^ 2) (r ^ 3) (r ^ 3) *
        (r ^ 3 - (cusp k).negY (r ^ 2) (r ^ 3)) = 3 * (r ^ 2) ^ 2 := by
      rw [Affine.slope_of_Y_ne rfl hy, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
      simp [cusp]
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    simp only [Affine.negY, cusp] at ht ⊢
    linear_combination ht
  · have hc : (cusp k).slope (r ^ 2) (s ^ 2) (r ^ 3) (s ^ 3) *
        (r ^ 2 - s ^ 2) = r ^ 3 - s ^ 3 := by
      rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    have hne : r ≠ s := fun e => hx (congrArg (· ^ 2) e)
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hc

private def coordinate : (cusp k).Point → k
  | .zero => 0
  | .some x y _ => x / y

end

private noncomputable def chart (k : Type) [Field k] [DecidableEq k] : (cusp k).Point →+ k where
  toFun := coordinate
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x, y, a⟩) (_ | ⟨z, w, b⟩)
    · exact (zero_add (0 : k)).symm
    · exact (zero_add (z / w)).symm
    · exact (add_zero (x / y)).symm
    · by_cases h : x = z ∧ y = (cusp k).negY z w
      · rw [Affine.Point.add_of_Y_eq h.1 h.2]
        change 0 = x / y + z / w
        rw [h.1, h.2]
        simp [cusp, div_neg]
      · obtain ⟨r, hr, rfl, rfl⟩ := parametrise a
        obtain ⟨s, hs, rfl, rfl⟩ := parametrise b
        rw [Affine.Point.add_some h]
        exact sum_parameter hr hs (slope_relation hr h)

theorem trivial_torsion (k : Type) [Field k] [DecidableEq k] (l : ℕ) (hl : (l : k) ≠ 0) :
    let E : WeierstrassCurve k := ⟨0, 0, 0, 0, 0⟩
    ∀ P : E.toAffine.Point, l • P = 0 → P = 0 := by
  change ∀ P : (cusp k).Point, l • P = 0 → P = 0
  intro P h
  have hm := congrArg (chart k) h
  rw [map_nsmul, map_zero, nsmul_eq_mul] at hm
  have hz := (mul_eq_zero.mp hm).resolve_left hl
  cases P with
  | zero => rfl
  | some x y a =>
    change x / y = 0 at hz
    obtain ⟨r, hr, rfl, rfl⟩ := parametrise a
    exact (div_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 3 hr) hz).elim

end NodeCusp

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

private lemma red_neg {P : (W.map R.subtype).Point} {Q : (W.map φ).Point}
    (h : Red W φ P Q) : Red W φ (-P) (-Q) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, y, a, b, rfl, rfl⟩
  · exact Or.inl ⟨neg_zero, neg_zero⟩
  rw [Affine.Point.neg_some, Affine.Point.neg_some]
  exact red_of_values x (W.negY x y) rfl (Affine.map_negY (W' := W) R.subtype x y)
    rfl (Affine.map_negY (W' := W) φ x y)

private theorem smooth_group {V : Type} [AddCommGroup V]
    (W : Affine R) (φ : R →+* L)
    (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    (T : V →+ (W.map R.subtype).Point) (ht : Function.Injective T)
    (hc : ∀ i : V, ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      T i = Affine.Point.some _ _ a → x ∈ R ∧ y ∈ R) :
    ∃ (U : AddSubgroup V) (r : U →+ (W.map φ).Point), Function.Injective r ∧
      (∀ i : U, Red W φ (T i.val) (r i)) ∧
      ∀ i ∉ U, ∀ (x y : R) (a : (W.map R.subtype).Nonsingular x y),
        T i = Affine.Point.some _ _ a → ¬ (W.map φ).Nonsingular (φ x) (φ y) := by
  have hsum {i j : V} {P Q : (W.map φ).Point}
      (hp : Red W φ (T i) P) (hq : Red W φ (T j) Q) :
      Red W φ (T (i + j)) (P + Q) := by
    rw [map_add]
    refine red_add hi hp hq ?_
    intro x y a he
    exact (hc (i+j) x y a (by rw [map_add, he])).1
  let U : AddSubgroup V :=
    { carrier := {i | ∃ Q, Red W φ (T i) Q}
      zero_mem' := ⟨0,Or.inl ⟨map_zero T,rfl⟩⟩
      add_mem' := by
        rintro i j ⟨P,hp⟩ ⟨Q,hq⟩
        exact ⟨P+Q, hsum hp hq⟩
      neg_mem' := by
        rintro i ⟨P,hp⟩
        exact ⟨-P, by rw [map_neg]; exact red_neg hp⟩ }
  have hred (i : U) : ∃ Q, Red W φ (T i.val) Q := i.property
  choose f hf using hred
  let r : U →+ (W.map φ).Point :=
    { toFun := f
      map_zero' := red_unique (hf 0) (Or.inl ⟨map_zero T,rfl⟩)
      map_add' := fun i j => red_unique (hf (i+j)) (hsum (hf i) (hf j)) }
  refine ⟨U, r, ?_, hf, ?_⟩
  · apply (injective_iff_map_eq_zero r).mpr
    intro i e
    rcases hf i with ⟨h,_⟩ | ⟨_,_,_,_,_,h⟩
    · exact Subtype.ext (ht (h.trans (map_zero T).symm))
    · change f i = 0 at e
      rw [h] at e
      cases e
  · intro i hi x y a he b
    exact hi ⟨Affine.Point.some _ _ b, Or.inr ⟨x,y,a,b,he,rfl⟩⟩

end IntegralSubgroup

namespace TorsionReduction

open WeierstrassCurve
open scoped WithZero

private lemma killed {k : Type} [Field k] [DecidableEq k] {l : ℕ}
    {U : AddSubgroup (Fin 2 → ZMod l)} {D : WeierstrassCurve k}
    (r : U →+ D.toAffine.Point) (i : U) : l • r i = 0 := by
  have hi : l • i = 0 := Subtype.ext (ZModModule.char_nsmul_eq_zero l i.val)
  rw [← map_nsmul, hi, map_zero]

/-- On the cuspidal equation a singular affine point has zero abscissa. -/
private lemma cusp_zero {k : Type} [Field k] (x y : k)
    (he : (⟨0,0,0,0,0⟩ : WeierstrassCurve k).toAffine.Equation x y)
    (hs : ¬ (⟨0,0,0,0,0⟩ : WeierstrassCurve k).toAffine.Nonsingular x y) :
    x = 0 := by
  have hy : 2*y = 0 := by
    by_contra h
    apply hs
    apply (Affine.nonsingular_iff' ..).mpr
    exact ⟨he, Or.inr (by simpa using h)⟩
  have hx : 3*x^2 = 0 := by
    by_contra h
    apply hs
    apply (Affine.nonsingular_iff' ..).mpr
    exact ⟨he, Or.inl (by simpa using h)⟩
  have h := (Affine.equation_iff ..).mp he
  simp at h
  apply (pow_eq_zero_iff three_ne_zero).mp
  linear_combination x * hx - y * hy + 2 * h

end TorsionReduction

open WeierstrassCurve IntegralSubgroup TorsionReduction
open scoped WithZero

set_option maxHeartbeats 1200000 in
private theorem cusp_vanish :
  ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (v : Valuation K ℤᵐ⁰)
    (E : WeierstrassCurve K),
    (∀ x ∈ ({E.a₁,E.a₂,E.a₃,E.a₄,E.a₆} : Set K), v x ≤ 1) →
    ∀ (l : ℕ) [Fact l.Prime], v (l : K) = 1 →
    ∀ T : (Fin 2 → ZMod l) →+ E.toAffine.Point, Function.Injective T →
    (∀ (i : Fin 2 → ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1) →
    (∀ x ∈ ({E.a₁,E.a₂,E.a₃,E.a₄,E.a₆} : Set K), v x < 1) →
      ∀ (i : Fin 2 → ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y),
        T i = .some x y h → v x ≠ 1 := by
  intro K _ _ _ v E hE
  let O := v.valuationSubring
  let R := O.toSubring
  let k := IsLocalRing.ResidueField O
  let φ : R →+* k := IsLocalRing.residue O
  letI : DecidableEq k := Classical.decEq k
  have hz (x : R) : φ x = 0 ↔ v x < 1 :=
    (IsLocalRing.residue_eq_zero_iff (R := O) x).trans (Valuation.mem_maximalIdeal_iff (v := v))
  have hi (t : K) (ht : _root_.IsIntegral R t) : t ∈ R := by
    have h : _root_.IsIntegral O t := ht
    obtain ⟨x, he⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    rw [← he]
    exact x.property
  let W : WeierstrassCurve R :=
    ⟨⟨E.a₁, hE _ (by simp)⟩, ⟨E.a₂, hE _ (by simp)⟩, ⟨E.a₃, hE _ (by simp)⟩,
      ⟨E.a₄, hE _ (by simp)⟩, ⟨E.a₆, hE _ (by simp)⟩⟩
  have e : E = W.map R.subtype := rfl
  rw [e]
  intro l _ hl T ht hc
  have hl' : (l : k) ≠ 0 := by
    rw [← map_natCast φ, ne_eq, hz, Subring.coe_natCast]
    exact hl.not_lt
  let D := W.map φ
  obtain ⟨U,r,hr,_,ho⟩ := smooth_group W.toAffine φ hi T ht hc
  have eqn (x y : R) (h : (W.map R.subtype).toAffine.Nonsingular x y) :
      D.toAffine.Equation (φ x) (φ y) := by
    have hg : W.toAffine.Equation x y :=
      (W.toAffine.map_equation R.subtype_injective x y).mp h.1
    exact hg.map φ
  intro hsmall i x y h he hx
  have heD : D = (⟨0,0,0,0,0⟩ : WeierstrassCurve k) := by
    ext <;> apply (hz _).mpr <;> apply hsmall <;> simp
  have hnot : i ∉ U := by
    intro hmem
    let j : U := ⟨i,hmem⟩
    have htriv : ∀ P : D.toAffine.Point, l • P = 0 → P = 0 := by
      rw [heD]
      exact NodeCusp.trivial_torsion k l hl'
    have hj : j = 0 := hr ((htriv _ (killed r j)).trans (map_zero r).symm)
    have h0 : i = 0 := congrArg Subtype.val hj
    rw [h0, map_zero] at he
    cases he
  obtain ⟨a,b⟩ := hc i x y h he
  let X : R := ⟨x,a⟩
  let Y : R := ⟨y,b⟩
  have hn : ¬ D.toAffine.Nonsingular (φ X) (φ Y) := ho i hnot X Y h he
  have hEq := eqn X Y h
  rw [heD] at hn hEq
  exact hx.not_lt ((hz X).mp (cusp_zero _ _ hEq hn))

namespace SignPlane

open WeierstrassCurve
open scoped WithZero

section

variable {K : Type} [Field K]

private def vert (E : WeierstrassCurve K) (x y : K) : K :=
  2 * y + E.a₁ * x + E.a₃

private def horiz (E : WeierstrassCurve K) (x y : K) : K :=
  3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y

private structure Near (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K) (x y : K) : Prop where
  eqn : E.toAffine.Equation x y
  ix : v x ≤ 1
  iy : v y ≤ 1
  cy : v (vert E x y) < 1
  bx : v (horiz E x y) < 1

variable {v : Valuation K ℤᵐ⁰} {E : WeierstrassCurve K} {x y z w : K}

private lemma small_mul {a b : K} (ha : v a ≤ 1) (hb : v b < 1) : v (a * b) < 1 := by
  rw [v.map_mul]
  exact mul_lt_of_le_one_of_lt ha hb

-- The partial derivatives at two points control the cube of their difference in x.
private lemma close_x (P : Near v E x y) (Q : Near v E z w) : v (x - z) < 1 := by
  have he : (x - z) ^ 3 = (x - z) * (horiz E x y + horiz E z w) -
      (y - w) * (vert E x y + vert E z w) := by
    have hp := (Affine.equation_iff' ..).mp P.eqn
    have hq := (Affine.equation_iff' ..).mp Q.eqn
    unfold horiz vert
    linear_combination 2 * hp - 2 * hq
  have h : v ((x - z) ^ 3) < 1 := by
    rw [he]
    exact v.map_sub_lt (small_mul (v.map_sub_le P.ix Q.ix) (v.map_add_lt P.bx Q.bx))
      (small_mul (v.map_sub_le P.iy Q.iy) (v.map_add_lt P.cy Q.cy))
  rw [v.map_pow] at h
  exact lt_of_not_ge fun hge => h.not_ge (one_le_pow₀ hge)

private lemma node (P : Near v E x y) (ha : v E.a₁ ≤ 1) (hu : v E.c₄ = 1) :
    ¬ v (E.a₁ ^ 2 + 4 * (E.a₂ + 3 * x)) < 1 := by
  intro hb
  have he : E.c₄ = (E.a₁ ^ 2 + 4 * (E.a₂ + 3 * x)) ^ 2 -
      24 * (2 * horiz E x y + E.a₁ * vert E x y) := by
    simp only [c₄, b₂, b₄, horiz, vert]
    ring
  have h : v E.c₄ < 1 := by
    rw [he]
    apply v.map_sub_lt
    · rw [v.map_pow]
      exact pow_lt_one₀ zero_le hb (by decide : (2 : ℕ) ≠ 0)
    · have h24 : v (24 : K) ≤ 1 := ofNat_mem v.integer 24
      have h2 : v (2 : K) ≤ 1 := ofNat_mem v.integer 2
      exact small_mul h24 (v.map_add_lt (small_mul h2 P.bx) (small_mul ha P.cy))
  exact h.ne hu

variable [DecidableEq K]

-- For an ordinary node the two secants through P and ±Q cannot have both
-- the sum of their slopes plus a₁ and the difference of their slopes small.
private lemma separate (P : Near v E x y) (Q : Near v E z w)
    (ha : v E.a₁ ≤ 1) (hu : v E.c₄ = 1) (hx : x ≠ z)
    (hp : v (E.toAffine.addX x z (E.toAffine.slope x z y w) - x) < 1)
    (hq : v (E.toAffine.addX x z (E.toAffine.slope x z y (E.toAffine.negY z w)) - x) < 1) :
    v (vert E x y) ≠ v (vert E z w) := by
  intro heq
  let m := E.toAffine.slope x z y w
  let n := E.toAffine.slope x z y (E.toAffine.negY z w)
  have hm : m * (x - z) = y - w := by
    unfold m
    rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  have hn : n * (x - z) = y - E.toAffine.negY z w := by
    unfold n
    rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  simp only [Affine.negY] at hn
  have hc : (x - z) * (m + n + E.a₁) = vert E x y := by
    unfold vert
    linear_combination hm + hn
  have hd : (x - z) * (n - m) = vert E z w := by
    unfold vert
    linear_combination hn - hm
  have hv : v (m + n + E.a₁) = v (n - m) := by
    apply mul_left_cancel₀ (v.ne_zero_iff.mpr (sub_ne_zero.mpr hx))
    rw [← v.map_mul, ← v.map_mul, hc, hd, heq]
  have hprod : (n - m) * (m + n + E.a₁) =
      (E.toAffine.addX x z n - x) - (E.toAffine.addX x z m - x) := by
    unfold Affine.addX
    ring
  have hlt : v ((n - m) * (m + n + E.a₁)) < 1 := by
    rw [hprod]
    exact v.map_sub_lt hq hp
  rw [v.map_mul, hv] at hlt
  have hdiff : v (n - m) < 1 :=
    lt_of_not_ge fun hge => hlt.not_ge (one_le_mul_of_one_le_of_one_le hge hge)
  have htan : v (2 * m + E.a₁) < 1 := by
    rw [show 2 * m + E.a₁ = (m + n + E.a₁) - (n - m) by ring]
    exact v.map_sub_lt (hv.trans_lt hdiff) hdiff
  apply node P ha hu
  have hb : E.a₁ ^ 2 + 4 * (E.a₂ + 3 * x) =
      (2 * m + E.a₁) ^ 2 - 4 * ((E.toAffine.addX x z m - x) + (z - x)) := by
    unfold Affine.addX
    ring
  rw [hb]
  apply v.map_sub_lt
  · rw [v.map_pow]
    exact pow_lt_one₀ zero_le htan (by decide : (2 : ℕ) ≠ 0)
  · have h4 : v (4 : K) ≤ 1 := ofNat_mem v.integer 4
    exact small_mul h4 (v.map_add_lt hp (close_x Q P))

private lemma near_sum {l : ℕ} (T : (Fin 2 → ZMod l) →+ E.toAffine.Point)
    (hall : ∀ i x y (h : E.toAffine.Nonsingular x y),
      T i = Affine.Point.some x y h → Near v E x y)
    {i j : Fin 2 → ZMod l} {p : E.toAffine.Nonsingular x y} {q : E.toAffine.Nonsingular z w}
    (hp : T i = Affine.Point.some x y p) (hq : T j = Affine.Point.some z w q)
    (hne : ¬ (x = z ∧ y = E.toAffine.negY z w)) :
    Near v E (E.toAffine.addX x z (E.toAffine.slope x z y w))
      (E.toAffine.addY x z y (E.toAffine.slope x z y w)) := by
  apply hall (i + j) _ _ (Affine.nonsingular_add p q hne)
  rw [map_add, hp, hq, Affine.Point.add_some hne]

end

/-- Equal valuations of the vertical derivatives determine the point up to sign. -/
theorem pair {K : Type} [Field K] [CharZero K] [DecidableEq K] (v : Valuation K ℤᵐ⁰)
    (E : WeierstrassCurve K) (ha : v E.a₁ ≤ 1) (hu : v E.c₄ = 1)
    (l : ℕ) [Fact l.Prime] (T : (Fin 2 → ZMod l) →+ E.toAffine.Point) (hi : Function.Injective T)
    (hs : ∀ i : Fin 2 → ZMod l, i ≠ 0 → ∀ (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1 ∧ v (2 * y + E.a₁ * x + E.a₃) < 1 ∧
        v (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) < 1)
    (i j : Fin 2 → ZMod l) (hi0 : i ≠ 0) (hj0 : j ≠ 0)
    (he : ∀ (x y z w : K) (h : E.toAffine.Nonsingular x y) (h' : E.toAffine.Nonsingular z w),
      T i = .some x y h → T j = .some z w h' →
        v (2 * y + E.a₁ * x + E.a₃) = v (2 * w + E.a₁ * z + E.a₃)) :
    j = i ∨ j = -i := by
  have hall (a : Fin 2 → ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y)
      (e : T a = Affine.Point.some x y h) : Near v E x y := by
    have hn : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at e
      exact Affine.Point.some_ne_zero h e.symm
    obtain ⟨hx, hy, hv, hb⟩ := hs a hn x y h e
    exact ⟨h.1, hx, hy, hv, hb⟩
  have points (a : Fin 2 → ZMod l) (hn : a ≠ 0) : ∃ (x y : K) (h : E.toAffine.Nonsingular x y),
      T a = Affine.Point.some x y h := by
    cases e : T a with
    | zero => exact (hn (hi (e.trans (map_zero T).symm))).elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  obtain ⟨x, y, p, ep⟩ := points i hi0
  obtain ⟨z, w, q, eq⟩ := points j hj0
  have hsame : x = z := by
    by_contra hx
    have P := hall i x y p ep
    have Q := hall j z w q eq
    have hn : E.toAffine.Nonsingular z (E.toAffine.negY z w) :=
      (Affine.nonsingular_neg ..).mpr q
    have en : T (-j) = Affine.Point.some _ _ hn := by
      rw [map_neg, eq, Affine.Point.neg_some]
    have plus := near_sum T hall ep eq (fun H => hx H.1)
    have minus := near_sum T hall ep en (fun H => hx H.1)
    exact separate P Q ha hu hx (close_x plus P) (close_x minus P) (he x y z w p q ep eq)
  rcases (Affine.Point.X_eq_iff (h₁ := p) (h₂ := q)).mp hsame with hp | hn
  · left
    exact hi (eq.trans (hp.symm.trans ep.symm))
  · right
    apply hi
    rw [map_neg, ep, eq, hn, neg_neg]

end SignPlane

namespace FrobLine

-- If one vector moves, adding it to a fixed vector forces the latter to equal its negative.
private lemma det_of_signs {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (h : ∀ x, M.mulVec x = x ∨ M.mulVec x = -x) : M.det = 1 := by
  by_cases hp : ∀ x, M.mulVec x = x
  · have he : M = 1 := Matrix.ext_iff_mulVec.mpr fun x => by rw [hp, Matrix.one_mulVec]
    rw [he, Matrix.det_one]
  obtain ⟨x, hx⟩ := not_forall.mp hp
  have hx' := (h x).resolve_left hx
  have hn (y : Fin 2 → R) : M.mulVec y = -y := by
    rcases h (x + y) with hxy | hxy
    · rcases h y with hy | hy
      · rw [Matrix.mulVec_add, hy] at hxy
        exact (hx (add_right_cancel hxy)).elim
      · exact hy
    · rw [Matrix.mulVec_add, hx', neg_add] at hxy
      exact add_left_cancel hxy
  have he : M = -1 := Matrix.ext_iff_mulVec.mpr fun x => by
    rw [hn, Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [he, Matrix.det_neg, Fintype.card_fin, Matrix.det_one, neg_sq, one_pow, mul_one]

theorem eigen (l : ℕ) [Fact l.Prime] (U : AddSubgroup (Fin 2 → ZMod l))
    (hu : Nat.card U ≤ l) (M : Matrix (Fin 2) (Fin 2) (ZMod l)) (hd : M.det ≠ 1)
    (ha : ∀ x ∈ U, M.mulVec x ∈ U)
    (hs : U = ⊥ → ∀ x, M.mulVec x = x ∨ M.mulVec x = -x) :
    ∃ (z : Fin 2 → ZMod l) (c : ZMod l), z ∈ U ∧ z ≠ 0 ∧ M.mulVec z = c • z := by
  rcases U.bot_or_exists_ne_zero with hb | ⟨z, hz, hn⟩
  · exact (hd (det_of_signs M (hs hb))).elim
  let line : ZMod l → U := fun c => ⟨c • z, ZMod.smul_mem (K := U) hz c⟩
  have hi : Function.Injective line := by
    intro c d h
    exact smul_left_injective (ZMod l) hn (congrArg Subtype.val h)
  have hcard : Nat.card U ≤ Nat.card (ZMod l) := by rw [Nat.card_zmod]; exact hu
  obtain ⟨c, hc⟩ := (hi.bijective_of_nat_card_le hcard).2 ⟨M.mulVec z, ha z hz⟩
  exact ⟨z, c, hz, hn, (congrArg Subtype.val hc).symm⟩

end FrobLine

namespace FrobVal

open NumberField IsDedekindDomain
open scoped Pointwise

private lemma preserve_le_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L)
    (hσ : σ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) w.asIdeal) (z : L)
    (hz : w.valuation L z ≤ 1) : w.valuation L (σ z) ≤ 1 := by
  let v := w.valuation L
  let ι := algebraMap (𝓞 L) L
  obtain ⟨a, ⟨d, hd⟩, ha⟩ := w.exists_primeCompl_mul_eq_of_integer z hz
  change z * ι d = ι a at ha
  have hd' : σ • d ∉ w.asIdeal := by
    intro h
    apply hd
    change d ∈ w.asIdeal
    apply (Ideal.smul_mem_pointwise_smul_iff (a := σ) (S := w.asIdeal) (x := d)).mp
    rwa [MulAction.mem_stabilizer_iff.mp hσ]
  have hunit : v (σ (ι d)) = 1 :=
    (w.valuation_eq_one_iff_notMem (K := L) (r := σ • d)).mpr hd'
  have h : v (σ (ι a)) ≤ 1 := w.valuation_le_one (K := L) (σ • a)
  rw [← ha, map_mul, v.map_mul, hunit, mul_one] at h
  exact h

/-- The stabiliser of the prime preserves the order of valuations.
Each finite orbit therefore has constant valuation. -/
theorem preserve (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] [Finite (𝓞 L ⧸ w.asIdeal)] (z : L) :
    let σ := arithFrobAt ℤ (L ≃ₐ[ℚ] L) w.asIdeal
    w.valuation L (σ z) = w.valuation L z := by
  intro σ
  classical
  let D := MulAction.stabilizer (L ≃ₐ[ℚ] L) w.asIdeal
  have hσ : σ ∈ D := IsArithFrobAt.arithFrobAt_mem_stabilizer ℤ (L ≃ₐ[ℚ] L) w.asIdeal
  let v := w.valuation L
  have equiv (g : D) : v.IsEquiv (v.comap g.val.toAlgHom.toRingHom) := by
    apply Valuation.isEquiv_of_val_le_one
    intro x
    change v x ≤ 1 ↔ v (g.val x) ≤ 1
    refine ⟨preserve_le_one w g.val g.property x, ?_⟩
    intro hx
    have h := preserve_le_one w g.val⁻¹ (D.inv_mem g.property) (g.val x) hx
    rwa [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply] at h
  letI : Fintype D := Fintype.ofFinite D
  obtain ⟨τ, _, hτ⟩ := Finset.exists_max_image Finset.univ
    (fun g : D => v (g.val z)) Finset.univ_nonempty
  have upper (g : D) : v (g.val z) ≤ v z :=
    (equiv τ (g.val z) z).mpr (hτ (τ * g) (Finset.mem_univ _))
  refine le_antisymm (upper ⟨σ, hσ⟩) ?_
  have hi : v (σ.symm z) ≤ v z := upper ⟨σ⁻¹, D.inv_mem hσ⟩
  have he : v (σ (σ.symm z)) ≤ v (σ z) := (equiv ⟨σ, hσ⟩ (σ.symm z) z).mp hi
  rwa [AlgEquiv.apply_symm_apply] at he

end FrobVal


open NumberField IsDedekindDomain WeierstrassCurve
open scoped WithZero

namespace SmoothLine

open scoped Classical

private lemma kernel_zero {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    (φ : (w.valuation L).valuationSubring.toSubring →+* K)
    (x : (w.valuation L).valuationSubring) : φ x = 0 ↔ w.valuation L x < 1 := by
  let R := (w.valuation L).valuationSubring
  let ψ : R →+* K := φ
  letI : Ring.KrullDimLE 1 R := by
    unfold R
    rw [← w.valuationSubringAtPrime_eq_valuationSubring (K := L)]
    infer_instance
  have h : RingHom.ker ψ ≠ ⊥ := by
    intro e
    have h' : (p : R) ∈ RingHom.ker ψ := by
      rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
    rw [e,Ideal.mem_bot] at h'
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero h'
  have he : RingHom.ker ψ = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime ψ).isMaximal h)
  rw [← Valuation.mem_maximalIdeal_iff, ← he]
  rfl

private def Link {L K : Type} [Field L] [Field K] {R : Subring L} (φ : R →+* K)
    (E : WeierstrassCurve L) (V : WeierstrassCurve K)
    (P : E.toAffine.Point) (Q : V.toAffine.Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨ ∃ (x y : R) (a : E.toAffine.Nonsingular x y)
    (b : V.toAffine.Nonsingular (φ x) (φ y)),
    P = Affine.Point.some _ _ a ∧ Q = Affine.Point.some _ _ b

private lemma link_unique {L K : Type} [Field L] [Field K] {R : Subring L} {φ : R →+* K}
    {E : WeierstrassCurve L} {V : WeierstrassCurve K}
    {P : E.toAffine.Point} {Q Q' : V.toAffine.Point}
    (h : Link φ E V P Q) (h' : Link φ E V P Q') : Q = Q' := by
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

private lemma subgroup {L K : Type} [Field L] [Field K] [DecidableEq L] [DecidableEq K]
    {R : Subring L} (φ : R →+* K) (W : WeierstrassCurve R)
    (E : WeierstrassCurve L) (V : WeierstrassCurve K)
    (hE : W.map R.subtype = E) (hV : W.map φ = V)
    (hi : ∀ t : L, _root_.IsIntegral R t → t ∈ R)
    (l : ℕ) [Fact l.Prime] (T : (Fin 2 → ZMod l) →+ E.toAffine.Point)
    (ht : Function.Injective T)
    (hc : ∀ i x y (a : E.toAffine.Nonsingular x y), T i = .some _ _ a → x ∈ R ∧ y ∈ R) :
    ∃ (U : AddSubgroup (Fin 2 → ZMod l)) (r : U →+ V.toAffine.Point), Function.Injective r ∧
      (∀ i : U, Link φ E V (T i.val) (r i)) ∧
      ∀ i ∉ U, ∀ (x y : R) (a : E.toAffine.Nonsingular x y),
        T i = Affine.Point.some _ _ a → ¬ V.toAffine.Nonsingular (φ x) (φ y) := by
  subst E V
  exact IntegralSubgroup.smooth_group W.toAffine φ hi T ht hc

private lemma derivatives {L K : Type} [Field L] [Field K] (v : Valuation L ℤᵐ⁰)
    (φ : v.valuationSubring.toSubring →+* K) (hz : ∀ x, φ x = 0 ↔ v x < 1)
    (W : WeierstrassCurve v.valuationSubring.toSubring)
    (E : WeierstrassCurve L) (V : WeierstrassCurve K)
    (hE : W.map v.valuationSubring.toSubring.subtype = E) (hV : W.map φ = V)
    (X Y : v.valuationSubring.toSubring)
    (h : E.toAffine.Nonsingular X Y) (hn : ¬ V.toAffine.Nonsingular (φ X) (φ Y)) :
    v (2*(Y : L) + E.a₁*X + E.a₃) < 1 ∧
    v (3*(X : L)^2 + 2*E.a₂*X + E.a₄ - E.a₁*Y) < 1 := by
  subst E V
  let R := v.valuationSubring.toSubring
  have hg : W.toAffine.Equation X Y :=
    (W.toAffine.map_equation R.subtype_injective X Y).mp h.1
  have hs := hg.map φ
  constructor
  · apply (hz (2*Y + W.a₁*X + W.a₃)).mp
    by_contra h'
    simp only [map_add, map_mul, map_ofNat] at h'
    exact hn ((Affine.nonsingular_iff' ..).mpr ⟨hs, Or.inr h'⟩)
  · have eq : φ (3*X^2 + 2*W.a₂*X + W.a₄ - W.a₁*Y) = 0 := by
      by_contra h'
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at h'
      exact hn ((Affine.nonsingular_iff' ..).mpr ⟨hs, Or.inl (sub_ne_zero.mpr
        (sub_ne_zero.mp h').symm)⟩)
    have small (z : R) (h : φ z = 0) : v (R.subtype z) < 1 := (hz z).mp h
    have hh := small _ eq
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hh
    exact hh


set_option maxHeartbeats 2600000 in
private lemma eigen (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (p : ℕ) [hp : Fact p.Prime] (hbad : (p : ℤ) ∣ W.Δ) (hgood : ¬ (p : ℤ) ∣ W.c₄)
    (l : ℕ) [hl : Fact l.Prime] (hlp : max p 4 < l)
    (k : Type) [Field k] [Fintype k] [CharP k p] (hk : Nat.card k = p)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L]
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    [Finite (𝓞 L ⧸ w.asIdeal)] (M : Matrix (Fin 2) (Fin 2) (ZMod l))
    (hM : M.det = (p : ZMod l)) :
    let E := W.baseChange ℚ
    let V := W.map (Int.castRingHom k)
    let K := AlgebraicClosure k
    let F := Affine.Point.map (W' := V.toAffine) (FiniteField.frobeniusAlgHom k K)
    let σ := arithFrobAt ℤ (L ≃ₐ[ℚ] L) w.asIdeal
    ∀ T : (Fin 2 → ZMod l) →+ (E.baseChange L).toAffine.Point, Function.Injective T →
    (∀ i, Affine.Point.map (W' := E.toAffine) σ.toAlgHom (T i) = T (M.mulVec i)) →
    ∃ (r : ZMod l →+ (V.baseChange K).toAffine.Point) (u : ZMod l) (z : Fin 2 → ZMod l),
      Function.Injective r ∧ F (r 1) = r u ∧ z ≠ 0 ∧ M.mulVec z = u • z := by
  intro E V K F σ T ht ha
  let v := w.valuation L
  let R := v.valuationSubring.toSubring
  let B := W.map (Int.castRingHom R)
  let D := E.baseChange L
  let H := V.baseChange K
  obtain ⟨φ,hi,hfr⟩ := ValRes.specialise p K L w
  have hE : B.map R.subtype = D := by
    ext <;> simp [D,E,B,WeierstrassCurve.baseChange]
  have hV : B.map φ = H := by
    ext <;> simp [H,V,B,WeierstrassCurve.baseChange]
  have hz (x : R) : φ x = 0 ↔ v x < 1 := kernel_zero w p φ x
  have hc : ∀ u ∈ ({D.a₁,D.a₂,D.a₃,D.a₄,D.a₆} : Set L), v u ≤ 1 := by
    rw [← hE]
    intro u hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact B.a₁.property
    · exact B.a₂.property
    · exact B.a₃.property
    · exact B.a₄.property
    · exact B.a₆.property
  have hd : D.Δ ≠ 0 := by simp [D,E,WeierstrassCurve.baseChange,hΔ]
  have hvl : v (l : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), w.valuation_eq_one_iff_notMem]
    intro hm
    have e := (Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(p : ℤ)}) (l : ℤ)).mpr
      (by rw [map_natCast]; exact hm)
    have hp' : p ∣ l := Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp e)
    exact (by omega : p ≠ l) ((Nat.prime_dvd_prime_iff_eq hp.out hl.out).mp hp')
  have hint : ∀ (i : Fin 2 → ZMod l) (x y : L) (h : D.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1 := by
    by_contra hh
    obtain ⟨A,T',hT',hs,hb',i,x,y,h,g,hx⟩ := NodeScale.scale L v D hc hd l T ht hh
    exact cusp_vanish L v A (fun z hz' => (hs z hz').le) l hvl T' hT' hb' hs i x y h g hx
  obtain ⟨U,r,hr,hred,ho⟩ := subgroup φ B D H hE hV hi l T ht hint
  have hsing : H.Δ = 0 := by
    simp only [H,V,WeierstrassCurve.baseChange,map_Δ]
    obtain ⟨d,hd'⟩ := hbad
    rw [hd',map_mul,map_natCast,CharP.cast_eq_zero k p,zero_mul,map_zero]
  have hunit : H.c₄ ≠ 0 := by
    have ha' : (W.c₄ : K) ≠ 0 := by
      intro h
      exact hgood ((CharP.intCast_eq_zero_iff K p W.c₄).mp h)
    simpa [H,V,WeierstrassCurve.baseChange] using ha'
  have hvc : v D.c₄ = 1 := by
    rw [← hV,map_c₄] at hunit
    rw [← hE,map_c₄]
    exact le_antisymm B.c₄.property (le_of_not_gt (fun h => hunit ((hz B.c₄).mpr h)))
  have hkl : (l : K) ≠ 0 :=
    CharP.cast_ne_zero_of_ne_of_prime K hl.out (show p ≠ l by omega)
  obtain ⟨hfin,hcount⟩ := NodeCard.bound K H hsing hunit l hkl
  have hsize : Nat.card U ≤ l := by
    have e := Set.ncard_le_ncard_of_injOn (s := Set.univ) r
      (fun i _ => TorsionReduction.killed r i) hr.injOn hfin
    rw [Set.ncard_univ] at e
    exact e.trans hcount
  have hdet : M.det ≠ 1 := by
    rw [hM]
    intro he
    have hp1 := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega : p < l),ZMod.val_one] at hp1
    exact hp.out.ne_one hp1
  have hact (i : Fin 2 → ZMod l) (x y : L) (h : D.toAffine.Nonsingular x y)
      (he : T i = .some _ _ h) :
      ∃ h' : D.toAffine.Nonsingular (σ x) (σ y), T (M.mulVec i) = .some _ _ h' := by
    erw [← ha i,he,Affine.Point.map_some]
    exact ⟨_,rfl⟩
  have reduce_act (i : U) :
      ∃ h : M.mulVec i.val ∈ U, F (r i) = r ⟨M.mulVec i.val,h⟩ := by
    rcases hred i with ⟨e,_⟩ | ⟨x,y,a,b,he,hr'⟩
    · have h0 : i = 0 := Subtype.ext (ht (e.trans (map_zero _).symm))
      subst i
      simp
      exact (map_zero r).symm
    obtain ⟨a',ha'⟩ := hact _ _ _ a he
    obtain ⟨bx,by'⟩ := hint _ _ _ a' ha'
    let X : R := ⟨σ x,bx⟩
    let Y : R := ⟨σ y,by'⟩
    let f := FiniteField.frobeniusAlgHom k K
    have hx : f (φ x) = φ X := by
      change (φ x) ^ Fintype.card k = _
      rw [← Nat.card_eq_fintype_card,hk]
      exact (hfr x X rfl).symm
    have hy : f (φ y) = φ Y := by
      change (φ y) ^ Fintype.card k = _
      rw [← Nat.card_eq_fintype_card,hk]
      exact (hfr y Y rfl).symm
    have b' : H.toAffine.Nonsingular (φ X) (φ Y) := by
      rw [← hx,← hy]
      exact (V.toAffine.baseChange_nonsingular f.injective ..).mpr b
    have hmem : M.mulVec i.val ∈ U := by
      by_contra hn
      exact ho _ hn X Y a' ha' b'
    refine ⟨hmem,link_unique ?_ (hred ⟨_,hmem⟩)⟩
    refine Or.inr ⟨X,Y,a',b',ha',?_⟩
    rw [hr']
    erw [Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨hx,hy⟩
  have stay (x : Fin 2 → ZMod l) (hx : x ∈ U) : M.mulVec x ∈ U :=
    (reduce_act ⟨x,hx⟩).choose
  have signs (hu : U = ⊥) (i : Fin 2 → ZMod l) : M.mulVec i = i ∨ M.mulVec i = -i := by
    by_cases hn : i = 0
    · simp [hn]
    have hm : M.mulVec i ≠ 0 := by
      intro e
      apply hn
      apply ht
      apply Affine.Point.map_injective (W' := E.toAffine) σ.toAlgHom
      rw [ha,e,map_zero,map_zero]
    apply SignPlane.pair v D (hc _ (by simp)) hvc l T ht _ i (M.mulVec i) hn hm
    · intro x y z u h h' h1 h2
      obtain ⟨h3,e⟩ := hact i x y h h1
      rw [h2,Affine.Point.some.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      have h₁ : σ D.a₁ = D.a₁ := by simp [D,WeierstrassCurve.baseChange]
      have h₃ : σ D.a₃ = D.a₃ := by simp [D,WeierstrassCurve.baseChange]
      have val : v (σ (2*y + D.a₁*x + D.a₃)) = v (2*y + D.a₁*x + D.a₃) :=
        FrobVal.preserve p L w _
      rw [map_add σ,map_add σ,map_mul σ,map_mul σ,map_ofNat σ,h₁,h₃] at val
      exact val.symm
    · intro j hj x y h e
      obtain ⟨a,b⟩ := hint j x y h e
      have hnot : j ∉ U := by rw [hu]; exact hj
      exact ⟨a,b,derivatives v φ hz B D H hE hV ⟨x,a⟩ ⟨y,b⟩ h (ho j hnot _ _ h e)⟩
  obtain ⟨z,c,hz',hne,he⟩ := FrobLine.eigen l U hsize M hdet stay signs
  let line : ZMod l →+ U :=
    { toFun i := ⟨i • z,ZMod.smul_mem (K := U) hz' i⟩
      map_zero' := Subtype.ext (zero_smul _ _)
      map_add' := fun i j => Subtype.ext (add_smul i j z) }
  have hline : Function.Injective line := fun _ _ e => smul_left_injective _ hne (congrArg Subtype.val e)
  refine ⟨r.comp line,c,z,hr.comp hline,?_,hne,he⟩
  obtain ⟨_,he'⟩ := reduce_act (line 1)
  refine he'.trans (congrArg r (Subtype.ext ?_))
  change M.mulVec ((1 : ZMod l) • z) = c • z
  rwa [one_smul]

end SmoothLine

open NumberField WeierstrassCurve IsDedekindDomain
open scoped Classical

set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro E he v R M k p hm hk l _ hl L _ _ _ _ Q hQ hq hpQ hf ρ T hi ha g V F hd
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  have hp : p = (q : ℕ) := NodalModel.residueField_card_eq_prime v
  haveI hp' : Fact p.Prime := ⟨by rw [hp]; exact q.2⟩
  haveI : CharP k p := by
    letI : Fact (q : ℕ).Prime := ⟨q.2⟩
    let e₁ : R ≃+* ℤ_[q] :=
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
    let e : k ≃+* ZMod q :=
      (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
    apply (CharP.charP_iff_prime_eq_zero hp'.out).mpr
    apply e.injective
    rw [map_natCast,map_zero,hp,ZMod.natCast_self]
  obtain ⟨W,C,hC,hW,hbad,hunit⟩ := NodalModel.exists_model E he v hm
  have hCW : C⁻¹ • E = W.baseChange ℚ := by rw [← hC,inv_smul_smul]
  obtain ⟨A,hA⟩ := TransportResidue.change_model E v W C⁻¹ hCW hm hunit
  obtain ⟨j,hj,hact⟩ := PointDescend.transfer E (W.baseChange ℚ) C⁻¹ hCW L
  let U := j.comp T
  have hun : Function.Injective U := hj.comp hi
  have hu (i : Fin 2 → ZMod l) :
      Affine.Point.map (W' := (W.baseChange ℚ).toAffine) g.toAlgHom (U i) =
        U ((ρ g).mulVec i) := by
    change Affine.Point.map (W' := (W.baseChange ℚ).toAffine) g.toAlgHom (j (T i)) = j _
    rw [hact,ha]
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨Q,hQ,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  letI : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hpQ
  letI : Finite (𝓞 L ⧸ w.asIdeal) := hf
  obtain ⟨r,u,z,hr,he',hz,hz'⟩ :=
    SmoothLine.eigen W hW p hbad hunit l hl k rfl L w (ρ g) hd U hun hu
  obtain ⟨b,hb,bact⟩ := PointDescend.transfer (W.map (Int.castRingHom k)) V A
    hA.symm (AlgebraicClosure k)
  refine ⟨b.comp r,u,z,hb.comp hr,?_,hz,hz'⟩
  exact (bact (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)) (r 1)).trans (congrArg b he')
