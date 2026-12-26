import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_addEquiv_point_variableChange.lean
-- The point map is adapted from Fermat's Last Theorem in Lean 4,
-- copyright 2026 Anthropic, PBC. Apache-2.0.

namespace TateNormal

open WeierstrassCurve

noncomputable section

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
    have hden : ptX C x₁ - ptX C x₂ = ↑C.u⁻¹ ^ 2 * (x₁ - x₂) := by simp only [ptX]; ring
    have hnum : ptY C x₁ y₁ - ptY C x₂ y₂ = ↑C.u⁻¹ ^ 3 * ((y₁ - y₂) - C.s * (x₁ - x₂)) := by
      simp only [ptY]; ring
    rw [hden, hnum]
    field_simp <;> ring

private def pointFun : W.toAffine.Point → (C • W).toAffine.Point
  | 0 => 0
  | .some x y h => .some (ptX C x) (ptY C x y) ((nonsingular_pt_iff C W x y).mpr h)

private def pointMap : W.toAffine.Point →+ (C • W).toAffine.Point where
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

private lemma transport_origin {x y : K} (h : W.toAffine.Nonsingular x y)
    (hr : C.r = x) (ht : C.t = y) (l : ℕ) (hp : l • Affine.Point.some x y h = 0) :
    ∃ h' : (C • W).toAffine.Nonsingular 0 0, l • Affine.Point.some _ _ h' = 0 := by
  have hx : ptX C x = 0 := by rw [ptX, hr, sub_self, mul_zero]
  have hy : ptY C x y = 0 := by rw [ptY, hr, ht]; ring
  have he : l • pointMap C W (Affine.Point.some _ _ h) = 0 := by
    rw [← map_nsmul, hp, map_zero]
  have him : ∃ h' : (C • W).toAffine.Nonsingular (ptX C x) (ptY C x y),
      l • Affine.Point.some _ _ h' = 0 := ⟨(nonsingular_pt_iff C W x y).mpr h, he⟩
  rwa [hx, hy] at him

end Transport

-- The tangent at P is not vertical, and it meets the cubic again
-- at a point whose abscissa differs from that of P.
private lemma tangent_data {K : Type} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) {x y : K} (h : W.toAffine.Nonsingular x y)
    (h₂ : (2 : ℕ) • Affine.Point.some _ _ h ≠ 0)
    (h₃ : (3 : ℕ) • Affine.Point.some _ _ h ≠ 0) :
    let m := W.toAffine.slope x x y y
    let B := W.a₂ - m * W.a₁ + 3 * x - m ^ 2
    let D := W.a₃ + x * W.a₁ + 2 * y
    B ≠ 0 ∧ D ≠ 0 ∧ m * D = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
  intro m B D
  have hy : y ≠ W.toAffine.negY x y := by
    intro he
    apply h₂
    rw [two_smul]
    exact Affine.Point.add_self_of_Y_eq he
  have hD : D ≠ 0 := by
    intro he
    apply hy
    unfold D at he
    unfold Affine.negY
    linear_combination he
  have hB : B ≠ 0 := by
    intro he
    have hx : W.toAffine.addX x x m = x := by
      unfold B at he
      unfold Affine.addX
      linear_combination -he
    have hs := Affine.nonsingular_add h h (fun hxy => hy hxy.2)
    have htwo := Affine.Point.add_self_of_Y_ne (h₁ := h) hy
    rcases (Affine.Point.X_eq_iff (h₁ := hs) (h₂ := h)).mp hx with heq | heq
    · have hh := htwo.trans heq
      exact Affine.Point.some_ne_zero h (add_left_cancel (hh.trans (add_zero _).symm))
    · apply h₃
      rw [show (3 : ℕ) = 2 + 1 by decide, add_smul, one_smul, two_smul,
        htwo.trans heq, neg_add_cancel]
  refine ⟨hB, hD, ?_⟩
  have hd : D = y - W.toAffine.negY x y := by unfold D Affine.negY; ring
  unfold m
  rw [Affine.slope_of_Y_ne rfl hy, ← hd, div_mul_cancel₀ _ hD]

theorem normal (K : Type) [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve K) (l : ℕ) (hl : l = 5 ∨ l = 7)
    (P : W.toAffine.Point) (hne : P ≠ 0) (ht : l • P = 0) :
    ∃ (C : VariableChange K) (b c : K), b ≠ 0 ∧
      C • W = ⟨1 - c, -b, -b, 0, 0⟩ ∧
      ∃ h : (C • W).toAffine.Nonsingular 0 0, l • Affine.Point.some _ _ h = 0 := by
  letI : Fact l.Prime := ⟨by rcases hl with rfl | rfl <;> decide⟩
  have ho : addOrderOf P = l := addOrderOf_eq_prime ht hne
  have small (n : ℕ) (hn : 0 < n) (hnl : n < l) : n • P ≠ 0 := by
    intro he
    have hd : addOrderOf P ∣ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
    rw [ho] at hd
    exact hnl.not_ge (Nat.le_of_dvd hn hd)
  have h₂ := small 2 (by decide) (by omega)
  have h₃ := small 3 (by decide) (by omega)
  cases P with
  | zero => exact (hne rfl).elim
  | some x y h =>
    let m := W.toAffine.slope x x y y
    let B := W.a₂ - m * W.a₁ + 3 * x - m ^ 2
    let D := W.a₃ + x * W.a₁ + 2 * y
    obtain ⟨hB, hD, hm⟩ : B ≠ 0 ∧ D ≠ 0 ∧
        m * D = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y :=
      tangent_data W h h₂ h₃
    let u := Units.mk0 (D / B) (div_ne_zero hD hB)
    let C : VariableChange K := ⟨u, x, m, y⟩
    have hu : (u : K) * B = D := div_mul_cancel₀ _ hB
    have ha₂ : (C • W).a₂ ≠ 0 := mul_ne_zero (pow_ne_zero 2 u⁻¹.ne_zero) hB
    have ha₃ : (C • W).a₃ = (C • W).a₂ := by
      change (↑u⁻¹ : K) ^ 3 * D = (↑u⁻¹ : K) ^ 2 * B
      rw [← hu]
      linear_combination (↑u⁻¹ : K) ^ 2 * B * u.inv_mul
    have ha₄ : (C • W).a₄ = 0 := by
      rw [variableChange_a₄]
      refine mul_eq_zero.mpr (Or.inr ?_)
      dsimp only [C]
      unfold D at hm
      linear_combination -hm
    have ha₆ : (C • W).a₆ = 0 := by
      rw [variableChange_a₆]
      refine mul_eq_zero.mpr (Or.inr ?_)
      dsimp only [C]
      have he := (Affine.equation_iff ..).mp h.1
      linear_combination -he
    refine ⟨C, -(C • W).a₂, 1 - (C • W).a₁, neg_ne_zero.mpr ha₂, ?_,
      transport_origin C W h rfl rfl l ht⟩
    ext <;> simp only [sub_sub_cancel, neg_neg, ha₃, ha₄, ha₆]

end
end TateNormal

open WeierstrassCurve

namespace TateOrder

private lemma add_coordinates {K : Type} [Field K] [DecidableEq K]
    {E : WeierstrassCurve.Affine K} {x₁ y₁ x₂ y₂ X Y : K}
    (h₁ : E.Nonsingular x₁ y₁) (h₂ : E.Nonsingular x₂ y₂) (m : K)
    (hn : ¬(x₁ = x₂ ∧ y₁ = E.negY x₂ y₂)) (hs : E.slope x₁ x₂ y₁ y₂ = m)
    (hx : E.addX x₁ x₂ m = X) (hy : E.addY x₁ x₂ y₁ m = Y) :
    ∃ h : E.Nonsingular X Y,
      Affine.Point.some _ _ h₁ + Affine.Point.some _ _ h₂ = Affine.Point.some _ _ h := by
  subst X
  subst Y
  subst m
  exact ⟨Affine.nonsingular_add h₁ h₂ hn, Affine.Point.add_some hn⟩

/-- The order of the marked point determines the parameters in Tate normal form. -/
theorem parameter (K : Type) [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve K) (b c : K) (hb : b ≠ 0) (he : W = ⟨1-c, -b, -b, 0, 0⟩)
    (l : ℕ) (hl : l = 5 ∨ l = 7) (h : W.toAffine.Nonsingular 0 0)
    (ht : l • Affine.Point.some _ _ h = 0) :
    ∃ t : K, W = if l = 5 then (⟨1-t, -t, -t, 0, 0⟩ : WeierstrassCurve K)
      else ⟨1-(t^2-t), -(t^3-t^2), -(t^3-t^2), 0, 0⟩ := by
  let P := Affine.Point.some _ _ h
  change l • P = 0 at ht
  have two : ∃ h₂ : W.toAffine.Nonsingular b (b*c), (2 : ℕ) • P = Affine.Point.some _ _ h₂ := by
    have hy : (0 : K) ≠ W.toAffine.negY 0 0 := by
      simpa [Affine.negY, toAffine, he] using hb.symm
    rw [two_smul]
    refine add_coordinates h h 0 (fun u => hy u.2) ?_ ?_ ?_
    · rw [Affine.slope_of_Y_ne rfl hy]
      simp [toAffine, he]
    · simp [Affine.addX, toAffine, he]
    · simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, toAffine, he]
      ring
  obtain ⟨h₂, e₂⟩ := two
  have three : ∃ h₃ : W.toAffine.Nonsingular c (b-c), (3 : ℕ) • P = Affine.Point.some _ _ h₃ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_smul, one_smul, e₂]
    refine add_coordinates h₂ h c (fun u => hb u.1) ?_ ?_ ?_
    · rw [Affine.slope_of_X_ne hb, sub_zero, sub_zero]
      field_simp [hb] <;> ring
    · simp only [Affine.addX, toAffine, he]
      ring
    · simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, toAffine, he]
      ring
  obtain ⟨h₃, e₃⟩ := three
  rcases hl with rfl | rfl
  · rw [show (5 : ℕ) = 2 + 3 from rfl, add_smul, e₂, e₃] at ht
    have e := eq_neg_of_add_eq_zero_left ht
    rw [Affine.Point.neg_some, Affine.Point.some.injEq] at e
    exact ⟨b, by rw [if_pos rfl, he, e.1]⟩
  · rw [show (7 : ℕ) = 3 + 1 + 3 from rfl, add_smul, add_smul, one_smul, e₃] at ht
    have e := eq_neg_of_add_eq_zero_left ht
    change Affine.Point.some _ _ h₃ + Affine.Point.some _ _ h = -Affine.Point.some _ _ h₃ at e
    have hc : c ≠ 0 := by
      intro hc
      have hy : b - c = W.toAffine.negY 0 0 := by simp [Affine.negY, toAffine, he, hc]
      rw [Affine.Point.add_of_Y_eq hc hy] at e
      exact (neg_ne_zero.mpr (Affine.Point.some_ne_zero h₃)) e.symm
    have hn : ¬(c = 0 ∧ b - c = W.toAffine.negY 0 0) := fun u => hc u.1
    rw [Affine.Point.add_some hn, Affine.Point.neg_some, Affine.Point.some.injEq] at e
    have eq := e.1
    let t := b / c
    have ht' : t * c = b := div_mul_cancel₀ _ hc
    have hs : (b-c) / c = t - 1 := by rw [sub_div, div_self hc]
    rw [Affine.slope_of_X_ne hc, sub_zero, sub_zero, hs] at eq
    simp only [Affine.addX, toAffine, he] at eq
    have ec : t^2 - t = c := by linear_combination eq + ht'
    have eb : t^3 - t^2 = b := by linear_combination t * ec + ht'
    exact ⟨t, by rw [if_neg (by decide : (7 : ℕ) ≠ 5), ec, eb, he]⟩

end TateOrder

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro K _ _ _ W l hl P hP ht
  obtain ⟨C,b,c,hb,he,h,ho⟩ := TateNormal.normal K W l hl P hP ht
  obtain ⟨t,ht'⟩ := TateOrder.parameter K (C • W) b c hb he l hl h ho
  exact ⟨C,t,ht'⟩
