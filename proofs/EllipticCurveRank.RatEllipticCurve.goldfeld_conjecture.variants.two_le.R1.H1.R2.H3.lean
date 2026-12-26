import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-! Proof of square-class invariance of the 16-descent quotient cardinality
`|8 * (E^d(Q) / 16 E^d(Q))|` under positive square scaling `a |-> b^2 * a`. -/

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H3

open WeierstrassCurve WeierstrassCurve.Affine

private def shortCurve (A B : ℚ) : Affine ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := A, a₆ := B }

private lemma nonsingular_scale {A B u x y : ℚ} (hu : u ≠ 0) :
    (shortCurve (u ^ 4 * A) (u ^ 6 * B)).Nonsingular (u ^ 2 * x) (u ^ 3 * y) ↔
      (shortCurve A B).Nonsingular x y := by
  simp only [nonsingular_iff', equation_iff, shortCurve, zero_mul, mul_zero,
    add_zero, zero_sub]
  have heq : (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + u ^ 4 * A * (u ^ 2 * x) + u ^ 6 * B ↔
      y ^ 2 = x ^ 3 + A * x + B := by
    calc
      _ ↔ u ^ 6 * y ^ 2 = u ^ 6 * (x ^ 3 + A * x + B) := by ring_nf
      _ ↔ _ := mul_right_inj' (pow_ne_zero 6 hu)
  rw [heq]
  have hx : -(3 * (u ^ 2 * x) ^ 2 + u ^ 4 * A) = u ^ 4 * (-(3 * x ^ 2 + A)) := by ring
  have hy : 2 * (u ^ 3 * y) = u ^ 3 * (2 * y) := by ring
  rw [hx, hy]
  simp [pow_ne_zero _ hu]

private lemma slope_scale {A B u : ℚ} (hu : u ≠ 0) (x₁ x₂ y₁ y₂ : ℚ) :
    (shortCurve (u ^ 4 * A) (u ^ 6 * B)).slope (u ^ 2 * x₁) (u ^ 2 * x₂)
        (u ^ 3 * y₁) (u ^ 3 * y₂) =
      u * (shortCurve A B).slope x₁ x₂ y₁ y₂ := by
  simp only [Affine.slope, negY, shortCurve, zero_mul, mul_zero, add_zero, sub_zero]
  have hy : u ^ 3 * y₁ = -(u ^ 3 * y₂) ↔ y₁ = -y₂ := by
    rw [← mul_neg, mul_right_inj' (pow_ne_zero 3 hu)]
  simp only [mul_right_inj' (pow_ne_zero 2 hu), hy]
  split_ifs
  · simp
  · calc
      _ = (u ^ 3 * (u * (3 * x₁ ^ 2 + A))) / (u ^ 3 * (y₁ - -y₁)) := by
        congr 1 <;> ring
      _ = _ := by rw [mul_div_mul_left _ _ (pow_ne_zero 3 hu), mul_div_assoc]
  · calc
      _ = (u ^ 2 * (u * (y₁ - y₂))) / (u ^ 2 * (x₁ - x₂)) := by
        congr 1 <;> ring
      _ = _ := by rw [mul_div_mul_left _ _ (pow_ne_zero 2 hu), mul_div_assoc]

private def scaleMap (A B u : ℚ) (hu : u ≠ 0) :
    (shortCurve A B).Point → (shortCurve (u ^ 4 * A) (u ^ 6 * B)).Point
  | .zero => .zero
  | .some x y h => .some (u ^ 2 * x) (u ^ 3 * y) ((nonsingular_scale hu).mpr h)

private lemma scaleMap_add (A B u : ℚ) (hu : u ≠ 0)
    (P Q : (shortCurve A B).Point) :
    scaleMap A B u hu (P + Q) = scaleMap A B u hu P + scaleMap A B u hu Q := by
  cases P with
  | zero => rfl
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      have hvert :
          (u ^ 2 * x₁ = u ^ 2 * x₂ ∧
            u ^ 3 * y₁ = (shortCurve (u ^ 4 * A) (u ^ 6 * B)).negY (u ^ 2 * x₂) (u ^ 3 * y₂)) ↔
          (x₁ = x₂ ∧ y₁ = (shortCurve A B).negY x₂ y₂) := by
        simp only [negY, shortCurve, zero_mul, sub_zero, ← mul_neg,
          mul_right_inj' (pow_ne_zero 2 hu), mul_right_inj' (pow_ne_zero 3 hu)]
      by_cases hxy : x₁ = x₂ ∧ y₁ = (shortCurve A B).negY x₂ y₂
      · rw [Point.add_of_Y_eq hxy.1 hxy.2]
        change 0 = Point.some _ _ _ + Point.some _ _ _
        rw [Point.add_of_Y_eq (hvert.mpr hxy).1 (hvert.mpr hxy).2]
      · have hxy' := mt hvert.mp hxy
        rw [Point.add_some hxy]
        change Point.some _ _ _ = Point.some _ _ _ + Point.some _ _ _
        rw [Point.add_some hxy']
        simp only [Point.some.injEq]
        constructor
        · rw [slope_scale hu]
          simp only [addX, shortCurve]
          ring
        · rw [slope_scale hu]
          simp only [addY, negY, negAddY, addX, shortCurve]
          ring

private lemma scaleMap_bijective (A B u : ℚ) (hu : u ≠ 0) :
    Function.Bijective (scaleMap A B u hu) := by
  constructor
  · intro P Q he
    cases P with
    | zero => cases Q <;> cases he; rfl
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => cases he
      | some x₂ y₂ h₂ =>
        have hh := Point.some.inj he
        simp only [Point.some.injEq]
        exact ⟨(mul_right_inj' (pow_ne_zero 2 hu)).mp hh.1,
          (mul_right_inj' (pow_ne_zero 3 hu)).mp hh.2⟩
  · intro Q
    cases Q with
    | zero => exact ⟨.zero, rfl⟩
    | some x y h =>
      have hx : u ^ 2 * (x / u ^ 2) = x := by field_simp
      have hy : u ^ 3 * (y / u ^ 3) = y := by field_simp
      have hn : (shortCurve A B).Nonsingular (x / u ^ 2) (y / u ^ 3) :=
        (nonsingular_scale hu).mp (by simpa only [hx, hy] using h)
      refine ⟨.some _ _ hn, ?_⟩
      simpa only [scaleMap, Point.some.injEq] using And.intro hx hy

private noncomputable def scaleEquiv (A B u : ℚ) (hu : u ≠ 0) :
    (shortCurve A B).Point ≃+ (shortCurve (u ^ 4 * A) (u ^ 6 * B)).Point :=
  AddEquiv.ofBijective
    ({ toFun := scaleMap A B u hu, map_zero' := rfl, map_add' := scaleMap_add A B u hu } :
      (shortCurve A B).Point →+ (shortCurve (u ^ 4 * A) (u ^ 6 * B)).Point)
    (scaleMap_bijective A B u hu)

private theorem descCard_congr {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    (e : M₁ ≃+ M₂) :
    (let Q := M₁ ⧸ LinearMap.range ((16 : ℤ) • (LinearMap.id : M₁ →ₗ[ℤ] M₁))
     Nat.card (LinearMap.range ((8 : ℤ) • (LinearMap.id : Q →ₗ[ℤ] Q)))) =
    (let Q := M₂ ⧸ LinearMap.range ((16 : ℤ) • (LinearMap.id : M₂ →ₗ[ℤ] M₂))
     Nat.card (LinearMap.range ((8 : ℤ) • (LinearMap.id : Q →ₗ[ℤ] Q)))) := by
  let f : M₁ ≃ₗ[ℤ] M₂ := e.toIntLinearEquiv
  let R₁ : Submodule ℤ M₁ := LinearMap.range ((16 : ℤ) • (LinearMap.id : M₁ →ₗ[ℤ] M₁))
  let R₂ : Submodule ℤ M₂ := LinearMap.range ((16 : ℤ) • (LinearMap.id : M₂ →ₗ[ℤ] M₂))
  have hmap : R₁.map (f : M₁ →ₗ[ℤ] M₂) = R₂ := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      exact ⟨f z, by simp⟩
    · rintro ⟨z, rfl⟩
      refine ⟨((16 : ℤ) • (LinearMap.id : M₁ →ₗ[ℤ] M₁)) (f.symm z), ⟨f.symm z, rfl⟩, ?_⟩
      change f ((16 : ℤ) • f.symm z) = (16 : ℤ) • z
      rw [map_zsmul, LinearEquiv.apply_symm_apply]
  let fQ : (M₁ ⧸ R₁) ≃ₗ[ℤ] (M₂ ⧸ R₂) := Submodule.Quotient.equiv R₁ R₂ f hmap
  let S₁ : Submodule ℤ (M₁ ⧸ R₁) := LinearMap.range ((8 : ℤ) • (LinearMap.id : (M₁ ⧸ R₁) →ₗ[ℤ] (M₁ ⧸ R₁)))
  let S₂ : Submodule ℤ (M₂ ⧸ R₂) := LinearMap.range ((8 : ℤ) • (LinearMap.id : (M₂ ⧸ R₂) →ₗ[ℤ] (M₂ ⧸ R₂)))
  let eqv : S₁ ≃ S₂ :=
    { toFun := fun x ↦ ⟨fQ x.1, by
        rcases x.2 with ⟨q, hq⟩
        exact ⟨fQ q, by simp [← hq]⟩⟩
      invFun := fun y ↦ ⟨fQ.symm y.1, by
        rcases y.2 with ⟨q, hq⟩
        exact ⟨fQ.symm q, by simp [← hq]⟩⟩
      left_inv := fun x ↦ Subtype.ext (fQ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (fQ.apply_symm_apply y.1) }
  exact Nat.card_congr eqv

private lemma twist_eq_short (E : EllipticCurveRank.RatEllipticCurve) (a : ℕ) :
    E.quadraticTwist (a : ℤ) = shortCurve ((a : ℚ) ^ 2 * E.A) ((a : ℚ) ^ 3 * E.B) := by
  ext <;> simp [EllipticCurveRank.RatEllipticCurve.quadraticTwist, shortCurve]

private lemma twist_sq_eq_short (E : EllipticCurveRank.RatEllipticCurve) (a b : ℕ) :
    E.quadraticTwist ((b ^ 2 * a : ℕ) : ℤ) =
      shortCurve ((b : ℚ) ^ 4 * ((a : ℚ) ^ 2 * E.A)) ((b : ℚ) ^ 6 * ((a : ℚ) ^ 3 * E.B)) := by
  ext <;> simp [EllipticCurveRank.RatEllipticCurve.quadraticTwist, shortCurve] <;> ring

end OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H3

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2.H3 := by
  intro E a b _ha hb
  have hu : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  rw [OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H3.twist_sq_eq_short,
    OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H3.twist_eq_short]
  exact OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H3.descCard_congr
    (OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H3.scaleEquiv
      ((a : ℚ) ^ 2 * E.A) ((a : ℚ) ^ 3 * E.B) (b : ℚ) hu).symm
