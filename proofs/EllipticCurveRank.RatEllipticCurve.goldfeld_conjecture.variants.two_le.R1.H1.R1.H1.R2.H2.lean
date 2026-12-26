import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Rational 2-torsion is invariant under nonzero quadratic twists.
On a short Weierstrass curve `y² = x³ + A x + B` over `ℚ`, the 2-torsion points are `0`
and the affine points `(x, 0)` with `x³ + A x + B = 0` and `3 x² + A ≠ 0`.
Scaling `(x, 0) ↦ (a * x, 0)` gives an additive group isomorphism between the 2-torsion
subgroups of `E` and its quadratic twist `E^a` for every nonzero integer `a`.
-/

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H2

open WeierstrassCurve WeierstrassCurve.Affine

def sw (A B : ℚ) : Affine ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := A, a₆ := B }

private lemma mem_ker_two_some {A B x y : ℚ} (h : (sw A B).Nonsingular x y) :
    Point.some x y h ∈ (nsmulAddMonoidHom 2 : (sw A B).Point →+ (sw A B).Point).ker ↔ y = 0 := by
  change (2 : ℕ) • Point.some x y h = 0 ↔ y = 0
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
  simp only [negY, sw, zero_mul, sub_zero, true_and]
  constructor <;> intro hy <;> linarith

private lemma nonsingular_scale_zero {A B a x : ℚ} (ha : a ≠ 0) :
    (sw (a ^ 2 * A) (a ^ 3 * B)).Nonsingular (a * x) 0 ↔ (sw A B).Nonsingular x 0 := by
  simp only [nonsingular_iff', equation_iff, sw, zero_mul, mul_zero, add_zero, zero_sub]
  have heq : (0 : ℚ) ^ 2 = (a * x) ^ 3 + a ^ 2 * A * (a * x) + a ^ 3 * B ↔
      (0 : ℚ) ^ 2 = x ^ 3 + A * x + B := by
    have h1 : (a * x) ^ 3 + a ^ 2 * A * (a * x) + a ^ 3 * B = a ^ 3 * (x ^ 3 + A * x + B) := by ring
    rw [h1]
    simp [pow_ne_zero 3 ha, eq_comm]
  have hdx : -(3 * (a * x) ^ 2 + a ^ 2 * A) = a ^ 2 * (-(3 * x ^ 2 + A)) := by ring
  rw [heq, hdx]
  simp [pow_ne_zero 2 ha]

private def mapTwoTors (A B a : ℚ) (ha : a ≠ 0) :
    (nsmulAddMonoidHom 2 : (sw A B).Point →+ (sw A B).Point).ker →
    (nsmulAddMonoidHom 2 : (sw (a ^ 2 * A) (a ^ 3 * B)).Point →+ _).ker
  | ⟨.zero, _⟩ => ⟨0, zero_mem _⟩
  | ⟨.some x y h, h2⟩ =>
    let hy : y = 0 := (mem_ker_two_some h).mp h2
    let h0 : (sw A B).Nonsingular x 0 := hy ▸ h
    ⟨.some (a * x) 0 ((nonsingular_scale_zero ha).mpr h0), (mem_ker_two_some _).mpr rfl⟩

private lemma mapTwoTors_eq_some {A B a x y : ℚ} (ha : a ≠ 0)
    (P : (nsmulAddMonoidHom 2 : (sw A B).Point →+ (sw A B).Point).ker)
    (h : (sw A B).Nonsingular x y) (hP : P.1 = Point.some x y h) :
    ∃ h', (mapTwoTors A B a ha P).1 = Point.some (a * x) 0 h' := by
  rcases P with ⟨Q, hQ⟩
  dsimp at hP
  subst hP
  exact ⟨_, rfl⟩

private lemma mapTwoTors_add (A B a : ℚ) (ha : a ≠ 0)
    (P Q : (nsmulAddMonoidHom 2 : (sw A B).Point →+ (sw A B).Point).ker) :
    mapTwoTors A B a ha (P + Q) = mapTwoTors A B a ha P + mapTwoTors A B a ha Q := by
  rcases P with ⟨P, hP⟩
  rcases Q with ⟨Q, hQ⟩
  cases P with
  | zero =>
    apply Subtype.ext
    change (mapTwoTors A B a ha ⟨0 + Q, _⟩).1 = 0 + (mapTwoTors A B a ha ⟨Q, hQ⟩).1
    simp
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      apply Subtype.ext
      change (mapTwoTors A B a ha ⟨Point.some x₁ y₁ h₁ + 0, _⟩).1 =
        (mapTwoTors A B a ha ⟨Point.some x₁ y₁ h₁, hP⟩).1 + 0
      simp
    | some x₂ y₂ h₂ =>
      have hy₁ : y₁ = 0 := (mem_ker_two_some h₁).mp hP
      have hy₂ : y₂ = 0 := (mem_ker_two_some h₂).mp hQ
      subst hy₁
      subst hy₂
      apply Subtype.ext
      by_cases hx : x₁ = x₂
      · subst hx
        have hsum1 : Point.some x₁ 0 h₁ + Point.some x₁ 0 h₂ = 0 := by
          apply Point.add_of_Y_eq rfl
          simp [negY, sw]
        have hsum2 :
            Point.some (a * x₁) 0 ((nonsingular_scale_zero ha).mpr h₁) +
              Point.some (a * x₁) 0 ((nonsingular_scale_zero ha).mpr h₂) = 0 := by
          apply Point.add_of_Y_eq rfl
          simp [negY, sw]
        change (mapTwoTors A B a ha ⟨Point.some x₁ 0 h₁ + Point.some x₁ 0 h₂, _⟩).1 =
          Point.some (a * x₁) 0 ((nonsingular_scale_zero ha).mpr h₁) +
            Point.some (a * x₁) 0 ((nonsingular_scale_zero ha).mpr h₂)
        rw [hsum2]
        have heq : (⟨Point.some x₁ 0 h₁ + Point.some x₁ 0 h₂, add_mem hP hQ⟩ :
            (nsmulAddMonoidHom 2 : (sw A B).Point →+ _).ker) = ⟨0, zero_mem _⟩ :=
          Subtype.ext hsum1
        rw [heq]
        rfl
      · have hne1 : ¬(x₁ = x₂ ∧ (0 : ℚ) = (sw A B).negY x₂ 0) := fun h ↦ hx h.1
        have hax : a * x₁ ≠ a * x₂ := fun h ↦ hx (mul_left_cancel₀ ha h)
        have hne2 : ¬(a * x₁ = a * x₂ ∧ (0 : ℚ) = (sw (a ^ 2 * A) (a ^ 3 * B)).negY (a * x₂) 0) :=
          fun h ↦ hax h.1
        have hadd1 := Point.add_some (W := sw A B) hne1 (h₁ := h₁) (h₂ := h₂)
        have hadd2 := Point.add_some (W := sw (a ^ 2 * A) (a ^ 3 * B)) hne2
          (h₁ := (nonsingular_scale_zero ha).mpr h₁) (h₂ := (nonsingular_scale_zero ha).mpr h₂)
        have hsl1 : (sw A B).slope x₁ x₂ 0 0 = 0 := by
          simp [Affine.slope, hx]
        have hsl2 : (sw (a ^ 2 * A) (a ^ 3 * B)).slope (a * x₁) (a * x₂) 0 0 = 0 := by
          simp [Affine.slope, hax]
        have hx3_1 : (sw A B).addX x₁ x₂ ((sw A B).slope x₁ x₂ 0 0) = -(x₁ + x₂) := by
          rw [addX, hsl1]; simp [sw]; ring
        have hx3_2 : (sw (a ^ 2 * A) (a ^ 3 * B)).addX (a * x₁) (a * x₂)
            ((sw (a ^ 2 * A) (a ^ 3 * B)).slope (a * x₁) (a * x₂) 0 0) = a * -(x₁ + x₂) := by
          rw [addX, hsl2]; simp [sw]; ring
        have hy3_2 : (sw (a ^ 2 * A) (a ^ 3 * B)).addY (a * x₁) (a * x₂) 0
            ((sw (a ^ 2 * A) (a ^ 3 * B)).slope (a * x₁) (a * x₂) 0 0) = 0 := by
          rw [addY, negY, negAddY, hsl2]; simp [sw]
        obtain ⟨h', hsum_val⟩ := mapTwoTors_eq_some ha
          ⟨Point.some x₁ 0 h₁ + Point.some x₂ 0 h₂, add_mem hP hQ⟩ _ hadd1
        change (mapTwoTors A B a ha ⟨Point.some x₁ 0 h₁ + Point.some x₂ 0 h₂, add_mem hP hQ⟩).1 =
          Point.some (a * x₁) 0 ((nonsingular_scale_zero ha).mpr h₁) +
            Point.some (a * x₂) 0 ((nonsingular_scale_zero ha).mpr h₂)
        rw [hsum_val, hadd2]
        simp only [Point.some.injEq]
        exact ⟨by rw [hx3_1, hx3_2], hy3_2.symm⟩

private lemma mapTwoTors_bijective (A B a : ℚ) (ha : a ≠ 0) :
    Function.Bijective (mapTwoTors A B a ha) := by
  constructor
  · rintro ⟨P, hP⟩ ⟨Q, hQ⟩ h
    apply Subtype.ext
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x₂ y₂ h₂ =>
        have := congrArg Subtype.val h
        simp [mapTwoTors] at this
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        have := congrArg Subtype.val h
        simp [mapTwoTors] at this
      | some x₂ y₂ h₂ =>
        have hy₁ : y₁ = 0 := (mem_ker_two_some h₁).mp hP
        have hy₂ : y₂ = 0 := (mem_ker_two_some h₂).mp hQ
        subst hy₁
        subst hy₂
        have hval := congrArg Subtype.val h
        simp only [mapTwoTors, Point.some.injEq] at hval
        simp only [Point.some.injEq]
        exact ⟨mul_left_cancel₀ ha hval.1, trivial⟩
  · rintro ⟨Q, hQ⟩
    cases Q with
    | zero => exact ⟨⟨0, zero_mem _⟩, rfl⟩
    | some x y h =>
      have hy : y = 0 := (mem_ker_two_some h).mp hQ
      subst hy
      have hx : a * (x / a) = x := mul_div_cancel₀ x ha
      have hns : (sw A B).Nonsingular (x / a) 0 :=
        (nonsingular_scale_zero ha).mp (by simpa only [hx] using h)
      refine ⟨⟨.some (x / a) 0 hns, (mem_ker_two_some hns).mpr rfl⟩, ?_⟩
      apply Subtype.ext
      simp only [mapTwoTors, Point.some.injEq]
      exact ⟨hx, trivial⟩

noncomputable def twoTorsEquiv (A B a : ℚ) (ha : a ≠ 0) :
    (nsmulAddMonoidHom 2 : (sw A B).Point →+ (sw A B).Point).ker ≃+
      (nsmulAddMonoidHom 2 : (sw (a ^ 2 * A) (a ^ 3 * B)).Point →+ _).ker :=
  AddEquiv.ofBijective
    ({ toFun := mapTwoTors A B a ha
       map_zero' := rfl
       map_add' := mapTwoTors_add A B a ha } :
      (nsmulAddMonoidHom 2 : (sw A B).Point →+ (sw A B).Point).ker →+
        (nsmulAddMonoidHom 2 : (sw (a ^ 2 * A) (a ^ 3 * B)).Point →+ _).ker)
    (mapTwoTors_bijective A B a ha)

end OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H2

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2.H2 := by
  intro E a ha
  have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have h1 : E.quadraticTwist a =
      OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H2.sw
        ((a : ℚ) ^ 2 * (E.A : ℚ)) ((a : ℚ) ^ 3 * (E.B : ℚ)) := by
    ext <;> simp [EllipticCurveRank.RatEllipticCurve.quadraticTwist,
      OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H2.sw]
  have h2 : E.toWeierstrass =
      OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H2.sw
        (E.A : ℚ) (E.B : ℚ) := rfl
  rw [h1, h2]
  exact Nonempty.intro
    (OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H2.twoTorsEquiv
      (E.A : ℚ) (E.B : ℚ) (a : ℚ) haq).symm
