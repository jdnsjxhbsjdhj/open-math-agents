import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1_H3_R1
import Mathlib

-- Credit: @ordinarybob

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1_H3_R1_H1

open EllipticCurveRank WeierstrassCurve

private lemma two_smul_some_eq_zero_iff {W : Affine ℚ}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {x y : ℚ} (h : W.Nonsingular x y) :
    (2 : ℕ) • (Affine.Point.some x y h) = 0 ↔ y = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq]
  simp only [Affine.negY, ha₁, ha₃, zero_mul, sub_zero, true_and]
  constructor
  · intro hy; linarith
  · intro hy; linarith

private lemma twist_two_torsion_card (E : RatEllipticCurve) (a : ℤ) (ha : a ≠ 0) :
    Nat.card (nsmulAddMonoidHom (α := (E.quadraticTwist a).Point) 2).ker =
      Nat.card (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker := by
  haveI : (E.quadraticTwist a).IsElliptic := E.isElliptic_quadraticTwist ha
  have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hEq_fwd : ∀ {x : ℚ}, (E.quadraticTwist a).Nonsingular x 0 →
      E.toWeierstrass.Nonsingular (x / (a : ℚ)) 0 := by
    intro x hx
    rw [← Affine.equation_iff_nonsingular] at hx ⊢
    rw [Affine.equation_iff] at hx ⊢
    simp only [RatEllipticCurve.quadraticTwist, RatEllipticCurve.toWeierstrass] at hx ⊢
    have hmul : (a : ℚ) ^ 3 * ((x / (a : ℚ)) ^ 3 + (E.A : ℚ) * (x / (a : ℚ)) + (E.B : ℚ)) =
        x ^ 3 + (a : ℚ) ^ 2 * (E.A : ℚ) * x + (a : ℚ) ^ 3 * (E.B : ℚ) := by
      field_simp
    have h0 : (a : ℚ) ^ 3 * ((x / (a : ℚ)) ^ 3 + (E.A : ℚ) * (x / (a : ℚ)) + (E.B : ℚ)) = 0 := by
      rw [hmul]; linarith
    have h1 : (x / (a : ℚ)) ^ 3 + (E.A : ℚ) * (x / (a : ℚ)) + (E.B : ℚ) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 3 haq)
    linarith
  have hEq_bwd : ∀ {x : ℚ}, E.toWeierstrass.Nonsingular x 0 →
      (E.quadraticTwist a).Nonsingular ((a : ℚ) * x) 0 := by
    intro x hx
    rw [← Affine.equation_iff_nonsingular] at hx ⊢
    rw [Affine.equation_iff] at hx ⊢
    simp only [RatEllipticCurve.quadraticTwist, RatEllipticCurve.toWeierstrass] at hx ⊢
    have h1 : x ^ 3 + (E.A : ℚ) * x + (E.B : ℚ) = 0 := by linarith
    have h2 : ((a : ℚ) * x) ^ 3 + (a : ℚ) ^ 2 * (E.A : ℚ) * ((a : ℚ) * x) +
        (a : ℚ) ^ 3 * (E.B : ℚ) = (a : ℚ) ^ 3 * (x ^ 3 + (E.A : ℚ) * x + (E.B : ℚ)) := by ring
    rw [h1, mul_zero] at h2
    linarith
  let e : (nsmulAddMonoidHom (α := (E.quadraticTwist a).Point) 2).ker ≃
      (nsmulAddMonoidHom (α := E.toWeierstrass.Point) 2).ker :=
    { toFun := fun P ↦ match P with
        | ⟨.zero, _⟩ => ⟨.zero, by change (2 : ℕ) • (0 : E.toWeierstrass.Point) = 0; simp⟩
        | ⟨.some x y h, h2⟩ =>
          have hy : y = 0 := (two_smul_some_eq_zero_iff rfl rfl h).mp h2
          ⟨.some (x / (a : ℚ)) 0 (hEq_fwd (hy ▸ h)),
            (two_smul_some_eq_zero_iff rfl rfl _).mpr rfl⟩
      invFun := fun P ↦ match P with
        | ⟨.zero, _⟩ => ⟨.zero, by change (2 : ℕ) • (0 : (E.quadraticTwist a).Point) = 0; simp⟩
        | ⟨.some x y h, h2⟩ =>
          have hy : y = 0 := (two_smul_some_eq_zero_iff rfl rfl h).mp h2
          ⟨.some ((a : ℚ) * x) 0 (hEq_bwd (hy ▸ h)),
            (two_smul_some_eq_zero_iff rfl rfl _).mpr rfl⟩
      left_inv := fun P ↦ by
        rcases P with ⟨_ | ⟨x, y, h⟩, h2⟩
        · rfl
        · have hy : y = 0 := (two_smul_some_eq_zero_iff rfl rfl h).mp h2
          apply Subtype.ext
          simp only [Affine.Point.some.injEq]
          exact ⟨mul_div_cancel₀ x haq, hy.symm⟩
      right_inv := fun P ↦ by
        rcases P with ⟨_ | ⟨x, y, h⟩, h2⟩
        · rfl
        · have hy : y = 0 := (two_smul_some_eq_zero_iff rfl rfl h).mp h2
          apply Subtype.ext
          simp only [Affine.Point.some.injEq]
          exact ⟨mul_div_cancel_left₀ x haq, hy.symm⟩ }
  exact Nat.card_congr e

end OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1_H3_R1.H1 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1_H3_R1_H1.twist_two_torsion_card
