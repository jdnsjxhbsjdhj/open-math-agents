import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! The quartic for the doubling map supplies a geometric half of every point. -/

open WeierstrassCurve Polynomial
open scoped Classical

private theorem double_surjective_short
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (W : Affine K) [W.IsElliptic]
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    Function.Surjective (nsmulAddMonoidHom (α := W.Point) 2) := by
  let A := W.a₄
  let B := W.a₆
  have onCurve (x y : K) : W.Equation x y ↔ y ^ 2 = x ^ 3 + A * x + B := by
    rw [Affine.equation_iff]
    simp [h1, h2, h3, A, B]
  rintro (_ | ⟨u, v, huv⟩)
  · exact ⟨0, map_zero _⟩
  · let f : K[X] := X ^ 4 - C (4 * u) * X ^ 3 - C (2 * A) * X ^ 2 -
        C (8 * B + 4 * u * A) * X + C (A ^ 2 - 4 * u * B)
    have hfdeg : f.natDegree = 4 := by
      dsimp [f]
      compute_degree!
    have hf : f.degree ≠ 0 := ne_of_gt (natDegree_pos_iff_degree_pos.mp (by omega))
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f hf
    have hquart : x ^ 4 - 4 * u * x ^ 3 - 2 * A * x ^ 2 -
        (8 * B + 4 * u * A) * x + (A ^ 2 - 4 * u * B) = 0 := by
      simpa [IsRoot.def, f] using hx
    have hsq : (3 * x ^ 2 + A) ^ 2 = 4 * (x ^ 3 + A * x + B) * (u + 2 * x) := by
      linear_combination hquart
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + A * x + B) (by decide +kernel : 0 < 2)
    have he : W.Nonsingular x y := Affine.equation_iff_nonsingular.mp ((onCurve x y).mpr hy)
    have hy0 : y ≠ 0 := by
      intro hy0
      have hzero : x ^ 3 + A * x + B = 0 := by simpa [hy0] using hy.symm
      have hder : 3 * x ^ 2 + A = 0 := by
        apply sq_eq_zero_iff.mp
        simpa [hzero] using hsq
      have hns := (Affine.nonsingular_iff (W := W) x y).mp he
      simpa [hy0, h1, h2, h3, show 3 * x ^ 2 + W.a₄ = 0 from hder] using hns.2
    have hneg : y ≠ W.negY x y := by
      simp only [Affine.negY, h1, h3, zero_mul, sub_zero]
      intro hyneg
      apply hy0
      linear_combination (1 / 2 : K) * hyneg
    let l := W.slope x x y y
    let x' := W.addX x x l
    let y' := W.addY x x y l
    have hpoint : W.Nonsingular x' y' := Affine.nonsingular_add he he (fun h ↦ hneg h.2)
    let P := Affine.Point.some x y he
    have hdouble : (2 : ℕ) • P = Affine.Point.some x' y' hpoint := by
      rw [two_nsmul]
      exact Affine.Point.add_self_of_Y_ne hneg
    have hX : x' = u := by
      simp only [x', l, Affine.addX, Affine.slope_of_Y_ne rfl hneg, Affine.negY,
        h1, h2, h3, zero_mul, mul_zero, sub_zero, add_zero]
      change ((3 * x ^ 2 + A) / (y - -y)) ^ 2 - x - x = u
      have hden : y - -y ≠ 0 := sub_ne_zero.mpr (by simpa [Affine.negY, h1, h3] using hneg)
      field_simp [hden]
      rw [← hy] at hsq
      linear_combination hsq
    have hY : y' = v ∨ y' = -v := by
      have hh := (onCurve _ _).mp hpoint.1
      rw [hX, ← (onCurve _ _).mp huv.1] at hh
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hh
    rcases hY with hp | hn
    · refine ⟨P, ?_⟩
      change (2 : ℕ) • P = _
      rw [hdouble, Affine.Point.some.injEq]
      exact ⟨hX, hp⟩
    · refine ⟨-P, ?_⟩
      change (2 : ℕ) • (-P) = _
      rw [smul_neg, hdouble, Affine.Point.neg_some, Affine.Point.some.injEq]
      exact ⟨hX, by simp [Affine.negY, h1, h3, hn]⟩

private theorem double_surjective_baseChange (W : Affine ℚ) [W.IsElliptic]
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    Function.Surjective
      (nsmulAddMonoidHom (α := (Affine.baseChange W (AlgebraicClosure ℚ)).Point) 2) := by
  let W' : Affine (AlgebraicClosure ℚ) := Affine.baseChange W (AlgebraicClosure ℚ)
  have : W'.IsElliptic := by
    change (W.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
    infer_instance
  exact double_surjective_short W' (by simp [W', h1]) (by simp [W', h2]) (by simp [W', h3])

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1.H4 := by
  intro E a ha
  have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne_zero
  let W := E.quadraticTwist (a : ℤ)
  have : W.IsElliptic := E.isElliptic_quadraticTwist ha0
  change Function.Surjective
    (nsmulAddMonoidHom (α := (Affine.baseChange W (AlgebraicClosure ℚ)).Point) 2)
  exact double_surjective_baseChange W rfl rfl rfl
