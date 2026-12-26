import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
Proof of `EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H3`:
every rational elliptic curve has at most 5 rational 5-torsion points, proved elementarily via
Tate normal form and the polynomial identity `4 F(b, x) = 5 U_5(b, x)^2 - ((b^2 - 11 b - 1) x^2 (x - b)^2)^2`.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve WeierstrassCurve.Affine

private lemma not_sq_eq_five_rat (q : ℚ) : q ^ 2 ≠ 5 := by
  intro hq
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hnum_div : q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
  rw [hnum_div] at hq
  have hq_int : ((q.num ^ 2 : ℤ) : ℚ) = ((5 * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
    push_cast
    have hmul : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 * (q.den : ℚ) ^ 2 = 5 * (q.den : ℚ) ^ 2 := by
      rw [hq]
    field_simp [hden_ne] at hmul
    linarith
  have hint : q.num ^ 2 = 5 * (q.den : ℤ) ^ 2 := Int.cast_inj.mp hq_int
  have hnat : q.num.natAbs ^ 2 = 5 * q.den ^ 2 := by
    have h1 : (q.num ^ 2).natAbs = (5 * (q.den : ℤ) ^ 2).natAbs := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h1
  have h5p : Nat.Prime 5 := by decide
  have h5n : 5 ∣ q.num.natAbs := h5p.dvd_of_dvd_pow ⟨q.den ^ 2, hnat⟩
  rcases h5n with ⟨k, hk⟩
  have h5d2 : 5 ∣ q.den ^ 2 := ⟨k ^ 2, by nlinarith⟩
  have h5d : 5 ∣ q.den := h5p.dvd_of_dvd_pow h5d2
  have hgcd : 5 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ h5d
  rw [q.reduced.gcd_eq_one] at hgcd
  omega

private def vcX (C : VariableChange ℚ) (x : ℚ) : ℚ :=
  ((C.u : ℚ)⁻¹) ^ 2 * (x - C.r)

private def vcY (C : VariableChange ℚ) (x y : ℚ) : ℚ :=
  ((C.u : ℚ)⁻¹) ^ 3 * (y - C.s * (x - C.r) - C.t)

private def vcCurve (C : VariableChange ℚ) (W : Affine ℚ) : Affine ℚ :=
  (C • (W : WeierstrassCurve ℚ)).toAffine

private lemma vc_eq_iff (W : Affine ℚ) (C : VariableChange ℚ) (x y : ℚ) :
    (vcCurve C W).Equation (vcX C x) (vcY C x y) ↔ W.Equation x y := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  rw [equation_iff, equation_iff]
  simp only [vcCurve, WeierstrassCurve.toAffine, variableChange_def, vcX, vcY,
    Units.val_inv_eq_inv_val]
  constructor <;> intro h
  · have h6 : (C.u : ℚ) ^ 6 * ((C.u : ℚ)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) ^ 2 +
        (C.u : ℚ) ^ 6 * ((C.u : ℚ)⁻¹ * (W.a₁ + 2 * C.s) *
          ((C.u : ℚ)⁻¹ ^ 2 * (x - C.r)) * ((C.u : ℚ)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t))) +
        (C.u : ℚ) ^ 6 * ((C.u : ℚ)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) *
          ((C.u : ℚ)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t))) =
        (C.u : ℚ) ^ 6 * (((C.u : ℚ)⁻¹ ^ 2 * (x - C.r)) ^ 3 +
          (C.u : ℚ)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) *
            ((C.u : ℚ)⁻¹ ^ 2 * (x - C.r)) ^ 2 +
          (C.u : ℚ)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
            3 * C.r ^ 2 - 2 * C.s * C.t) * ((C.u : ℚ)⁻¹ ^ 2 * (x - C.r)) +
          (C.u : ℚ)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
            C.t ^ 2 - C.r * C.t * W.a₁)) := by
      linear_combination (C.u : ℚ) ^ 6 * h
    field_simp [hu] at h6
    linarith
  · field_simp [hu]
    linear_combination h

private lemma vc_nonsingular (W : Affine ℚ) (C : VariableChange ℚ) {x y : ℚ}
    (h : W.Nonsingular x y) :
    (vcCurve C W).Nonsingular (vcX C x) (vcY C x y) := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  rw [nonsingular_iff] at h ⊢
  refine ⟨(vc_eq_iff W C x y).mpr h.1, ?_⟩
  simp only [vcCurve, WeierstrassCurve.toAffine, variableChange_def, vcX, vcY,
    Units.val_inv_eq_inv_val]
  have hY :
      2 * ((C.u : ℚ)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) +
        (C.u : ℚ)⁻¹ * (W.a₁ + 2 * C.s) * ((C.u : ℚ)⁻¹ ^ 2 * (x - C.r)) +
        (C.u : ℚ)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) =
      (C.u : ℚ)⁻¹ ^ 3 * (2 * y + W.a₁ * x + W.a₃) := by ring
  have hX :
      3 * ((C.u : ℚ)⁻¹ ^ 2 * (x - C.r)) ^ 2 +
        2 * ((C.u : ℚ)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2)) *
          ((C.u : ℚ)⁻¹ ^ 2 * (x - C.r)) +
        (C.u : ℚ)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
          3 * C.r ^ 2 - 2 * C.s * C.t) -
        (C.u : ℚ)⁻¹ * (W.a₁ + 2 * C.s) * ((C.u : ℚ)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) =
      (C.u : ℚ)⁻¹ ^ 4 * ((3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) -
        C.s * (2 * y + W.a₁ * x + W.a₃)) := by ring
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h1, h2⟩
  have h1' :
      3 * ((C.u : ℚ)⁻¹ ^ 2 * (x - C.r)) ^ 2 +
        2 * ((C.u : ℚ)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2)) *
          ((C.u : ℚ)⁻¹ ^ 2 * (x - C.r)) +
        (C.u : ℚ)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
          3 * C.r ^ 2 - 2 * C.s * C.t) -
        (C.u : ℚ)⁻¹ * (W.a₁ + 2 * C.s) * ((C.u : ℚ)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) = 0 := by
    linarith
  have h2' :
      2 * ((C.u : ℚ)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) +
        (C.u : ℚ)⁻¹ * (W.a₁ + 2 * C.s) * ((C.u : ℚ)⁻¹ ^ 2 * (x - C.r)) +
        (C.u : ℚ)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) = 0 := by
    linarith
  rw [hX] at h1'
  rw [hY] at h2'
  have hu3 : ((C.u : ℚ)⁻¹ ^ 3) ≠ 0 := pow_ne_zero 3 (inv_ne_zero hu)
  have hu4 : ((C.u : ℚ)⁻¹ ^ 4) ≠ 0 := pow_ne_zero 4 (inv_ne_zero hu)
  have hdy : 2 * y + W.a₁ * x + W.a₃ = 0 := (mul_eq_zero.mp h2').resolve_left hu3
  have hdx' : (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) -
      C.s * (2 * y + W.a₁ * x + W.a₃) = 0 := (mul_eq_zero.mp h1').resolve_left hu4
  have hdx : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y = 0 := by rw [hdy] at hdx'; linarith
  rcases h.2 with hnx | hny
  · exact hnx (by linarith)
  · exact hny (by linarith)

private lemma vc_negY (W : Affine ℚ) (C : VariableChange ℚ) (x y : ℚ) :
    (vcCurve C W).negY (vcX C x) (vcY C x y) = vcY C x (W.negY x y) := by
  simp only [negY, vcCurve, WeierstrassCurve.toAffine, variableChange_def, vcX, vcY,
    Units.val_inv_eq_inv_val]
  ring

private lemma vcX_eq_iff (C : VariableChange ℚ) (x₁ x₂ : ℚ) : vcX C x₁ = vcX C x₂ ↔ x₁ = x₂ := by
  have huinv : (C.u : ℚ)⁻¹ ≠ 0 := inv_ne_zero C.u.ne_zero
  simp only [vcX]
  constructor
  · intro h
    have h1 : x₁ - C.r = x₂ - C.r := mul_left_cancel₀ (pow_ne_zero 2 huinv) h
    linarith
  · intro h; rw [h]

private lemma vcY_eq_iff (C : VariableChange ℚ) (x y₁ y₂ : ℚ) :
    vcY C x y₁ = vcY C x y₂ ↔ y₁ = y₂ := by
  have huinv : (C.u : ℚ)⁻¹ ≠ 0 := inv_ne_zero C.u.ne_zero
  simp only [vcY]
  constructor
  · intro h
    have h1 := mul_left_cancel₀ (pow_ne_zero 3 huinv) h
    linarith
  · intro h; rw [h]

private lemma vc_slope (W : Affine ℚ) (C : VariableChange ℚ) {x₁ x₂ y₁ y₂ : ℚ}
    (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    (vcCurve C W).slope (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) (vcY C x₂ y₂) =
      (C.u : ℚ)⁻¹ * (W.slope x₁ x₂ y₁ y₂ - C.s) := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  by_cases h12 : x₁ = x₂
  · have hy : y₁ ≠ W.negY x₂ y₂ := fun h => hxy ⟨h12, h⟩
    rcases h12, Y_eq_of_Y_ne h₁ h₂ h12 hy with ⟨rfl, rfl⟩
    have hy' : vcY C x₁ y₁ ≠ (vcCurve C W).negY (vcX C x₁) (vcY C x₁ y₁) := by
      rw [vc_negY]
      exact mt (vcY_eq_iff C x₁ _ _).mp hy
    rw [slope_of_Y_ne rfl hy, slope_of_Y_ne rfl hy']
    simp only [vcCurve, WeierstrassCurve.toAffine, variableChange_def, vcX, vcY,
      Units.val_inv_eq_inv_val]
    set d : ℚ := 2 * y₁ + W.a₁ * x₁ + W.a₃
    have hd_ne : d ≠ 0 := by
      rw [negY] at hy
      intro h0
      exact hy (by dsimp only [d] at h0; linarith)
    simp only [negY]
    have hd1 : (C.u : ℚ)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) -
        (-((C.u : ℚ)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t)) -
          (C.u : ℚ)⁻¹ * (W.a₁ + 2 * C.s) * ((C.u : ℚ)⁻¹ ^ 2 * (x₁ - C.r)) -
          (C.u : ℚ)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t)) =
        (C.u : ℚ)⁻¹ ^ 3 * d := by dsimp only [d]; ring
    have hden2 : y₁ - (-y₁ - W.a₁ * x₁ - W.a₃) = d := by dsimp only [d]; ring
    rw [hd1, hden2]
    field_simp [hu, hd_ne]
    dsimp only [d]
    ring
  · rw [slope_of_X_ne h12, slope_of_X_ne (mt (vcX_eq_iff C _ _).mp h12)]
    simp only [vcX, vcY]
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h12
    field_simp [hu, hsub]
    ring

private lemma vc_addX (W : Affine ℚ) (C : VariableChange ℚ) (x₁ x₂ ℓ : ℚ) :
    (vcCurve C W).addX (vcX C x₁) (vcX C x₂) ((C.u : ℚ)⁻¹ * (ℓ - C.s)) =
      vcX C (W.addX x₁ x₂ ℓ) := by
  simp only [addX, vcCurve, WeierstrassCurve.toAffine, variableChange_def, vcX,
    Units.val_inv_eq_inv_val]
  ring

private lemma vc_addY (W : Affine ℚ) (C : VariableChange ℚ) (x₁ x₂ y₁ ℓ : ℚ) :
    (vcCurve C W).addY (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) ((C.u : ℚ)⁻¹ * (ℓ - C.s)) =
      vcY C (W.addX x₁ x₂ ℓ) (W.addY x₁ x₂ y₁ ℓ) := by
  simp only [addY, negAddY, negY, addX, vcCurve, WeierstrassCurve.toAffine, variableChange_def,
    vcX, vcY, Units.val_inv_eq_inv_val]
  ring

private noncomputable def vcHom (W : Affine ℚ) (C : VariableChange ℚ) :
    W.Point →+ (vcCurve C W).Point where
  toFun P := match P with
    | 0 => 0
    | Point.some x y h => Point.some (vcX C x) (vcY C x y) (vc_nonsingular W C h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
    · have hx' : vcX C x₁ = vcX C x₂ := by rw [hxy.1]
      have hy' : vcY C x₁ y₁ = (vcCurve C W).negY (vcX C x₂) (vcY C x₂ y₂) := by
        rw [vc_negY, hxy.1, hxy.2]
      have hsum1 : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = 0 := Point.add_of_Y_eq hxy.1 hxy.2
      have hsum2 : Point.some (vcX C x₁) (vcY C x₁ y₁) (vc_nonsingular W C h₁) +
          Point.some (vcX C x₂) (vcY C x₂ y₂) (vc_nonsingular W C h₂) = 0 :=
        Point.add_of_Y_eq hx' hy'
      rw [hsum1]
      exact hsum2.symm
    · have hxy' : ¬ (vcX C x₁ = vcX C x₂ ∧
          vcY C x₁ y₁ = (vcCurve C W).negY (vcX C x₂) (vcY C x₂ y₂)) := by
        rintro ⟨hx', hy'⟩
        have hx12 : x₁ = x₂ := (vcX_eq_iff C x₁ x₂).mp hx'
        subst hx12
        rw [vc_negY, vcY_eq_iff] at hy'
        exact hxy ⟨rfl, hy'⟩
      rw [Point.add_some hxy]
      change Point.some _ _ _ = Point.some _ _ _ + Point.some _ _ _
      rw [Point.add_some hxy']
      congr 1
      · rw [vc_slope W C h₁.1 h₂.1 hxy, vc_addX]
      · rw [vc_slope W C h₁.1 h₂.1 hxy, vc_addY]

private lemma vcHom_injective (W : Affine ℚ) (C : VariableChange ℚ) :
    Function.Injective (vcHom W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [vcHom] at h
  · simp [vcHom] at h
  · simp only [vcHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Point.some.injEq] at h
    have hx : x₁ = x₂ := (vcX_eq_iff C x₁ x₂).mp h.1
    subst hx
    have hy : y₁ = y₂ := (vcY_eq_iff C x₁ y₁ y₂).mp h.2
    subst hy
    rfl

private def tate5Curve (b : ℚ) : Affine ℚ :=
  { a₁ := 1 - b, a₂ := -b, a₃ := -b, a₄ := 0, a₆ := 0 }

private lemma tate5_torsion_x_eq (b : ℚ) (hbΔ : b ^ 2 - 11 * b - 1 ≠ 0)
    (Q : (tate5Curve b).Point) (h5 : (5 : ℕ) • Q = 0) :
    match Q with
    | 0 => True
    | Point.some x _ _ => x = 0 ∨ x = b := by
  cases Q with
  | zero => trivial
  | some x y hns =>
    by_contra hne
    push Not at hne
    rcases hne with ⟨hx0, hxb⟩
    let W := tate5Curve b
    let P : W.Point := Point.some x y hns
    have hP_ne : P ≠ 0 := Point.some_ne_zero hns
    have heq : y ^ 2 + (1 - b) * x * y - b * y - (x ^ 3 - b * x ^ 2) = 0 := by
      have h1 := hns.1
      rw [equation_iff] at h1
      simp only [tate5Curve] at h1
      linarith
    have hnegY : ∀ u v : ℚ, W.negY u v = -v - (1 - b) * u + b := by
      intro u v; simp [negY, W, tate5Curve]
    have hy_ne_neg : y ≠ W.negY x y := by
      intro hy_eq
      have h2P0 : P + P = 0 := Point.add_self_of_Y_eq hy_eq
      have h5_eq : (5 : ℕ) • P = (P + P) + (P + P) + P := by
        have : (5 : ℕ) = 2 + 2 + 1 := rfl
        rw [this, add_nsmul, add_nsmul, two_nsmul, one_nsmul]
      rw [h5_eq, h2P0, add_zero, zero_add] at h5
      exact hP_ne h5
    set D2 : ℚ := 2 * y + (1 - b) * x - b
    have hD2_ne : D2 ≠ 0 := by
      rw [hnegY] at hy_ne_neg
      intro h0
      exact hy_ne_neg (by linarith)
    let ℓ₂ : ℚ := W.slope x x y y
    let x₂ : ℚ := W.addX x x ℓ₂
    let y₂ : ℚ := W.addY x x y ℓ₂
    have h2P : P + P = Point.some x₂ y₂ (nonsingular_add hns hns fun hxy => hy_ne_neg hxy.2) :=
      Point.add_self_of_Y_ne hy_ne_neg
    have hℓ₂ : ℓ₂ = (3 * x ^ 2 - 2 * b * x - (1 - b) * y) / D2 := by
      dsimp only [ℓ₂]
      rw [slope_of_Y_ne rfl hy_ne_neg, hnegY]
      simp only [W, tate5Curve, D2]
      congr 1 <;> ring
    set x2_num : ℚ := (x - b) * (x ^ 3 + b * x ^ 2 + b * x - b ^ 2)
    set x2_den : ℚ := b ^ 2 * x ^ 2 + 2 * b ^ 2 * x + b ^ 2 - 6 * b * x ^ 2 - 2 * b * x +
        4 * x ^ 3 + x ^ 2
    have hD2sq : D2 ^ 2 = x2_den := by
      dsimp only [D2, x2_den]
      linear_combination 4 * heq
    have hx2_den_ne : x2_den ≠ 0 := by rw [← hD2sq]; exact pow_ne_zero 2 hD2_ne
    have hx₂ : x₂ = x2_num / x2_den := by
      have hdef : x₂ = ℓ₂ ^ 2 + (1 - b) * ℓ₂ + b - 2 * x := by
        dsimp only [x₂, addX, W, tate5Curve]; ring
      rw [hdef, hℓ₂, ← hD2sq]
      field_simp [hD2_ne]
      dsimp only [x2_num, D2]
      linear_combination (-(1 - b) ^ 2 + 4 * (b - 2 * x)) * heq
    have hx_ne_x₂ : x ≠ x₂ := by
      intro hxx
      have hor := Point.X_eq_iff (h₁ := hns)
        (h₂ := nonsingular_add hns hns fun hxy => hy_ne_neg hxy.2) |>.mp hxx
      rcases hor with hEq | hNeg
      · have hP2 : P = P + P := by rw [h2P]; exact hEq
        have hP0 : P = 0 := (add_left_cancel (by rw [add_zero]; exact hP2 : P + 0 = P + P)).symm
        exact hP_ne hP0
      · have h3P0 : (3 : ℕ) • P = 0 := by
          have hPneg : P = -(P + P) := by rw [h2P]; exact hNeg
          have h3eq : (3 : ℕ) • P = P + (P + P) := by
            have : (3 : ℕ) = 1 + 2 := rfl
            rw [this, add_nsmul, one_nsmul, two_nsmul]
          rw [h3eq]
          nth_rw 1 [hPneg]
          rw [neg_add_cancel]
        have hP0 : P = 0 := by
          have h1 : (6 : ℕ) • P = (5 : ℕ) • P + P := by
            have : (6 : ℕ) = 5 + 1 := rfl
            rw [this, add_nsmul, one_nsmul]
          have h6 : (6 : ℕ) • P = 0 := by
            have : (6 : ℕ) = 3 * 2 := rfl
            rw [this, mul_nsmul, h3P0, nsmul_zero]
          rw [h6, h5, zero_add] at h1
          exact h1.symm
        exact hP_ne hP0
    have hxy₃ : ¬ (x = x₂ ∧ y = W.negY x₂ y₂) := fun h => hx_ne_x₂ h.1
    let ℓ₃ : ℚ := W.slope x x₂ y y₂
    let x₃ : ℚ := W.addX x x₂ ℓ₃
    have h3P : P + (P + P) =
        Point.some x₃ (W.addY x x₂ y ℓ₃)
          (nonsingular_add hns (nonsingular_add hns hns fun hxy => hy_ne_neg hxy.2) hxy₃) := by
      rw [h2P]
      exact Point.add_some hxy₃
    have h3eq_neg2 : P + (P + P) = -(P + P) := by
      refine eq_neg_of_add_eq_zero_left ?_
      have h5_eq : (5 : ℕ) • P = (P + (P + P)) + (P + P) := by
        have : (5 : ℕ) = (1 + 2) + 2 := rfl
        rw [this, add_nsmul, add_nsmul, one_nsmul, two_nsmul]
      rw [← h5_eq]
      exact h5
    have hx₃_eq_x₂ : x₃ = x₂ := by
      rw [h3P, h2P, Point.neg_some] at h3eq_neg2
      exact (Point.some.inj h3eq_neg2).1
    set psi3 : ℚ := x * x2_den - x2_num
    have hpsi3_ne : psi3 ≠ 0 := by
      intro h0
      apply hx_ne_x₂
      rw [hx₂]
      exact (eq_div_iff hx2_den_ne).mpr (by linarith)
    have hdiff_x : x - x₂ = psi3 / x2_den := by
      rw [hx₂]
      field_simp [hx2_den_ne]
      dsimp only [psi3]
    have hy2_sub_y : y₂ - y =
        ((3 * x ^ 2 - 2 * b * x - (1 - b) * y) * psi3 -
          ((1 - b) * x2_num + (2 * y - b) * x2_den) * D2) / (D2 * x2_den) := by
      have hdef : y₂ = -(ℓ₂ * (x₂ - x) + y) - (1 - b) * x₂ + b := by
        dsimp only [y₂, x₂, addY, negAddY, negY, W, tate5Curve]
        ring
      rw [hdef, hℓ₂, hx₂]
      field_simp [hD2_ne, hx2_den_ne]
      dsimp only [psi3]
      ring
    have hℓ₃ : ℓ₃ = -((3 * x ^ 2 - 2 * b * x - (1 - b) * y) * psi3 -
          ((1 - b) * x2_num + (2 * y - b) * x2_den) * D2) / (D2 * psi3) := by
      dsimp only [ℓ₃]
      rw [slope_of_X_ne hx_ne_x₂]
      have hnum : y - y₂ = -(y₂ - y) := by ring
      rw [hnum, hy2_sub_y, hdiff_x]
      field_simp [hD2_ne, hx2_den_ne, hpsi3_ne]
    set N3 : ℚ := -((3 * x ^ 2 - 2 * b * x - (1 - b) * y) * psi3 -
        ((1 - b) * x2_num + (2 * y - b) * x2_den) * D2)
    have hdiff32 : N3 ^ 2 + (1 - b) * N3 * (D2 * psi3) + (b - x) * (D2 * psi3) ^ 2 -
        2 * x2_num * psi3 ^ 2 = 0 := by
      have h0 : x₃ - x₂ = 0 := sub_eq_zero.mpr hx₃_eq_x₂
      have hdef : x₃ - x₂ = ℓ₃ ^ 2 + (1 - b) * ℓ₃ + b - x - 2 * x₂ := by
        dsimp only [x₃, addX, W, tate5Curve]; ring
      rw [hdef, hℓ₃, hx₂] at h0
      have hmul : (N3 / (D2 * psi3)) ^ 2 + (1 - b) * (N3 / (D2 * psi3)) + b - x -
          2 * (x2_num / x2_den) = 0 := h0
      have hmul2 := congrArg (· * (D2 ^ 2 * psi3 ^ 2)) hmul
      simp only [zero_mul] at hmul2
      rw [← hD2sq] at hmul2
      field_simp [hD2_ne, hpsi3_ne] at hmul2
      linarith
    set P0 : ℚ := b ^ 5 * x + b ^ 5 + b ^ 4 * x ^ 4 + 4 * b ^ 4 * x ^ 3 + 6 * b ^ 4 * x ^ 2 -
        b ^ 4 * x + b ^ 4 - 12 * b ^ 3 * x ^ 4 - 28 * b ^ 3 * x ^ 3 - 10 * b ^ 3 * x ^ 2 -
        4 * b ^ 3 * x + 7 * b ^ 2 * x ^ 5 + 49 * b ^ 2 * x ^ 4 + 26 * b ^ 2 * x ^ 3 +
        6 * b ^ 2 * x ^ 2 - 42 * b * x ^ 5 - 23 * b * x ^ 4 - 4 * b * x ^ 3 + 14 * x ^ 6 +
        7 * x ^ 5 + x ^ 4
    have hN3_eq : 2 * N3 = (b - 1) * psi3 * D2 + P0 := by
      dsimp only [N3, psi3, x2_num, x2_den, D2, P0]
      linear_combination 8 * (b ^ 2 * x ^ 2 + 2 * b ^ 2 * x + b ^ 2 - 6 * b * x ^ 2 -
        2 * b * x + 4 * x ^ 3 + x ^ 2) * heq
    have hP0_eq : P0 ^ 2 + (4 * (b - x) - (1 - b) ^ 2) * x2_den * psi3 ^ 2 -
        8 * x2_num * psi3 ^ 2 = 0 := by
      have h4 : (2 * N3) ^ 2 + 2 * (1 - b) * (2 * N3) * (D2 * psi3) +
          4 * (b - x) * (D2 * psi3) ^ 2 - 8 * x2_num * psi3 ^ 2 = 0 := by
        linear_combination 4 * hdiff32
      rw [hN3_eq] at h4
      have h5' : P0 ^ 2 + (4 * (b - x) - (1 - b) ^ 2) * D2 ^ 2 * psi3 ^ 2 -
          8 * x2_num * psi3 ^ 2 = 0 := by
        linear_combination h4
      rwa [hD2sq] at h5'
    set F : ℚ := b ^ 8 * x ^ 4 + 5 * b ^ 8 * x ^ 3 + 10 * b ^ 8 * x ^ 2 + 10 * b ^ 8 * x +
        5 * b ^ 8 + b ^ 7 * x ^ 5 - 12 * b ^ 7 * x ^ 4 - 50 * b ^ 7 * x ^ 3 -
        65 * b ^ 7 * x ^ 2 - 30 * b ^ 7 * x + b ^ 6 * x ^ 6 + 3 * b ^ 6 * x ^ 5 +
        94 * b ^ 6 * x ^ 4 + 180 * b ^ 6 * x ^ 3 + 80 * b ^ 6 * x ^ 2 + b ^ 5 * x ^ 7 +
        3 * b ^ 5 * x ^ 6 - 71 * b ^ 5 * x ^ 5 - 293 * b ^ 5 * x ^ 4 - 125 * b ^ 5 * x ^ 3 +
        b ^ 4 * x ^ 8 + 3 * b ^ 4 * x ^ 7 + 19 * b ^ 4 * x ^ 6 + 322 * b ^ 4 * x ^ 5 +
        126 * b ^ 4 * x ^ 4 - 7 * b ^ 3 * x ^ 8 - 26 * b ^ 3 * x ^ 7 - 248 * b ^ 3 * x ^ 6 -
        84 * b ^ 3 * x ^ 5 + 5 * b ^ 2 * x ^ 9 + 44 * b ^ 2 * x ^ 8 + 127 * b ^ 2 * x ^ 7 +
        36 * b ^ 2 * x ^ 6 - 25 * b * x ^ 9 - 38 * b * x ^ 8 - 9 * b * x ^ 7 + 5 * x ^ 10 +
        5 * x ^ 9 + x ^ 8
    have hF_fac : P0 ^ 2 + (4 * (b - x) - (1 - b) ^ 2) * x2_den * psi3 ^ 2 -
        8 * x2_num * psi3 ^ 2 = -4 * x * (x - b) * F := by
      dsimp only [P0, x2_den, x2_num, psi3, F]
      ring
    have hF0 : F = 0 := by
      rw [hF_fac] at hP0_eq
      have hne_pre : -4 * x * (x - b) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hx0) (sub_ne_zero.mpr hxb)
      exact (mul_eq_zero.mp hP0_eq).resolve_left hne_pre
    set U5 : ℚ := 2 * x ^ 5 + (1 - 5 * b + b ^ 2) * x ^ 4 + (-4 * b + 8 * b ^ 2) * x ^ 3 +
        (7 * b ^ 2 - 7 * b ^ 3 + b ^ 4) * x ^ 2 + (-6 * b ^ 3 + 2 * b ^ 4) * x + 2 * b ^ 4
    set V : ℚ := (b ^ 2 - 11 * b - 1) * x ^ 2 * (x - b) ^ 2
    have hmagic : 4 * F = 5 * U5 ^ 2 - V ^ 2 := by
      dsimp only [F, U5, V]
      ring
    have hVne : V ≠ 0 := by
      dsimp only [V]
      exact mul_ne_zero (mul_ne_zero hbΔ (pow_ne_zero 2 hx0)) (pow_ne_zero 2 (sub_ne_zero.mpr hxb))
    have h5U : 5 * U5 ^ 2 = V ^ 2 := by linarith
    have hUne : U5 ≠ 0 := by
      intro hU0
      rw [hU0] at h5U
      have : V ^ 2 = 0 := by linarith
      exact hVne (eq_zero_of_pow_eq_zero this)
    exact not_sq_eq_five_rat (V / U5) (by field_simp [hUne]; linarith)

private lemma tate5_torsion_card_le_five (b : ℚ) (hb0 : b ≠ 0) (hbΔ : b ^ 2 - 11 * b - 1 ≠ 0) :
    Finite { Q : (tate5Curve b).Point // (5 : ℕ) • Q = 0 } ∧
    Nat.card { Q : (tate5Curve b).Point // (5 : ℕ) • Q = 0 } ≤ 5 := by
  let f : { Q : (tate5Curve b).Point // (5 : ℕ) • Q = 0 } → Fin 5 := fun ⟨Q, _⟩ =>
    match Q with
    | 0 => 0
    | Point.some x y _ =>
      if x = 0 then (if y = 0 then 1 else 2)
      else (if y = 0 then 3 else 4)
  have hf_inj : Function.Injective f := by
    rintro ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩ h
    have hx1 := tate5_torsion_x_eq b hbΔ Q₁ hQ₁
    have hx2 := tate5_torsion_x_eq b hbΔ Q₂ hQ₂
    cases Q₁ with
    | zero =>
      cases Q₂ with
      | zero => rfl
      | some x₂ y₂ h₂ =>
        simp only [f] at h
        split_ifs at h <;> simp at h
    | some x₁ y₁ h₁ =>
      cases Q₂ with
      | zero =>
        simp only [f] at h
        split_ifs at h <;> simp at h
      | some x₂ y₂ h₂ =>
        have heq1 : y₁ ^ 2 + (1 - b) * x₁ * y₁ - b * y₁ = x₁ ^ 3 - b * x₁ ^ 2 := by
          have := h₁.1; rw [equation_iff] at this; simp only [tate5Curve] at this; linarith
        have heq2 : y₂ ^ 2 + (1 - b) * x₂ * y₂ - b * y₂ = x₂ ^ 3 - b * x₂ ^ 2 := by
          have := h₂.1; rw [equation_iff] at this; simp only [tate5Curve] at this; linarith
        simp only [f] at h
        rcases hx1 with hx1 | hx1 <;> rcases hx2 with hx2 | hx2
        · subst x₁; subst x₂
          have hy1 : y₁ = 0 ∨ y₁ = b := by
            have : y₁ * (y₁ - b) = 0 := by linear_combination heq1
            rcases mul_eq_zero.mp this with h0 | hb
            · exact Or.inl h0
            · exact Or.inr (sub_eq_zero.mp hb)
          have hy2 : y₂ = 0 ∨ y₂ = b := by
            have : y₂ * (y₂ - b) = 0 := by linear_combination heq2
            rcases mul_eq_zero.mp this with h0 | hb
            · exact Or.inl h0
            · exact Or.inr (sub_eq_zero.mp hb)
          simp only [↓reduceIte] at h
          split_ifs at h with h10 h20 h20'
          · subst h10; subst h20; rfl
          · simp at h
          · simp at h
          · rcases hy1 with h0 | rfl; · exact absurd h0 h10
            rcases hy2 with h0 | rfl; · exact absurd h0 h20'
            rfl
        · subst x₁; subst x₂
          simp only [↓reduceIte, hb0] at h
          split_ifs at h <;> simp at h
        · subst x₁; subst x₂
          simp only [↓reduceIte, hb0] at h
          split_ifs at h <;> simp at h
        · subst x₁; subst x₂
          have hy1 : y₁ = 0 ∨ y₁ = b ^ 2 := by
            have : y₁ * (y₁ - b ^ 2) = 0 := by linear_combination heq1
            rcases mul_eq_zero.mp this with h0 | hb
            · exact Or.inl h0
            · exact Or.inr (sub_eq_zero.mp hb)
          have hy2 : y₂ = 0 ∨ y₂ = b ^ 2 := by
            have : y₂ * (y₂ - b ^ 2) = 0 := by linear_combination heq2
            rcases mul_eq_zero.mp this with h0 | hb
            · exact Or.inl h0
            · exact Or.inr (sub_eq_zero.mp hb)
          simp only [hb0, ↓reduceIte] at h
          split_ifs at h with h10 h20 h20'
          · subst h10; subst h20; rfl
          · simp at h
          · simp at h
          · rcases hy1 with h0 | rfl; · exact absurd h0 h10
            rcases hy2 with h0 | rfl; · exact absurd h0 h20'
            rfl
  refine ⟨Finite.of_injective f hf_inj, ?_⟩
  have hle := Nat.card_le_card_of_injective f hf_inj
  simpa using hle

private lemma torsion5_transfer {W₁ W₂ : Affine ℚ} (φ : W₁.Point →+ W₂.Point)
    (hφ : Function.Injective φ)
    (h2 : Finite { Q : W₂.Point // (5 : ℕ) • Q = 0 } ∧
      Nat.card { Q : W₂.Point // (5 : ℕ) • Q = 0 } ≤ 5) :
    Finite { Q : W₁.Point // (5 : ℕ) • Q = 0 } ∧
    Nat.card { Q : W₁.Point // (5 : ℕ) • Q = 0 } ≤ 5 := by
  let g : { Q : W₁.Point // (5 : ℕ) • Q = 0 } → { Q : W₂.Point // (5 : ℕ) • Q = 0 } :=
    fun ⟨Q, hQ⟩ => ⟨φ Q, by rw [← map_nsmul, hQ, map_zero]⟩
  have hg : Function.Injective g := fun ⟨a, _⟩ ⟨b, _⟩ h =>
    Subtype.ext (hφ (congrArg Subtype.val h))
  have _ : Finite { Q : W₂.Point // (5 : ℕ) • Q = 0 } := h2.1
  exact ⟨Finite.of_injective g hg, (Nat.card_le_card_of_injective g hg).trans h2.2⟩

private noncomputable def pointCast {W₁ W₂ : Affine ℚ} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point := by
  cases h
  exact AddEquiv.refl _

def shortW (A B : ℚ) : WeierstrassCurve.Affine ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := A, a₆ := B }

theorem short_weierstrass_torsion5_card_le_five (A B : ℚ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    Finite { Q : (shortW A B).Point // (5 : ℕ) • Q = 0 } ∧
    Nat.card { Q : (shortW A B).Point // (5 : ℕ) • Q = 0 } ≤ 5 := by
  let W : WeierstrassCurve.Affine ℚ := shortW A B
  by_cases hhas : ∃ P : W.Point, P ≠ 0 ∧ (5 : ℕ) • P = 0
  · obtain ⟨P, hPne, hP5⟩ := hhas
    cases P with
    | zero => exact absurd rfl hPne
    | some xP yP hP =>
      let P₀ : W.Point := Point.some xP yP hP
      have heqP : yP ^ 2 = xP ^ 3 + A * xP + B := by
        have := hP.1; rw [equation_iff] at this; simp only [W, shortW] at this; linarith
      have hyP_ne : yP ≠ 0 := by
        intro hy0
        have h2P0 : P₀ + P₀ = 0 :=
          Point.add_self_of_Y_eq (by simp [negY, W, shortW, hy0])
        have h5_eq : (5 : ℕ) • P₀ = (P₀ + P₀) + (P₀ + P₀) + P₀ := by
          have : (5 : ℕ) = 2 + 2 + 1 := rfl
          rw [this, add_nsmul, add_nsmul, two_nsmul, one_nsmul]
        rw [h5_eq, h2P0, add_zero, zero_add] at hP5
        exact hPne hP5
      let lam : ℚ := (3 * xP ^ 2 + A) / (2 * yP)
      let C₁ : VariableChange ℚ := ⟨1, xP, lam, yP⟩
      let W₁ : Affine ℚ := vcCurve C₁ W
      let α₁ : ℚ := 2 * lam
      let α₂ : ℚ := 3 * xP - lam ^ 2
      let α₃ : ℚ := 2 * yP
      have hα₃_ne : α₃ ≠ 0 := mul_ne_zero (by norm_num) hyP_ne
      have hW₁_eq : W₁ = { a₁ := α₁, a₂ := α₂, a₃ := α₃, a₄ := 0, a₆ := 0 } := by
        ext <;> simp only [W₁, vcCurve, WeierstrassCurve.toAffine, variableChange_def, C₁, W, shortW,
          Units.val_one, inv_one, one_pow, one_mul, α₁, α₂, α₃, lam]
        · ring
        · ring
        · ring
        · field_simp [hyP_ne]; ring
        · linear_combination -heqP
      let P₁ : W₁.Point := vcHom W C₁ P₀
      have hP₁_ne : P₁ ≠ 0 := by
        intro h0
        exact hPne (vcHom_injective W C₁ (h0.trans (map_zero _).symm))
      have hP₁_5 : (5 : ℕ) • P₁ = 0 := by
        dsimp only [P₁]
        rw [← map_nsmul, hP5, map_zero]
      have hvcX_xP : vcX C₁ xP = 0 := by simp [vcX, C₁]
      have hvcY_yP : vcY C₁ xP yP = 0 := by simp [vcY, C₁]
      have hP₁_ns : W₁.Nonsingular 0 0 := by
        have h := vc_nonsingular W C₁ hP
        rwa [hvcX_xP, hvcY_yP] at h
      have hP₁_some : P₁ = Point.some 0 0 hP₁_ns := by
        change Point.some (vcX C₁ xP) (vcY C₁ xP yP) _ = Point.some 0 0 hP₁_ns
        congr 1
      have hnegY₁ : ∀ u v : ℚ, W₁.negY u v = -v - α₁ * u - α₃ := by
        intro u v; rw [negY, hW₁_eq]
      have h0_ne_neg : (0 : ℚ) ≠ W₁.negY 0 0 := by
        rw [hnegY₁]; intro h0; exact hα₃_ne (by linarith)
      have hℓ₂₁ : W₁.slope 0 0 0 0 = 0 := by
        rw [slope_of_Y_ne rfl h0_ne_neg, hW₁_eq]; simp
      have hx₂₁ : W₁.addX 0 0 (W₁.slope 0 0 0 0) = -α₂ := by
        rw [hℓ₂₁, addX, hW₁_eq]; ring
      have hy₂₁ : W₁.addY 0 0 0 (W₁.slope 0 0 0 0) = α₁ * α₂ - α₃ := by
        rw [addY, negAddY, hx₂₁, hℓ₂₁, hnegY₁]; ring
      have h2P₁_ns : W₁.Nonsingular (-α₂) (α₁ * α₂ - α₃) := by
        rw [← hx₂₁, ← hy₂₁]
        exact nonsingular_add hP₁_ns hP₁_ns fun hxy => h0_ne_neg hxy.2
      have h2P₁ : P₁ + P₁ = Point.some (-α₂) (α₁ * α₂ - α₃) h2P₁_ns := by
        rw [hP₁_some, Point.add_self_of_Y_ne h0_ne_neg]
        congr 1
      have hα₂_ne : α₂ ≠ 0 := by
        intro hα₂0
        have hx0 : (0 : ℚ) = -α₂ := by rw [hα₂0]; ring
        have hor := Point.X_eq_iff (h₁ := hP₁_ns) (h₂ := h2P₁_ns) |>.mp hx0
        rcases hor with hEq | hNeg
        · have hP2 : P₁ = P₁ + P₁ := by rw [h2P₁, hP₁_some]; exact hEq
          exact hP₁_ne (add_left_cancel (by rw [add_zero]; exact hP2 : P₁ + 0 = P₁ + P₁)).symm
        · have h3P0 : (3 : ℕ) • P₁ = 0 := by
            have hPneg : P₁ = -(P₁ + P₁) := by rw [h2P₁, hP₁_some]; exact hNeg
            have h3eq : (3 : ℕ) • P₁ = P₁ + (P₁ + P₁) := by
              have : (3 : ℕ) = 1 + 2 := rfl
              rw [this, add_nsmul, one_nsmul, two_nsmul]
            rw [h3eq]
            nth_rw 1 [hPneg]
            rw [neg_add_cancel]
          have h1 : (6 : ℕ) • P₁ = (5 : ℕ) • P₁ + P₁ := by
            have : (6 : ℕ) = 5 + 1 := rfl
            rw [this, add_nsmul, one_nsmul]
          have h6 : (6 : ℕ) • P₁ = 0 := by
            have : (6 : ℕ) = 3 * 2 := rfl
            rw [this, mul_nsmul, h3P0, nsmul_zero]
          rw [h6, hP₁_5, zero_add] at h1
          exact hP₁_ne h1.symm
      have hx0_ne_2 : (0 : ℚ) ≠ -α₂ := fun h => hα₂_ne (by linarith)
      have hxy₃₁ : ¬ ((0 : ℚ) = -α₂ ∧ (0 : ℚ) = W₁.negY (-α₂) (α₁ * α₂ - α₃)) :=
        fun h => hx0_ne_2 h.1
      have hℓ₃₁ : W₁.slope 0 (-α₂) 0 (α₁ * α₂ - α₃) = -α₁ + α₃ / α₂ := by
        rw [slope_of_X_ne hx0_ne_2]
        field_simp [hα₂_ne]
        ring
      have hx₃₁ : W₁.addX 0 (-α₂) (W₁.slope 0 (-α₂) 0 (α₁ * α₂ - α₃)) =
          (α₃ / α₂) * (α₃ / α₂ - α₁) := by
        rw [hℓ₃₁, addX, hW₁_eq]
        ring
      have h3P₁_ns : W₁.Nonsingular ((α₃ / α₂) * (α₃ / α₂ - α₁))
          (W₁.addY 0 (-α₂) 0 (W₁.slope 0 (-α₂) 0 (α₁ * α₂ - α₃))) := by
        rw [← hx₃₁]
        exact nonsingular_add hP₁_ns h2P₁_ns hxy₃₁
      have h3P₁ : P₁ + (P₁ + P₁) =
          Point.some ((α₃ / α₂) * (α₃ / α₂ - α₁))
            (W₁.addY 0 (-α₂) 0 (W₁.slope 0 (-α₂) 0 (α₁ * α₂ - α₃))) h3P₁_ns := by
        rw [h2P₁, hP₁_some, Point.add_some hxy₃₁]
        congr 1
      have h3eq_neg2 : P₁ + (P₁ + P₁) = -(P₁ + P₁) := by
        refine eq_neg_of_add_eq_zero_left ?_
        have h5_eq : (5 : ℕ) • P₁ = (P₁ + (P₁ + P₁)) + (P₁ + P₁) := by
          have : (5 : ℕ) = (1 + 2) + 2 := rfl
          rw [this, add_nsmul, add_nsmul, one_nsmul, two_nsmul]
        rw [← h5_eq]
        exact hP₁_5
      have hrel : (α₃ / α₂) * (α₃ / α₂ - α₁) = -α₂ := by
        rw [h3P₁, h2P₁, Point.neg_some] at h3eq_neg2
        exact (Point.some.inj h3eq_neg2).1
      let u : ℚˣ := Units.mk0 (α₃ / α₂) (div_ne_zero hα₃_ne hα₂_ne)
      let C₂ : VariableChange ℚ := ⟨u, 0, 0, 0⟩
      let b : ℚ := -(α₂ ^ 3 / α₃ ^ 2)
      have hb0 : b ≠ 0 := neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 3 hα₂_ne) (pow_ne_zero 2 hα₃_ne))
      have hrel' : α₃ * (α₃ - α₁ * α₂) = -α₂ ^ 3 := by
        field_simp [hα₂_ne] at hrel
        linarith
      have hW₂_eq : vcCurve C₂ W₁ = tate5Curve b := by
        ext <;> simp only [vcCurve, WeierstrassCurve.toAffine, variableChange_def, C₂, hW₁_eq,
          tate5Curve, Units.val_inv_eq_inv_val, u, Units.val_mk0, b]
        · field_simp [hα₂_ne, hα₃_ne]; linear_combination -hrel'
        · field_simp [hα₂_ne, hα₃_ne]; ring
        · field_simp [hα₂_ne, hα₃_ne]; ring
        · ring
        · ring
      have hW_Δ : (W : WeierstrassCurve ℚ).Δ ≠ 0 := by
        have hΔeq : (W : WeierstrassCurve ℚ).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
          simp [Δ, b₂, b₄, b₆, b₈, W, shortW]; ring
        rw [hΔeq]
        exact mul_ne_zero (by norm_num) hΔ
      have hW₂_Δ : (tate5Curve b : WeierstrassCurve ℚ).Δ ≠ 0 := by
        rw [← hW₂_eq]
        change (C₂ • (C₁ • (W : WeierstrassCurve ℚ))).Δ ≠ 0
        rw [variableChange_Δ, variableChange_Δ]
        exact mul_ne_zero (pow_ne_zero 12 C₂.u⁻¹.ne_zero)
          (mul_ne_zero (pow_ne_zero 12 C₁.u⁻¹.ne_zero) hW_Δ)
      have hbΔ : b ^ 2 - 11 * b - 1 ≠ 0 := by
        have hΔb : (tate5Curve b : WeierstrassCurve ℚ).Δ = b ^ 5 * (b ^ 2 - 11 * b - 1) := by
          simp [Δ, b₂, b₄, b₆, b₈, tate5Curve]; ring
        rw [hΔb] at hW₂_Δ
        exact (mul_ne_zero_iff.mp hW₂_Δ).2
      let e : (vcCurve C₂ W₁).Point ≃+ (tate5Curve b).Point := pointCast hW₂_eq
      exact torsion5_transfer (e.toAddMonoidHom.comp ((vcHom W₁ C₂).comp (vcHom W C₁)))
        (e.injective.comp ((vcHom_injective W₁ C₂).comp (vcHom_injective W C₁)))
        (tate5_torsion_card_le_five b hb0 hbΔ)
  · have hsub : Subsingleton { Q : W.Point // (5 : ℕ) • Q = 0 } := by
      refine ⟨fun a b => ?_⟩
      have ha : a.1 = 0 := by by_contra h; exact hhas ⟨a.1, h, a.2⟩
      have hb : b.1 = 0 := by by_contra h; exact hhas ⟨b.1, h, b.2⟩
      exact Subtype.ext (ha.trans hb.symm)
    have hcard1 : Nat.card { Q : W.Point // (5 : ℕ) • Q = 0 } = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨⟨0, nsmul_zero 5⟩⟩⟩
    exact ⟨Finite.of_subsingleton, by change Nat.card { Q : W.Point // (5 : ℕ) • Q = 0 } ≤ 5; omega⟩

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro E
  have hΔ : 4 * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2 ≠ 0 := by
    have h := Int.cast_ne_zero (α := ℚ).mpr E.Δ_ne_zero
    push_cast at h
    exact h
  exact OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3.short_weierstrass_torsion5_card_le_five
    (E.A : ℚ) (E.B : ℚ) hΔ
