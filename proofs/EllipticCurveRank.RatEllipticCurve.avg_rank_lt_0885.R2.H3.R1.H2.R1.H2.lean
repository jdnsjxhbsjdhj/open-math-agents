-- Credit: @GusEllerm
import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1
import Mathlib

/-
# 3-Isogeny Descent and Mordell–Weil Finite Generation for `y² = x³ + B`

Self-contained proof of `OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1.H2`:
1. Explicit 3-isogeny `φ_B : E_B →+ E_{-27B}` and dual `φ̂_B : E_{-27B} →+ E_B` with `φ̂_B ∘ φ_B = [3]`.
2. Explicit 3-isogeny descent homomorphism `α_B : E_B(ℚ) →+ K_Bˣ / (K_Bˣ)³` with `ker(α_B) ≤ im(φ̂_B)`.
3. Selmer-group bound `|im(α_B)| ≤ 9 · 3^(2 ω(6|B|)) · |Cl(𝒪_K)[3]|` via `HeightOneSpectrum` valuations,
   integral ideal factorization, `ClassGroup.mk0`, and Dirichlet's unit theorem.
4. Naive height descent `H(3P) ≥ c · H(P)^9`, `H(P - Q) ≤ C_Q · H(P)^6` proving `Module.Finite ℤ E(ℚ)`
   and `3^(E.rank) ≤ |E(ℚ)/3E(ℚ)| ≤ |im(α_B)| · |im(α_{-27B})|`.
-/

namespace OMA.P_EllipticCurveRank_H2

open WeierstrassCurve EllipticCurveRank

/- ## Section 1: Curve `E_B : y^2 = x^3 + B` and the 3-isogeny `φ_B : E_B → E_{-27B}` -/

/-- The affine Weierstrass curve `y^2 = x^3 + B` over `ℚ`. -/
def curveB (B : ℚ) : WeierstrassCurve.Affine ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 0
  a₆ := B

private lemma point_some_eq {W : WeierstrassCurve.Affine ℚ} {x₁ y₁ x₂ y₂ : ℚ}
    {h₁ : W.Nonsingular x₁ y₁} {h₂ : W.Nonsingular x₂ y₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ = WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := by
  subst hx; subst hy; rfl

lemma curveB_Δ (B : ℚ) : (curveB B).Δ = -432 * B ^ 2 := by
  simp [curveB, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma curveB_isElliptic {B : ℚ} (hB : B ≠ 0) : (curveB B).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [curveB_Δ]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hB))⟩

lemma curveB_equation_iff (B x y : ℚ) :
    (curveB B).Equation x y ↔ y ^ 2 = x ^ 3 + B := by
  simp [WeierstrassCurve.Affine.equation_iff, curveB]

lemma curveB_nonsingular_iff {B : ℚ} (hB : B ≠ 0) (x y : ℚ) :
    (curveB B).Nonsingular x y ↔ y ^ 2 = x ^ 3 + B := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, curveB_equation_iff]
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    simp only [curveB, mul_zero, zero_mul, add_zero, sub_zero]
    by_cases hy : y = 0
    · left
      have hx3 : x ^ 3 = -B := by linarith [show y ^ 2 = 0 by rw [hy]; ring]
      have hx0 : x ≠ 0 := by
        intro hx0; rw [hx0] at hx3; simp at hx3; exact hB hx3
      intro h3x
      have : x ^ 2 = 0 := by linarith
      exact hx0 (sq_eq_zero_iff.mp this)
    · right
      intro h2y
      exact hy (by linarith)

lemma curveB_negY (B x y : ℚ) : (curveB B).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, curveB]

lemma curveB_slope_of_X_ne (B x₁ x₂ y₁ y₂ : ℚ) (hx : x₁ ≠ x₂) :
    (curveB B).slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]

lemma curveB_slope_of_Y_ne (B x y : ℚ) (hy : y ≠ 0) :
    (curveB B).slope x x y y = (3 * x ^ 2) / (2 * y) := by
  have hy' : y ≠ (curveB B).negY x y := by
    rw [curveB_negY]; intro h; exact hy (by linarith)
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy']
  simp [curveB]
  ring

lemma curveB_addX (B x₁ x₂ ℓ : ℚ) :
    (curveB B).addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  simp [WeierstrassCurve.Affine.addX, curveB]

lemma curveB_addY (B x₁ x₂ y₁ ℓ : ℚ) :
    (curveB B).addY x₁ x₂ y₁ ℓ = -((ℓ * ((ℓ ^ 2 - x₁ - x₂) - x₁) + y₁)) := by
  simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, curveB]

lemma rat_cube_injective : Function.Injective (fun x : ℚ => x ^ 3) := by
  intro a b h
  have h1 : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · linarith
  · have h3 : (2 * a + b) ^ 2 + 3 * b ^ 2 = 0 := by linarith
    have hb : b = 0 := by nlinarith
    have ha : a = 0 := by nlinarith
    rw [ha, hb]

/- ### Pure `ℚ` polynomial helpers for the 3-isogeny -/

private lemma alg_add_zeroX_x (x y y₀ B : ℚ) (hx : x ≠ 0) (hy : y ^ 2 = x ^ 3 + B) (hy₀ : y₀ ^ 2 = B)
    (hBy : B - y * y₀ ≠ 0) :
    let x₃ := 2 * (B - y * y₀) / x ^ 2
    (x₃ ^ 3 + 4 * B) / x₃ ^ 2 = (x ^ 3 + 4 * B) / x ^ 2 := by
  intro x₃
  have hx₃ : x₃ ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hBy) (pow_ne_zero 2 hx)
  dsimp only [x₃]
  field_simp
  have hB : B = y₀ ^ 2 := hy₀.symm
  have hx3 : x ^ 3 = y ^ 2 - y₀ ^ 2 := by linarith
  rw [show x ^ 6 = (x ^ 3) ^ 2 by ring, hB, hx3]
  ring

private lemma alg_add_zeroX_y (x y y₀ B : ℚ) (hx : x ≠ 0) (hy : y ^ 2 = x ^ 3 + B) (hy₀ : y₀ ^ 2 = B)
    (hBy : B - y * y₀ ≠ 0) :
    let x₃ := 2 * (B - y * y₀) / x ^ 2
    let y₃ := (-4 * B * y + 4 * B * y₀ + x ^ 3 * y₀) / x ^ 3
    y₃ * (x₃ ^ 3 - 8 * B) / x₃ ^ 3 = y * (x ^ 3 - 8 * B) / x ^ 3 := by
  intro x₃ y₃
  have hx₃ : x₃ ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hBy) (pow_ne_zero 2 hx)
  dsimp only [x₃, y₃]
  field_simp
  have hB : B = y₀ ^ 2 := hy₀.symm
  have hx3 : x ^ 3 = y ^ 2 - y₀ ^ 2 := by linarith
  rw [show x ^ 6 = (x ^ 3) ^ 2 by ring, hB, hx3]
  ring

private lemma alg_double_x (x y B : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (heq : y ^ 2 = x ^ 3 + B)
    (hx8 : x ^ 3 - 8 * B ≠ 0) :
    let x₂ := x * (x ^ 3 - 8 * B) / (4 * y ^ 2)
    let X := (x ^ 3 + 4 * B) / x ^ 2
    let Λ := 3 * (x ^ 3 + 4 * B) ^ 2 / (2 * x * y * (x ^ 3 - 8 * B))
    (x₂ ^ 3 + 4 * B) / x₂ ^ 2 = Λ ^ 2 - X - X := by
  intro x₂ X Λ
  have hx₂ : x₂ ≠ 0 := div_ne_zero (mul_ne_zero hx hx8) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy))
  dsimp only [x₂, X, Λ]
  field_simp [hx, hy, hx8]
  rw [show B = y ^ 2 - x ^ 3 by linarith]
  ring

private lemma alg_double_y (x y B : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (heq : y ^ 2 = x ^ 3 + B)
    (hx8 : x ^ 3 - 8 * B ≠ 0) :
    let x₂ := x * (x ^ 3 - 8 * B) / (4 * y ^ 2)
    let y₂ := (x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2) / (8 * y ^ 3)
    let X := (x ^ 3 + 4 * B) / x ^ 2
    let Y := y * (x ^ 3 - 8 * B) / x ^ 3
    let Λ := 3 * (x ^ 3 + 4 * B) ^ 2 / (2 * x * y * (x ^ 3 - 8 * B))
    y₂ * (x₂ ^ 3 - 8 * B) / x₂ ^ 3 = -(Λ * ((Λ ^ 2 - X - X) - X) + Y) := by
  intro x₂ y₂ X Y Λ
  have haux : ∀ (D A : ℚ), D ≠ 0 →
      ((x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2) / (8 * y ^ 3)) *
        ((x * D / (4 * y ^ 2)) ^ 3 - 8 * B) / (x * D / (4 * y ^ 2)) ^ 3 =
      ((x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2) * (x ^ 3 * D ^ 3 - 8 * B * (4 * y ^ 2) ^ 3)) /
        (8 * x ^ 3 * y ^ 3 * D ^ 3) := by
    intro D _ hD; field_simp [hx, hy, hD]
  have haux2 : ∀ (D A : ℚ), D ≠ 0 →
      -((3 * A ^ 2 / (2 * x * y * D)) *
        (((3 * A ^ 2 / (2 * x * y * D)) ^ 2 - A / x ^ 2 - A / x ^ 2) - A / x ^ 2) +
        y * D / x ^ 3) =
      -(27 * A ^ 6 - 36 * y ^ 2 * D ^ 2 * A ^ 3 + 8 * y ^ 4 * D ^ 4) /
        (8 * x ^ 3 * y ^ 3 * D ^ 3) := by
    intro D A hD; field_simp [hx, hy, hD]; ring
  dsimp only [x₂, y₂, X, Y, Λ]
  rw [haux (x ^ 3 - 8 * B) (x ^ 3 + 4 * B) hx8, haux2 (x ^ 3 - 8 * B) (x ^ 3 + 4 * B) hx8]
  congr 1
  rw [show B = y ^ 2 - x ^ 3 by linarith]
  ring

private lemma alg_add_ne_x_rat (x₁ x₂ x₃ B N₁ N₂ M₁ M₂ : ℚ)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hN : N₁ * x₂ ^ 2 - N₂ * x₁ ^ 2 ≠ 0)
    (hpoly : (x₃ ^ 3 + 4 * B) * (N₁ * x₂ ^ 2 - N₂ * x₁ ^ 2) ^ 2 * (x₁ ^ 2 * x₂ ^ 2) =
      x₃ ^ 2 * ((M₁ * x₂ ^ 3 - M₂ * x₁ ^ 3) ^ 2 -
        (N₁ * x₂ ^ 2 + N₂ * x₁ ^ 2) * (N₁ * x₂ ^ 2 - N₂ * x₁ ^ 2) ^ 2)) :
    (x₃ ^ 3 + 4 * B) / x₃ ^ 2 =
      ((M₁ / x₁ ^ 3 - M₂ / x₂ ^ 3) / (N₁ / x₁ ^ 2 - N₂ / x₂ ^ 2)) ^ 2 -
      N₁ / x₁ ^ 2 - N₂ / x₂ ^ 2 := by
  have hXsub : N₁ / x₁ ^ 2 - N₂ / x₂ ^ 2 = (N₁ * x₂ ^ 2 - N₂ * x₁ ^ 2) / (x₁ ^ 2 * x₂ ^ 2) := by
    field_simp [hx₁, hx₂]
  have hYsub : M₁ / x₁ ^ 3 - M₂ / x₂ ^ 3 = (M₁ * x₂ ^ 3 - M₂ * x₁ ^ 3) / (x₁ ^ 3 * x₂ ^ 3) := by
    field_simp [hx₁, hx₂]
  rw [hXsub, hYsub]
  have haux : ∀ (D : ℚ), D ≠ 0 →
      (x₃ ^ 3 + 4 * B) * D ^ 2 * (x₁ ^ 2 * x₂ ^ 2) =
        x₃ ^ 2 * ((M₁ * x₂ ^ 3 - M₂ * x₁ ^ 3) ^ 2 - (N₁ * x₂ ^ 2 + N₂ * x₁ ^ 2) * D ^ 2) →
      (x₃ ^ 3 + 4 * B) / x₃ ^ 2 =
        ((M₁ * x₂ ^ 3 - M₂ * x₁ ^ 3) / (x₁ ^ 3 * x₂ ^ 3) / (D / (x₁ ^ 2 * x₂ ^ 2))) ^ 2 -
        N₁ / x₁ ^ 2 - N₂ / x₂ ^ 2 := by
    intro D hD hp; field_simp [hx₁, hx₂, hx₃, hD]; linear_combination hp
  exact haux (N₁ * x₂ ^ 2 - N₂ * x₁ ^ 2) hN hpoly

private lemma alg_add_ne_x (x₁ x₂ ℓ : ℚ) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hℓ : ℓ ≠ 0)
    (hx₃ : ℓ ^ 2 - x₁ - x₂ ≠ 0) :
    let y₁ := (ℓ ^ 2 * (x₁ - x₂) + x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) / (2 * ℓ)
    let y₂ := y₁ - ℓ * (x₁ - x₂)
    let B := y₁ ^ 2 - x₁ ^ 3
    let X₁ := (x₁ ^ 3 + 4 * B) / x₁ ^ 2
    let X₂ := (x₂ ^ 3 + 4 * B) / x₂ ^ 2
    let Y₁ := y₁ * (x₁ ^ 3 - 8 * B) / x₁ ^ 3
    let Y₂ := y₂ * (x₂ ^ 3 - 8 * B) / x₂ ^ 3
    X₁ ≠ X₂ →
    let x₃ := ℓ ^ 2 - x₁ - x₂
    let Λ := (Y₁ - Y₂) / (X₁ - X₂)
    (x₃ ^ 3 + 4 * B) / x₃ ^ 2 = Λ ^ 2 - X₁ - X₂ := by
  intro y₁ y₂ B X₁ X₂ Y₁ Y₂ hpx x₃ Λ
  have hN : (x₁ ^ 3 + 4 * B) * x₂ ^ 2 - (x₂ ^ 3 + 4 * B) * x₁ ^ 2 ≠ 0 := by
    intro h0
    apply hpx
    dsimp only [X₁, X₂]
    field_simp [hx₁, hx₂]
    linarith
  apply alg_add_ne_x_rat x₁ x₂ x₃ B (x₁ ^ 3 + 4 * B) (x₂ ^ 3 + 4 * B)
    (y₁ * (x₁ ^ 3 - 8 * B)) (y₂ * (x₂ ^ 3 - 8 * B)) hx₁ hx₂ hx₃ hN
  have haux : ∀ (p q r : ℚ),
      (ℓ ^ 2 * x₃ ^ 3 + r) * ((ℓ ^ 2 * x₁ ^ 3 + r) * x₂ ^ 2 - (ℓ ^ 2 * x₂ ^ 3 + r) * x₁ ^ 2) ^ 2 *
          (4 * x₁ ^ 2 * x₂ ^ 2) =
        x₃ ^ 2 * ((p * (ℓ ^ 2 * x₁ ^ 3 - 2 * r) * x₂ ^ 3 - q * (ℓ ^ 2 * x₂ ^ 3 - 2 * r) * x₁ ^ 3) ^ 2 -
          4 * ((ℓ ^ 2 * x₁ ^ 3 + r) * x₂ ^ 2 + (ℓ ^ 2 * x₂ ^ 3 + r) * x₁ ^ 2) *
          ((ℓ ^ 2 * x₁ ^ 3 + r) * x₂ ^ 2 - (ℓ ^ 2 * x₂ ^ 3 + r) * x₁ ^ 2) ^ 2) →
      (x₃ ^ 3 + 4 * (r / (4 * ℓ ^ 2))) *
          (((ℓ ^ 2 * x₁ ^ 3 + r) / ℓ ^ 2) * x₂ ^ 2 - ((ℓ ^ 2 * x₂ ^ 3 + r) / ℓ ^ 2) * x₁ ^ 2) ^ 2 *
          (x₁ ^ 2 * x₂ ^ 2) =
        x₃ ^ 2 * (((p * (ℓ ^ 2 * x₁ ^ 3 - 2 * r) / (2 * ℓ ^ 3)) * x₂ ^ 3 -
            (q * (ℓ ^ 2 * x₂ ^ 3 - 2 * r) / (2 * ℓ ^ 3)) * x₁ ^ 3) ^ 2 -
          (((ℓ ^ 2 * x₁ ^ 3 + r) / ℓ ^ 2) * x₂ ^ 2 + ((ℓ ^ 2 * x₂ ^ 3 + r) / ℓ ^ 2) * x₁ ^ 2) *
          (((ℓ ^ 2 * x₁ ^ 3 + r) / ℓ ^ 2) * x₂ ^ 2 - ((ℓ ^ 2 * x₂ ^ 3 + r) / ℓ ^ 2) * x₁ ^ 2) ^ 2) := by
    intro p q r hp; field_simp [hℓ]; linear_combination hp
  set p := ℓ ^ 2 * (x₁ - x₂) + x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2
  set q := p - 2 * ℓ ^ 2 * (x₁ - x₂)
  set r := p ^ 2 - 4 * ℓ ^ 2 * x₁ ^ 3
  have hy₁' : y₁ = p / (2 * ℓ) := rfl
  have hy₂' : y₂ = q / (2 * ℓ) := by dsimp only [y₂, q, p, y₁]; field_simp [hℓ]
  have hB' : B = r / (4 * ℓ ^ 2) := by dsimp only [B, r, p, y₁]; field_simp [hℓ]; ring
  have hN₁' : x₁ ^ 3 + 4 * B = (ℓ ^ 2 * x₁ ^ 3 + r) / ℓ ^ 2 := by rw [hB']; field_simp [hℓ]
  have hN₂' : x₂ ^ 3 + 4 * B = (ℓ ^ 2 * x₂ ^ 3 + r) / ℓ ^ 2 := by rw [hB']; field_simp [hℓ]
  have hM₁' : y₁ * (x₁ ^ 3 - 8 * B) = p * (ℓ ^ 2 * x₁ ^ 3 - 2 * r) / (2 * ℓ ^ 3) := by
    rw [hy₁', hB']; field_simp [hℓ]; ring
  have hM₂' : y₂ * (x₂ ^ 3 - 8 * B) = q * (ℓ ^ 2 * x₂ ^ 3 - 2 * r) / (2 * ℓ ^ 3) := by
    rw [hy₂', hB']; field_simp [hℓ]; ring
  rw [hN₁', hN₂', hM₁', hM₂', hB']
  apply haux p q r
  dsimp only [x₃, r, q, p]
  ring

private lemma alg_add_ne_y_rat (x₁ x₂ x₃ y₃ B N₁ N₂ M₁ M₂ : ℚ)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hN : N₁ * x₂ ^ 2 - N₂ * x₁ ^ 2 ≠ 0)
    (hpoly : y₃ * (x₃ ^ 3 - 8 * B) * x₁ ^ 3 * x₂ * (N₁ * x₂ ^ 2 - N₂ * x₁ ^ 2) =
      -((M₁ * x₂ ^ 3 - M₂ * x₁ ^ 3) * ((x₃ ^ 3 + 4 * B) * x₁ ^ 2 - N₁ * x₃ ^ 2) * x₃ +
        M₁ * x₃ ^ 3 * x₂ * (N₁ * x₂ ^ 2 - N₂ * x₁ ^ 2))) :
    y₃ * (x₃ ^ 3 - 8 * B) / x₃ ^ 3 =
      -(((M₁ / x₁ ^ 3 - M₂ / x₂ ^ 3) / (N₁ / x₁ ^ 2 - N₂ / x₂ ^ 2)) *
        ((x₃ ^ 3 + 4 * B) / x₃ ^ 2 - N₁ / x₁ ^ 2) + M₁ / x₁ ^ 3) := by
  have hXsub : N₁ / x₁ ^ 2 - N₂ / x₂ ^ 2 = (N₁ * x₂ ^ 2 - N₂ * x₁ ^ 2) / (x₁ ^ 2 * x₂ ^ 2) := by
    field_simp [hx₁, hx₂]
  have hYsub : M₁ / x₁ ^ 3 - M₂ / x₂ ^ 3 = (M₁ * x₂ ^ 3 - M₂ * x₁ ^ 3) / (x₁ ^ 3 * x₂ ^ 3) := by
    field_simp [hx₁, hx₂]
  rw [hXsub, hYsub]
  have haux : ∀ (D : ℚ), D ≠ 0 →
      y₃ * (x₃ ^ 3 - 8 * B) * x₁ ^ 3 * x₂ * D =
        -((M₁ * x₂ ^ 3 - M₂ * x₁ ^ 3) * ((x₃ ^ 3 + 4 * B) * x₁ ^ 2 - N₁ * x₃ ^ 2) * x₃ +
          M₁ * x₃ ^ 3 * x₂ * D) →
      y₃ * (x₃ ^ 3 - 8 * B) / x₃ ^ 3 =
        -(((M₁ * x₂ ^ 3 - M₂ * x₁ ^ 3) / (x₁ ^ 3 * x₂ ^ 3) / (D / (x₁ ^ 2 * x₂ ^ 2))) *
          ((x₃ ^ 3 + 4 * B) / x₃ ^ 2 - N₁ / x₁ ^ 2) + M₁ / x₁ ^ 3) := by
    intro D hD hp; field_simp [hx₁, hx₂, hx₃, hD]; linear_combination hp
  exact haux (N₁ * x₂ ^ 2 - N₂ * x₁ ^ 2) hN hpoly

private lemma alg_add_ne_y (x₁ x₂ ℓ : ℚ) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hℓ : ℓ ≠ 0)
    (hx₃ : ℓ ^ 2 - x₁ - x₂ ≠ 0) :
    let y₁ := (ℓ ^ 2 * (x₁ - x₂) + x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) / (2 * ℓ)
    let y₂ := y₁ - ℓ * (x₁ - x₂)
    let B := y₁ ^ 2 - x₁ ^ 3
    let X₁ := (x₁ ^ 3 + 4 * B) / x₁ ^ 2
    let X₂ := (x₂ ^ 3 + 4 * B) / x₂ ^ 2
    let Y₁ := y₁ * (x₁ ^ 3 - 8 * B) / x₁ ^ 3
    let Y₂ := y₂ * (x₂ ^ 3 - 8 * B) / x₂ ^ 3
    X₁ ≠ X₂ →
    let x₃ := ℓ ^ 2 - x₁ - x₂
    let y₃ := -(ℓ * (x₃ - x₁) + y₁)
    let Λ := (Y₁ - Y₂) / (X₁ - X₂)
    y₃ * (x₃ ^ 3 - 8 * B) / x₃ ^ 3 = -(Λ * ((Λ ^ 2 - X₁ - X₂) - X₁) + Y₁) := by
  intro y₁ y₂ B X₁ X₂ Y₁ Y₂ hpx x₃ y₃ Λ
  have hX3 : Λ ^ 2 - X₁ - X₂ = (x₃ ^ 3 + 4 * B) / x₃ ^ 2 :=
    (alg_add_ne_x x₁ x₂ ℓ hx₁ hx₂ hℓ hx₃ hpx).symm
  rw [hX3]
  have hN : (x₁ ^ 3 + 4 * B) * x₂ ^ 2 - (x₂ ^ 3 + 4 * B) * x₁ ^ 2 ≠ 0 := by
    intro h0; apply hpx; dsimp only [X₁, X₂]; field_simp [hx₁, hx₂]; linarith
  apply alg_add_ne_y_rat x₁ x₂ x₃ y₃ B (x₁ ^ 3 + 4 * B) (x₂ ^ 3 + 4 * B)
    (y₁ * (x₁ ^ 3 - 8 * B)) (y₂ * (x₂ ^ 3 - 8 * B)) hx₁ hx₂ hx₃ hN
  have haux : ∀ (p q r s : ℚ),
      (s * (ℓ ^ 2 * x₃ ^ 3 - 2 * r) * x₁ ^ 3 * x₂ *
          ((ℓ ^ 2 * x₁ ^ 3 + r) * x₂ ^ 2 - (ℓ ^ 2 * x₂ ^ 3 + r) * x₁ ^ 2) =
        -((p * (ℓ ^ 2 * x₁ ^ 3 - 2 * r) * x₂ ^ 3 - q * (ℓ ^ 2 * x₂ ^ 3 - 2 * r) * x₁ ^ 3) *
            ((ℓ ^ 2 * x₃ ^ 3 + r) * x₁ ^ 2 - (ℓ ^ 2 * x₁ ^ 3 + r) * x₃ ^ 2) * x₃ +
          p * (ℓ ^ 2 * x₁ ^ 3 - 2 * r) * x₃ ^ 3 * x₂ *
            ((ℓ ^ 2 * x₁ ^ 3 + r) * x₂ ^ 2 - (ℓ ^ 2 * x₂ ^ 3 + r) * x₁ ^ 2))) →
      ((s / (2 * ℓ)) * (x₃ ^ 3 - 8 * (r / (4 * ℓ ^ 2))) * x₁ ^ 3 * x₂ *
          (((ℓ ^ 2 * x₁ ^ 3 + r) / ℓ ^ 2) * x₂ ^ 2 - ((ℓ ^ 2 * x₂ ^ 3 + r) / ℓ ^ 2) * x₁ ^ 2) =
        -(((p * (ℓ ^ 2 * x₁ ^ 3 - 2 * r) / (2 * ℓ ^ 3)) * x₂ ^ 3 -
            (q * (ℓ ^ 2 * x₂ ^ 3 - 2 * r) / (2 * ℓ ^ 3)) * x₁ ^ 3) *
            ((x₃ ^ 3 + 4 * (r / (4 * ℓ ^ 2))) * x₁ ^ 2 - ((ℓ ^ 2 * x₁ ^ 3 + r) / ℓ ^ 2) * x₃ ^ 2) * x₃ +
          (p * (ℓ ^ 2 * x₁ ^ 3 - 2 * r) / (2 * ℓ ^ 3)) * x₃ ^ 3 * x₂ *
            (((ℓ ^ 2 * x₁ ^ 3 + r) / ℓ ^ 2) * x₂ ^ 2 - ((ℓ ^ 2 * x₂ ^ 3 + r) / ℓ ^ 2) * x₁ ^ 2))) := by
    intro p q r s hp
    have h1 : x₃ ^ 3 - 8 * (r / (4 * ℓ ^ 2)) = (ℓ ^ 2 * x₃ ^ 3 - 2 * r) / ℓ ^ 2 := by
      field_simp [hℓ]; ring
    have h2 : x₃ ^ 3 + 4 * (r / (4 * ℓ ^ 2)) = (ℓ ^ 2 * x₃ ^ 3 + r) / ℓ ^ 2 := by
      field_simp [hℓ]
    rw [h1, h2]
    field_simp [hℓ]
    linear_combination hp
  set p := ℓ ^ 2 * (x₁ - x₂) + x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2
  set q := p - 2 * ℓ ^ 2 * (x₁ - x₂)
  set r := p ^ 2 - 4 * ℓ ^ 2 * x₁ ^ 3
  set s := -(2 * ℓ ^ 2 * (x₃ - x₁) + p)
  have hy₁' : y₁ = p / (2 * ℓ) := rfl
  have hy₂' : y₂ = q / (2 * ℓ) := by dsimp only [y₂, q, p, y₁]; field_simp [hℓ]
  have hy₃' : y₃ = s / (2 * ℓ) := by dsimp only [y₃, s, y₁, p]; field_simp [hℓ]
  have hB' : B = r / (4 * ℓ ^ 2) := by dsimp only [B, r, p, y₁]; field_simp [hℓ]; ring
  have hN₁' : x₁ ^ 3 + 4 * B = (ℓ ^ 2 * x₁ ^ 3 + r) / ℓ ^ 2 := by rw [hB']; field_simp [hℓ]
  have hN₂' : x₂ ^ 3 + 4 * B = (ℓ ^ 2 * x₂ ^ 3 + r) / ℓ ^ 2 := by rw [hB']; field_simp [hℓ]
  have hM₁' : y₁ * (x₁ ^ 3 - 8 * B) = p * (ℓ ^ 2 * x₁ ^ 3 - 2 * r) / (2 * ℓ ^ 3) := by
    rw [hy₁', hB']; field_simp [hℓ]; ring
  have hM₂' : y₂ * (x₂ ^ 3 - 8 * B) = q * (ℓ ^ 2 * x₂ ^ 3 - 2 * r) / (2 * ℓ ^ 3) := by
    rw [hy₂', hB']; field_simp [hℓ]; ring
  rw [hy₃', hN₁', hN₂', hM₁', hM₂', hB']
  apply haux p q r s
  dsimp only [s, x₃, r, q, p]
  ring

private lemma alg_phiHat_comp_x (x y B : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (heq : y ^ 2 = x ^ 3 + B)
    (h4B : x ^ 3 + 4 * B ≠ 0) :
    let X := (x ^ 3 + 4 * B) / x ^ 2
    let x₂ := x * (x ^ 3 - 8 * B) / (4 * y ^ 2)
    let y₂ := (x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2) / (8 * y ^ 3)
    let ℓ₃ := (y₂ - y) / (-3 * x * (x ^ 3 + 4 * B) / (4 * y ^ 2))
    (X ^ 3 - 108 * B) / (9 * X ^ 2) = ℓ₃ ^ 2 - x₂ - x := by
  intro X x₂ y₂ ℓ₃
  have haux : ∀ (A : ℚ), A ≠ 0 →
      (4 * y ^ 2 * (A ^ 3 - 108 * B * x ^ 6) =
        (x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2 - 8 * y ^ 4) ^ 2 -
        9 * x ^ 3 * (x ^ 3 - 8 * B) * A ^ 2 - 36 * x ^ 3 * y ^ 2 * A ^ 2) →
      ((A / x ^ 2) ^ 3 - 108 * B) / (9 * (A / x ^ 2) ^ 2) =
        (((x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2) / (8 * y ^ 3) - y) /
          (-3 * x * A / (4 * y ^ 2))) ^ 2 -
        x * (x ^ 3 - 8 * B) / (4 * y ^ 2) - x := by
    intro A hA hp
    have hlhs : ((A / x ^ 2) ^ 3 - 108 * B) / (9 * (A / x ^ 2) ^ 2) =
        (4 * y ^ 2 * (A ^ 3 - 108 * B * x ^ 6)) / (36 * x ^ 2 * y ^ 2 * A ^ 2) := by
      field_simp [hx, hy, hA]; ring
    have hrhs : (((x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2) / (8 * y ^ 3) - y) /
          (-3 * x * A / (4 * y ^ 2))) ^ 2 -
        x * (x ^ 3 - 8 * B) / (4 * y ^ 2) - x =
        ((x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2 - 8 * y ^ 4) ^ 2 -
          9 * x ^ 3 * (x ^ 3 - 8 * B) * A ^ 2 - 36 * x ^ 3 * y ^ 2 * A ^ 2) /
          (36 * x ^ 2 * y ^ 2 * A ^ 2) := by
      field_simp [hx, hy, hA]; ring
    rw [hlhs, hrhs, hp]
  dsimp only [X, x₂, y₂, ℓ₃]
  apply haux (x ^ 3 + 4 * B) h4B
  rw [show B = y ^ 2 - x ^ 3 by linarith]
  ring

private lemma alg_phiHat_comp_y (x y B : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (heq : y ^ 2 = x ^ 3 + B)
    (h4B : x ^ 3 + 4 * B ≠ 0) :
    let X := (x ^ 3 + 4 * B) / x ^ 2
    let Y := y * (x ^ 3 - 8 * B) / x ^ 3
    let x₂ := x * (x ^ 3 - 8 * B) / (4 * y ^ 2)
    let y₂ := (x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2) / (8 * y ^ 3)
    let ℓ₃ := (y₂ - y) / (-3 * x * (x ^ 3 + 4 * B) / (4 * y ^ 2))
    Y * (X ^ 3 + 216 * B) / (27 * X ^ 3) = -(ℓ₃ * ((ℓ₃ ^ 2 - x₂ - x) - x₂) + y₂) := by
  intro X Y x₂ y₂ ℓ₃
  have hX3 : ℓ₃ ^ 2 - x₂ - x = (X ^ 3 - 108 * B) / (9 * X ^ 2) :=
    (alg_phiHat_comp_x x y B hx hy heq h4B).symm
  rw [hX3]
  have haux : ∀ (A : ℚ), A ≠ 0 →
      (8 * y ^ 4 * (x ^ 3 - 8 * B) * (A ^ 3 + 216 * B * x ^ 6) =
        (x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2 - 8 * y ^ 4) *
          (4 * y ^ 2 * (A ^ 3 - 108 * B * x ^ 6) - 9 * x ^ 3 * (x ^ 3 - 8 * B) * A ^ 2) -
        27 * x ^ 3 * (x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2) * A ^ 3) →
      (y * (x ^ 3 - 8 * B) / x ^ 3) * ((A / x ^ 2) ^ 3 + 216 * B) / (27 * (A / x ^ 2) ^ 3) =
        -((((x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2) / (8 * y ^ 3) - y) /
            (-3 * x * A / (4 * y ^ 2))) *
          (((A / x ^ 2) ^ 3 - 108 * B) / (9 * (A / x ^ 2) ^ 2) - x * (x ^ 3 - 8 * B) / (4 * y ^ 2)) +
          (x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2) / (8 * y ^ 3)) := by
    intro A hA hp
    have hlhs : (y * (x ^ 3 - 8 * B) / x ^ 3) * ((A / x ^ 2) ^ 3 + 216 * B) / (27 * (A / x ^ 2) ^ 3) =
        (8 * y ^ 4 * (x ^ 3 - 8 * B) * (A ^ 3 + 216 * B * x ^ 6)) /
          (216 * x ^ 3 * y ^ 3 * A ^ 3) := by
      field_simp [hx, hy, hA]; ring
    have hrhs : -((((x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2) / (8 * y ^ 3) - y) /
            (-3 * x * A / (4 * y ^ 2))) *
          (((A / x ^ 2) ^ 3 - 108 * B) / (9 * (A / x ^ 2) ^ 2) - x * (x ^ 3 - 8 * B) / (4 * y ^ 2)) +
          (x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2) / (8 * y ^ 3)) =
        ((x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2 - 8 * y ^ 4) *
            (4 * y ^ 2 * (A ^ 3 - 108 * B * x ^ 6) - 9 * x ^ 3 * (x ^ 3 - 8 * B) * A ^ 2) -
          27 * x ^ 3 * (x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2) * A ^ 3) /
          (216 * x ^ 3 * y ^ 3 * A ^ 3) := by
      field_simp [hx, hy, hA]; ring
    rw [hlhs, hrhs, hp]
  dsimp only [X, Y, x₂, y₂, ℓ₃]
  apply haux (x ^ 3 + 4 * B) h4B
  rw [show B = y ^ 2 - x ^ 3 by linarith]
  ring

/-- The 3-isogeny `φ_B : E_B → E_{-27B}`, `(x, y) ↦ ((x^3 + 4B)/x^2, y(x^3 - 8B)/x^3)`. -/
def phiFun (B : ℚ) (hB : B ≠ 0) : (curveB B).Point → (curveB (-27 * B)).Point
  | 0 => 0
  | .some x y h =>
    if hx : x = 0 then 0
    else .some ((x ^ 3 + 4 * B) / x ^ 2) (y * (x ^ 3 - 8 * B) / x ^ 3)
      ((curveB_nonsingular_iff (mul_ne_zero (by norm_num) hB) _ _).mpr (by
        have heq := (curveB_nonsingular_iff hB x y).mp h
        field_simp [hx]
        linear_combination (x ^ 3 - 8 * B) ^ 2 * heq))

lemma phiFun_zero (B : ℚ) (hB : B ≠ 0) : phiFun B hB 0 = 0 := rfl

lemma phiFun_neg (B : ℚ) (hB : B ≠ 0) (P : (curveB B).Point) :
    phiFun B hB (-P) = -phiFun B hB P := by
  cases P with
  | zero =>
    change phiFun B hB (-0) = -phiFun B hB 0
    simp [phiFun_zero]
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [phiFun]
    split_ifs with hx
    · simp
    · rw [WeierstrassCurve.Affine.Point.neg_some]
      apply point_some_eq rfl
      rw [curveB_negY, curveB_negY]
      ring

/-- Translating by a 3-torsion point `(0, y₀)` in `ker(φ_B)` leaves `φ_B` unchanged. -/
lemma phiFun_add_zeroX {B : ℚ} (hB : B ≠ 0) {y₀ : ℚ} (h₀ : (curveB B).Nonsingular 0 y₀)
    (P : (curveB B).Point) :
    phiFun B hB (P + .some 0 y₀ h₀) = phiFun B hB P := by
  have hy₀_sq : y₀ ^ 2 = B := by simpa using (curveB_nonsingular_iff hB 0 y₀).mp h₀
  have hy₀_ne : y₀ ≠ 0 := by intro h; rw [h] at hy₀_sq; simp at hy₀_sq; exact hB hy₀_sq.symm
  cases P with
  | zero =>
    change phiFun B hB (0 + .some 0 y₀ h₀) = phiFun B hB 0
    simp [phiFun]
  | some x y h =>
    have heq := (curveB_nonsingular_iff hB x y).mp h
    by_cases hx : x = 0
    · subst hx
      by_cases hy : y = -y₀
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [curveB_negY]; exact hy)]
        simp [phiFun]
      · rw [WeierstrassCurve.Affine.Point.add_some (by rintro ⟨-, h'⟩; rw [curveB_negY] at h'; exact hy h')]
        have hy_eq : y = y₀ := by
          have : (y - y₀) * (y + y₀) = 0 := by linear_combination heq - hy₀_sq
          rcases mul_eq_zero.mp this with h' | h'
          · linarith
          · exact absurd (by linarith) hy
        subst hy_eq
        have hax : (curveB B).addX 0 0 ((curveB B).slope 0 0 y y) = 0 := by
          rw [curveB_slope_of_Y_ne B 0 y hy₀_ne, curveB_addX]; ring
        simp only [phiFun, dif_pos hax, ↓reduceDIte]
    · have hxy : ¬(x = 0 ∧ y = (curveB B).negY 0 y₀) := fun h' => hx h'.1
      rw [WeierstrassCurve.Affine.Point.add_some hxy]
      have hℓ : (curveB B).slope x 0 y y₀ = (y - y₀) / x := by
        rw [curveB_slope_of_X_ne B x 0 y y₀ hx]; simp
      have hx₃_eq : (curveB B).addX x 0 ((curveB B).slope x 0 y y₀) = 2 * (B - y * y₀) / x ^ 2 := by
        rw [curveB_addX, hℓ]; field_simp; linear_combination heq + hy₀_sq
      have hBy : B - y * y₀ ≠ 0 := by
        intro h0
        have h1 : y * y₀ = B := by linarith
        have h2 : (y * y₀) ^ 2 = B ^ 2 := by rw [h1]
        have h3 : B * x ^ 3 = 0 := by linear_combination h2 - y ^ 2 * hy₀_sq - B * heq
        rcases mul_eq_zero.mp h3 with hB0 | hx3
        · exact hB hB0
        · exact hx (eq_zero_of_pow_eq_zero hx3)
      have hx₃_ne : (curveB B).addX x 0 ((curveB B).slope x 0 y y₀) ≠ 0 := by
        rw [hx₃_eq]; exact div_ne_zero (mul_ne_zero (by norm_num) hBy) (pow_ne_zero 2 hx)
      have hy₃_eq : (curveB B).addY x 0 y ((curveB B).slope x 0 y y₀) =
          (-4 * B * y + 4 * B * y₀ + x ^ 3 * y₀) / x ^ 3 := by
        rw [curveB_addY, hℓ]
        field_simp
        rw [show B = y₀ ^ 2 from hy₀_sq.symm, show x ^ 3 = y ^ 2 - y₀ ^ 2 by linarith]
        ring
      simp only [phiFun, dif_neg hx, dif_neg hx₃_ne]
      apply point_some_eq
      · rw [hx₃_eq]; exact alg_add_zeroX_x x y y₀ B hx heq hy₀_sq hBy
      · rw [hx₃_eq, hy₃_eq]; exact alg_add_zeroX_y x y y₀ B hx heq hy₀_sq hBy

/-- Doubling compatibility for `φ_B`. -/
lemma phiFun_double {B : ℚ} (hB : B ≠ 0) {x y : ℚ} (h : (curveB B).Nonsingular x y) :
    phiFun B hB (.some x y h + .some x y h) = phiFun B hB (.some x y h) + phiFun B hB (.some x y h) := by
  have heq := (curveB_nonsingular_iff hB x y).mp h
  by_cases hx : x = 0
  · subst hx
    rw [phiFun_add_zeroX hB h (.some 0 y h)]
    simp [phiFun]
  · by_cases hy : y = 0
    · subst hy
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [curveB_negY]; ring)]
      simp only [phiFun, dif_neg hx, zero_mul, zero_div]
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [curveB_negY]; ring)]
    · have hxy : ¬(x = x ∧ y = (curveB B).negY x y) := by
        rintro ⟨-, h'⟩; rw [curveB_negY] at h'; exact hy (by linarith)
      rw [WeierstrassCurve.Affine.Point.add_some hxy]
      have hℓ : (curveB B).slope x x y y = (3 * x ^ 2) / (2 * y) := curveB_slope_of_Y_ne B x y hy
      have hx₂ : (curveB B).addX x x ((curveB B).slope x x y y) =
          x * (x ^ 3 - 8 * B) / (4 * y ^ 2) := by
        rw [curveB_addX, hℓ]; field_simp; rw [show B = y ^ 2 - x ^ 3 by linarith]; ring
      have hy₂ : (curveB B).addY x x y ((curveB B).slope x x y y) =
          (x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2) / (8 * y ^ 3) := by
        rw [curveB_addY, hℓ]; field_simp; rw [show B = y ^ 2 - x ^ 3 by linarith]; ring
      by_cases hx8 : x ^ 3 - 8 * B = 0
      · have hx₂0 : (curveB B).addX x x ((curveB B).slope x x y y) = 0 := by
          rw [hx₂, hx8]; simp
        simp only [phiFun, dif_neg hx, dif_pos hx₂0, hx8, mul_zero, zero_div]
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [curveB_negY]; ring)]
      · have hx₂_ne : (curveB B).addX x x ((curveB B).slope x x y y) ≠ 0 := by
          rw [hx₂]; exact div_ne_zero (mul_ne_zero hx hx8) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy))
        have hY_ne : y * (x ^ 3 - 8 * B) / x ^ 3 ≠ 0 :=
          div_ne_zero (mul_ne_zero hy hx8) (pow_ne_zero 3 hx)
        have hXY : ¬((x ^ 3 + 4 * B) / x ^ 2 = (x ^ 3 + 4 * B) / x ^ 2 ∧
            y * (x ^ 3 - 8 * B) / x ^ 3 =
              (curveB (-27 * B)).negY ((x ^ 3 + 4 * B) / x ^ 2) (y * (x ^ 3 - 8 * B) / x ^ 3)) := by
          rintro ⟨-, h'⟩; rw [curveB_negY] at h'; exact hY_ne (by linarith)
        simp only [phiFun, dif_neg hx, dif_neg hx₂_ne]
        rw [WeierstrassCurve.Affine.Point.add_some hXY]
        have hΛ : (curveB (-27 * B)).slope ((x ^ 3 + 4 * B) / x ^ 2) ((x ^ 3 + 4 * B) / x ^ 2)
            (y * (x ^ 3 - 8 * B) / x ^ 3) (y * (x ^ 3 - 8 * B) / x ^ 3) =
            3 * (x ^ 3 + 4 * B) ^ 2 / (2 * x * y * (x ^ 3 - 8 * B)) := by
          rw [curveB_slope_of_Y_ne (-27 * B) _ _ hY_ne]
          field_simp
        apply point_some_eq
        · rw [hx₂, curveB_addX, hΛ]; exact alg_double_x x y B hx hy heq hx8
        · rw [hx₂, hy₂, curveB_addY, hΛ]; exact alg_double_y x y B hx hy heq hx8

/-- If `φ_B(P₁)` and `φ_B(P₂)` have equal x-coordinate with `x₁ ≠ x₂` and `x₁, x₂ ≠ 0`,
then `P₁ + P₂` or `P₁ - P₂` has x-coordinate `0`. -/
lemma eq_or_sub_zeroX_of_phiFun_x_eq {B : ℚ} (hB : B ≠ 0) {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : (curveB B).Nonsingular x₁ y₁) (h₂ : (curveB B).Nonsingular x₂ y₂)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hxne : x₁ ≠ x₂)
    (hpx : (x₁ ^ 3 + 4 * B) / x₁ ^ 2 = (x₂ ^ 3 + 4 * B) / x₂ ^ 2) :
    ∃ y₀ : ℚ, ∃ h₀ : (curveB B).Nonsingular 0 y₀,
      (.some x₁ y₁ h₁ : (curveB B).Point) + .some x₂ y₂ h₂ = .some 0 y₀ h₀ ∨
      (.some x₁ y₁ h₁ : (curveB B).Point) + (-.some x₂ y₂ h₂) = .some 0 y₀ h₀ := by
  have heq₁ := (curveB_nonsingular_iff hB x₁ y₁).mp h₁
  have heq₂ := (curveB_nonsingular_iff hB x₂ y₂).mp h₂
  have hrel : x₁ ^ 2 * x₂ ^ 2 = 4 * B * (x₁ + x₂) := by
    have hmul : (x₁ ^ 3 + 4 * B) * x₂ ^ 2 = x₁ ^ 2 * (x₂ ^ 3 + 4 * B) := by
      have := hpx; field_simp at this; exact this
    have hfac : (x₁ - x₂) * (x₁ ^ 2 * x₂ ^ 2 - 4 * B * (x₁ + x₂)) = 0 := by linear_combination hmul
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd (by linarith) hxne
    · linarith
  have hprod : ((y₁ - y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2) *
      ((y₁ + y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2) = 0 := by
    have h1 : (y₁ ^ 2 + y₂ ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2) ^ 2 - 4 * y₁ ^ 2 * y₂ ^ 2 =
        ((y₁ - y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2) *
        ((y₁ + y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2) := by ring
    rw [← h1, heq₁, heq₂]
    linear_combination (x₁ - x₂) ^ 2 * hrel
  rcases mul_eq_zero.mp hprod with hminus | hplus
  · have hxy : ¬(x₁ = x₂ ∧ y₁ = (curveB B).negY x₂ y₂) := fun h' => hxne h'.1
    have haddX : (curveB B).addX x₁ x₂ ((curveB B).slope x₁ x₂ y₁ y₂) = 0 := by
      rw [curveB_addX, curveB_slope_of_X_ne B x₁ x₂ y₁ y₂ hxne]
      have hxne' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxne
      field_simp; linear_combination hminus
    refine ⟨(curveB B).addY x₁ x₂ y₁ ((curveB B).slope x₁ x₂ y₁ y₂), ?_, Or.inl ?_⟩
    · rw [← haddX]; exact WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
    · rw [WeierstrassCurve.Affine.Point.add_some hxy]
      exact point_some_eq haddX rfl
  · have hxy : ¬(x₁ = x₂ ∧ y₁ = (curveB B).negY x₂ ((curveB B).negY x₂ y₂)) := fun h' => hxne h'.1
    have haddX : (curveB B).addX x₁ x₂ ((curveB B).slope x₁ x₂ y₁ ((curveB B).negY x₂ y₂)) = 0 := by
      rw [curveB_addX, curveB_slope_of_X_ne B x₁ x₂ y₁ _ hxne, curveB_negY]
      have hxne' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxne
      field_simp; linear_combination hplus
    have h₂' : (curveB B).Nonsingular x₂ ((curveB B).negY x₂ y₂) :=
      (WeierstrassCurve.Affine.nonsingular_neg x₂ y₂).mpr h₂
    refine ⟨(curveB B).addY x₁ x₂ y₁ ((curveB B).slope x₁ x₂ y₁ ((curveB B).negY x₂ y₂)), ?_, Or.inr ?_⟩
    · rw [← haddX]
      exact WeierstrassCurve.Affine.nonsingular_add h₁ h₂' hxy
    · rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.add_some hxy]
      exact point_some_eq haddX rfl

/-- The 3-isogeny `φ_B : E_B →+ E_{-27B}` as a group homomorphism. -/
def phiHom (B : ℚ) (hB : B ≠ 0) : (curveB B).Point →+ (curveB (-27 * B)).Point where
  toFun := phiFun B hB
  map_zero' := rfl
  map_add' P Q := by
    cases P with
    | zero =>
      change phiFun B hB (0 + Q) = phiFun B hB 0 + phiFun B hB Q
      simp [phiFun_zero]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        change phiFun B hB (.some x₁ y₁ h₁ + 0) = phiFun B hB (.some x₁ y₁ h₁) + phiFun B hB 0
        simp [phiFun_zero]
      | some x₂ y₂ h₂ =>
        by_cases hx₁ : x₁ = 0
        · subst hx₁
          rw [add_comm, phiFun_add_zeroX hB h₁ (.some x₂ y₂ h₂)]
          simp [phiFun]
        · by_cases hx₂ : x₂ = 0
          · subst hx₂
            rw [phiFun_add_zeroX hB h₂ (.some x₁ y₁ h₁)]
            simp [phiFun]
          · by_cases hxne : x₁ = x₂
            · subst hxne
              have heq₁ := (curveB_nonsingular_iff hB x₁ y₁).mp h₁
              have heq₂ := (curveB_nonsingular_iff hB x₁ y₂).mp h₂
              have hfac : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination heq₁ - heq₂
              rcases mul_eq_zero.mp hfac with hy_eq | hy_neg
              · have hy : y₁ = y₂ := by linarith
                subst hy
                exact phiFun_double hB h₁
              · have hy : y₁ = (curveB B).negY x₁ y₂ := by rw [curveB_negY]; linarith
                have hPneg : (.some x₁ y₁ h₁ : (curveB B).Point) = -.some x₁ y₂ h₂ := by
                  rw [WeierstrassCurve.Affine.Point.neg_some]
                  exact point_some_eq rfl hy
                rw [hPneg, neg_add_cancel, phiFun_neg, neg_add_cancel]; rfl
            · by_cases hpx : (x₁ ^ 3 + 4 * B) / x₁ ^ 2 = (x₂ ^ 3 + 4 * B) / x₂ ^ 2
              · obtain ⟨y₀, h₀, hsum | hdiff⟩ :=
                  eq_or_sub_zeroX_of_phiFun_x_eq hB h₁ h₂ hx₁ hx₂ hxne hpx
                · rw [hsum]
                  have hQ : (.some x₂ y₂ h₂ : (curveB B).Point) = -.some x₁ y₁ h₁ + .some 0 y₀ h₀ := by
                    rw [← hsum]; abel
                  rw [hQ, phiFun_add_zeroX hB h₀, phiFun_neg, add_neg_cancel]
                  simp [phiFun]
                · have hP : (.some x₁ y₁ h₁ : (curveB B).Point) = .some x₂ y₂ h₂ + .some 0 y₀ h₀ := by
                    rw [← hdiff]; abel
                  have hsum_eq : (.some x₂ y₂ h₂ + .some 0 y₀ h₀ : (curveB B).Point) + .some x₂ y₂ h₂ =
                      (.some x₂ y₂ h₂ + .some x₂ y₂ h₂) + .some 0 y₀ h₀ := by abel
                  rw [hP, hsum_eq, phiFun_add_zeroX hB h₀, phiFun_add_zeroX hB h₀]
                  exact phiFun_double hB h₂
              · have hxy : ¬(x₁ = x₂ ∧ y₁ = (curveB B).negY x₂ y₂) := fun h' => hxne h'.1
                rw [WeierstrassCurve.Affine.Point.add_some hxy]
                let ℓ := (curveB B).slope x₁ x₂ y₁ y₂
                have hℓ_def : ℓ = (y₁ - y₂) / (x₁ - x₂) := curveB_slope_of_X_ne B x₁ x₂ y₁ y₂ hxne
                have heq₁ := (curveB_nonsingular_iff hB x₁ y₁).mp h₁
                have heq₂ := (curveB_nonsingular_iff hB x₂ y₂).mp h₂
                have hℓ_ne : ℓ ≠ 0 := by
                  intro h0
                  rw [hℓ_def] at h0
                  have hy12 : y₁ = y₂ := by
                    have := (div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hxne)
                    linarith
                  have hx3' : x₁ ^ 3 = x₂ ^ 3 := by rw [hy12] at heq₁; linarith
                  exact hxne (rat_cube_injective hx3')
                have hy₂_eq : y₂ = y₁ - ℓ * (x₁ - x₂) := by
                  rw [hℓ_def]; have := sub_ne_zero.mpr hxne; field_simp; ring
                have hy₁_eq : y₁ = (ℓ ^ 2 * (x₁ - x₂) + x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) / (2 * ℓ) := by
                  have h1 : (y₁ - ℓ * (x₁ - x₂)) ^ 2 - x₂ ^ 3 = y₁ ^ 2 - x₁ ^ 3 := by
                    rw [← hy₂_eq]; linarith
                  have h2 : (x₁ - x₂) * (2 * ℓ * y₁ - (ℓ ^ 2 * (x₁ - x₂) + x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2)) = 0 := by
                    linear_combination -h1
                  have h3 : 2 * ℓ * y₁ = ℓ ^ 2 * (x₁ - x₂) + x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 := by
                    have := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hxne)
                    linarith
                  field_simp; linarith
                have hB_eq : B = y₁ ^ 2 - x₁ ^ 3 := by linarith
                by_cases hx₃ : (curveB B).addX x₁ x₂ ℓ = 0
                · exfalso
                  rw [curveB_addX] at hx₃
                  have hℓ2 : ℓ ^ 2 = x₁ + x₂ := by linarith
                  have hhy₁ : y₁ = (2 * x₁ ^ 2 + x₁ * x₂) / (2 * ℓ) := by
                    rw [hy₁_eq, hℓ2]; field_simp; ring
                  have h4B_eq : 4 * B * (x₁ + x₂) = x₁ ^ 2 * x₂ ^ 2 := by
                    rw [hB_eq, hhy₁]; field_simp
                    rw [show ℓ ^ 2 = x₁ + x₂ from hℓ2]; ring
                  apply hpx
                  field_simp
                  linear_combination -(x₁ - x₂) * h4B_eq
                · have hx₃' : ℓ ^ 2 - x₁ - x₂ ≠ 0 := by rwa [curveB_addX] at hx₃
                  have hx₃_goal : (curveB B).addX x₁ x₂ ((curveB B).slope x₁ x₂ y₁ y₂) ≠ 0 := hx₃
                  have haddX_val : (curveB B).addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := curveB_addX B x₁ x₂ ℓ
                  have haddY_val : (curveB B).addY x₁ x₂ y₁ ℓ =
                      -(ℓ * ((ℓ ^ 2 - x₁ - x₂) - x₁) + y₁) := curveB_addY B x₁ x₂ y₁ ℓ
                  have hΛ : (curveB (-27 * B)).slope
                      ((x₁ ^ 3 + 4 * B) / x₁ ^ 2) ((x₂ ^ 3 + 4 * B) / x₂ ^ 2)
                      (y₁ * (x₁ ^ 3 - 8 * B) / x₁ ^ 3) (y₂ * (x₂ ^ 3 - 8 * B) / x₂ ^ 3) =
                      ((y₁ * (x₁ ^ 3 - 8 * B) / x₁ ^ 3) - (y₂ * (x₂ ^ 3 - 8 * B) / x₂ ^ 3)) /
                      ((x₁ ^ 3 + 4 * B) / x₁ ^ 2 - (x₂ ^ 3 + 4 * B) / x₂ ^ 2) :=
                    curveB_slope_of_X_ne (-27 * B) _ _ _ _ hpx
                  have hcx : (((curveB B).addX x₁ x₂ ℓ) ^ 3 + 4 * B) / ((curveB B).addX x₁ x₂ ℓ) ^ 2 =
                      (curveB (-27 * B)).addX ((x₁ ^ 3 + 4 * B) / x₁ ^ 2) ((x₂ ^ 3 + 4 * B) / x₂ ^ 2)
                        ((curveB (-27 * B)).slope ((x₁ ^ 3 + 4 * B) / x₁ ^ 2) ((x₂ ^ 3 + 4 * B) / x₂ ^ 2)
                          (y₁ * (x₁ ^ 3 - 8 * B) / x₁ ^ 3) (y₂ * (x₂ ^ 3 - 8 * B) / x₂ ^ 3)) := by
                    rw [haddX_val, curveB_addX, hΛ]
                    have h := alg_add_ne_x x₁ x₂ ℓ hx₁ hx₂ hℓ_ne hx₃'
                    simp only [← hy₁_eq, ← hy₂_eq, ← hB_eq] at h
                    exact h hpx
                  have hcy : (curveB B).addY x₁ x₂ y₁ ℓ * (((curveB B).addX x₁ x₂ ℓ) ^ 3 - 8 * B) /
                        ((curveB B).addX x₁ x₂ ℓ) ^ 3 =
                      (curveB (-27 * B)).addY ((x₁ ^ 3 + 4 * B) / x₁ ^ 2) ((x₂ ^ 3 + 4 * B) / x₂ ^ 2)
                        (y₁ * (x₁ ^ 3 - 8 * B) / x₁ ^ 3)
                        ((curveB (-27 * B)).slope ((x₁ ^ 3 + 4 * B) / x₁ ^ 2) ((x₂ ^ 3 + 4 * B) / x₂ ^ 2)
                          (y₁ * (x₁ ^ 3 - 8 * B) / x₁ ^ 3) (y₂ * (x₂ ^ 3 - 8 * B) / x₂ ^ 3)) := by
                    rw [haddX_val, haddY_val, curveB_addY, hΛ]
                    have h := alg_add_ne_y x₁ x₂ ℓ hx₁ hx₂ hℓ_ne hx₃'
                    simp only [← hy₁_eq, ← hy₂_eq, ← hB_eq] at h
                    exact h hpx
                  simp only [phiFun, dif_neg hx₁, dif_neg hx₂, dif_neg hx₃_goal]
                  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hpx]
                  exact point_some_eq hcx hcy

/-- Scaling isomorphism `(X, Y) ↦ (X / 9, Y / 27)` from `E_{-27 * (-27 * B)}` to `E_B`. -/
def unscaleFun (B : ℚ) (hB : B ≠ 0) :
    (curveB (-27 * (-27 * B))).Point → (curveB B).Point
  | 0 => 0
  | .some X Y h =>
    .some (X / 9) (Y / 27) ((curveB_nonsingular_iff hB _ _).mpr (by
      have heq := (curveB_nonsingular_iff (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hB)) X Y).mp h
      linear_combination heq / 729))

def unscaleHom (B : ℚ) (hB : B ≠ 0) :
    (curveB (-27 * (-27 * B))).Point →+ (curveB B).Point where
  toFun := unscaleFun B hB
  map_zero' := rfl
  map_add' P Q := by
    have h729B : -27 * (-27 * B) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hB)
    cases P with
    | zero =>
      change unscaleFun B hB (0 + Q) = unscaleFun B hB 0 + unscaleFun B hB Q
      simp [unscaleFun]
    | some X₁ Y₁ h₁ =>
      cases Q with
      | zero =>
        change unscaleFun B hB (.some X₁ Y₁ h₁ + 0) = unscaleFun B hB (.some X₁ Y₁ h₁) + unscaleFun B hB 0
        simp [unscaleFun]
      | some X₂ Y₂ h₂ =>
        by_cases hxy : X₁ = X₂ ∧ Y₁ = (curveB (-27 * (-27 * B))).negY X₂ Y₂
        · rcases hxy with ⟨rfl, hY⟩
          rw [curveB_negY] at hY
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [curveB_negY]; exact hY)]
          simp only [unscaleFun]
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [curveB_negY]; rw [hY]; ring)]
        · have hxy' : ¬(X₁ / 9 = X₂ / 9 ∧ Y₁ / 27 = (curveB B).negY (X₂ / 9) (Y₂ / 27)) := by
            rintro ⟨hX, hY⟩
            rw [curveB_negY] at hY
            apply hxy
            exact ⟨by linarith, by rw [curveB_negY]; linarith⟩
          rw [WeierstrassCurve.Affine.Point.add_some hxy]
          simp only [unscaleFun]
          rw [WeierstrassCurve.Affine.Point.add_some hxy']
          have hslope : (curveB B).slope (X₁ / 9) (X₂ / 9) (Y₁ / 27) (Y₂ / 27) =
              (curveB (-27 * (-27 * B))).slope X₁ X₂ Y₁ Y₂ / 3 := by
            by_cases hX : X₁ = X₂
            · subst hX
              have hY : Y₁ ≠ -Y₂ := fun h => hxy ⟨rfl, by rw [curveB_negY]; exact h⟩
              have heq₁ := (curveB_nonsingular_iff h729B X₁ Y₁).mp h₁
              have heq₂ := (curveB_nonsingular_iff h729B X₁ Y₂).mp h₂
              have hYeq : Y₁ = Y₂ := by
                have : (Y₁ - Y₂) * (Y₁ + Y₂) = 0 := by linear_combination heq₁ - heq₂
                rcases mul_eq_zero.mp this with h | h
                · linarith
                · exact absurd (by linarith) hY
              subst hYeq
              have hY0 : Y₁ ≠ 0 := fun h => hY (by linarith)
              rw [curveB_slope_of_Y_ne (-27 * (-27 * B)) X₁ Y₁ hY0,
                curveB_slope_of_Y_ne B (X₁ / 9) (Y₁ / 27) (by intro h; exact hY0 (by linarith))]
              field_simp; ring
            · have hX' : X₁ / 9 ≠ X₂ / 9 := fun h => hX (by linarith)
              rw [curveB_slope_of_X_ne (-27 * (-27 * B)) X₁ X₂ Y₁ Y₂ hX,
                curveB_slope_of_X_ne B _ _ _ _ hX']
              field_simp; ring
          apply point_some_eq
          · rw [curveB_addX, curveB_addX, hslope]; ring
          · rw [curveB_addY, curveB_addY, hslope]; ring

/-- The dual 3-isogeny `φ̂_B : E_{-27B} →+ E_B`, `(X, Y) ↦ ((X^3 - 108B)/(9 X^2), Y(X^3 + 216B)/(27 X^3))`. -/
def phiHatHom (B : ℚ) (hB : B ≠ 0) : (curveB (-27 * B)).Point →+ (curveB B).Point :=
  (unscaleHom B hB).comp (phiHom (-27 * B) (mul_ne_zero (by norm_num) hB))

lemma phiHatHom_apply_some {B : ℚ} (hB : B ≠ 0) {X Y : ℚ} (h : (curveB (-27 * B)).Nonsingular X Y)
    (hX : X ≠ 0) :
    phiHatHom B hB (.some X Y h) =
      .some ((X ^ 3 - 108 * B) / (9 * X ^ 2)) (Y * (X ^ 3 + 216 * B) / (27 * X ^ 3))
        ((curveB_nonsingular_iff hB _ _).mpr (by
          have heq := (curveB_nonsingular_iff (mul_ne_zero (by norm_num) hB) X Y).mp h
          field_simp [hX]
          rw [show Y ^ 2 = X ^ 3 + -27 * B from heq]
          ring)) := by
  change unscaleFun B hB (phiFun (-27 * B) (mul_ne_zero (by norm_num) hB) (.some X Y h)) = _
  simp only [phiFun, dif_neg hX, unscaleFun]
  apply point_some_eq <;> ring

lemma phiHatHom_apply_zeroX {B : ℚ} (hB : B ≠ 0) {Y : ℚ} (h : (curveB (-27 * B)).Nonsingular 0 Y) :
    phiHatHom B hB (.some 0 Y h) = 0 := by
  change unscaleFun B hB (phiFun (-27 * B) (mul_ne_zero (by norm_num) hB) (.some 0 Y h)) = 0
  simp [phiFun, unscaleFun]

/-- `φ̂_B (φ_B P) = 3 • P` for all `P ∈ E_B(ℚ)`. -/
lemma phiHat_comp_phi {B : ℚ} (hB : B ≠ 0) (P : (curveB B).Point) :
    phiHatHom B hB (phiHom B hB P) = 3 • P := by
  rw [show (3 : ℕ) • P = P + P + P by abel]
  cases P with
  | zero =>
    change phiHatHom B hB (phiHom B hB 0) = 0 + 0 + 0
    simp
  | some x y h =>
    have heq := (curveB_nonsingular_iff hB x y).mp h
    by_cases hx : x = 0
    · subst hx
      have hy0 : y ≠ 0 := by intro h0; rw [h0] at heq; simp at heq; exact hB heq.symm
      have hxy : ¬((0 : ℚ) = 0 ∧ y = (curveB B).negY 0 y) := by
        rintro ⟨-, h'⟩; rw [curveB_negY] at h'; exact hy0 (by linarith)
      have h2x : (curveB B).addX 0 0 ((curveB B).slope 0 0 y y) = 0 := by
        rw [curveB_slope_of_Y_ne B 0 y hy0, curveB_addX]; ring
      have h2y : (curveB B).addY 0 0 y ((curveB B).slope 0 0 y y) = (curveB B).negY 0 y := by
        rw [curveB_slope_of_Y_ne B 0 y hy0, curveB_addY, curveB_negY]; ring
      have h2P : (.some 0 y h : (curveB B).Point) + .some 0 y h = -.some 0 y h := by
        rw [WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.neg_some]
        exact point_some_eq h2x h2y
      rw [h2P, neg_add_cancel]
      change phiHatHom B hB (phiFun B hB (.some 0 y h)) = 0
      simp [phiFun]
    · by_cases hy : y = 0
      · subst hy
        have h2P : (.some x 0 h : (curveB B).Point) + .some x 0 h = 0 :=
          WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [curveB_negY]; ring)
        rw [h2P, zero_add]
        have hx3B : x ^ 3 = -B := by linarith [show (0 : ℚ) ^ 2 = 0 by ring]
        have hX_ne : (x ^ 3 + 4 * B) / x ^ 2 ≠ 0 := by
          rw [hx3B]; exact div_ne_zero (by intro h0; exact hB (by linarith)) (pow_ne_zero 2 hx)
        change phiHatHom B hB (phiFun B hB (.some x 0 h)) = .some x 0 h
        simp only [phiFun, dif_neg hx, zero_mul, zero_div]
        rw [phiHatHom_apply_some hB _ hX_ne]
        apply point_some_eq
        · rw [show B = -x ^ 3 by linarith]; field_simp [hx]; ring
        · ring
      · have hxy : ¬(x = x ∧ y = (curveB B).negY x y) := by
          rintro ⟨-, h'⟩; rw [curveB_negY] at h'; exact hy (by linarith)
        have hℓ : (curveB B).slope x x y y = 3 * x ^ 2 / (2 * y) := curveB_slope_of_Y_ne B x y hy
        have hx₂ : (curveB B).addX x x ((curveB B).slope x x y y) =
            x * (x ^ 3 - 8 * B) / (4 * y ^ 2) := by
          rw [curveB_addX, hℓ]; field_simp; rw [show B = y ^ 2 - x ^ 3 by linarith]; ring
        have hy₂ : (curveB B).addY x x y ((curveB B).slope x x y y) =
            (x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2) / (8 * y ^ 3) := by
          rw [curveB_addY, hℓ]; field_simp; rw [show B = y ^ 2 - x ^ 3 by linarith]; ring
        have hx₂_sub : (curveB B).addX x x ((curveB B).slope x x y y) - x =
            -3 * x * (x ^ 3 + 4 * B) / (4 * y ^ 2) := by
          rw [hx₂]; field_simp; rw [show B = y ^ 2 - x ^ 3 by linarith]; ring
        by_cases h4B : x ^ 3 + 4 * B = 0
        · have hX0 : (x ^ 3 + 4 * B) / x ^ 2 = 0 := by rw [h4B]; simp
          have hx₂_eq_x : (curveB B).addX x x ((curveB B).slope x x y y) = x := by
            have h0 : (curveB B).addX x x ((curveB B).slope x x y y) - x = 0 := by
              rw [hx₂_sub, h4B]; simp
            linarith
          have hy₂_eq_ny : (curveB B).addY x x y ((curveB B).slope x x y y) = (curveB B).negY x y := by
            rw [hy₂, curveB_negY]
            have hB' : B = -x ^ 3 / 4 := by linarith
            have hy2' : y ^ 2 = 3 * x ^ 3 / 4 := by linarith
            field_simp
            rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2', hB']; ring
          rw [WeierstrassCurve.Affine.Point.add_some hxy,
            WeierstrassCurve.Affine.Point.add_of_Y_eq hx₂_eq_x hy₂_eq_ny]
          change phiHatHom B hB (phiFun B hB (.some x y h)) = 0
          simp only [phiFun, dif_neg hx]
          have hns0 : (curveB (-27 * B)).Nonsingular 0 (y * (x ^ 3 - 8 * B) / x ^ 3) := by
            rw [← hX0]; exact (curveB_nonsingular_iff (mul_ne_zero (by norm_num) hB) _ _).mpr (by
              field_simp [hx]; linear_combination (x ^ 3 - 8 * B) ^ 2 * heq)
          rw [point_some_eq hX0 rfl (h₂ := hns0), phiHatHom_apply_zeroX hB]
        · have hX_ne : (x ^ 3 + 4 * B) / x ^ 2 ≠ 0 := div_ne_zero h4B (pow_ne_zero 2 hx)
          have hx₂_ne_x : (curveB B).addX x x ((curveB B).slope x x y y) ≠ x := by
            intro h0
            have h1 := hx₂_sub
            rw [sub_eq_zero.mpr h0] at h1
            have hnum : -3 * x * (x ^ 3 + 4 * B) = 0 :=
              (div_eq_zero_iff.mp h1.symm).resolve_right
                (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy))
            rcases mul_eq_zero.mp hnum with h1 | h1
            · exact hx (by linarith)
            · exact h4B h1
          rw [WeierstrassCurve.Affine.Point.add_some hxy,
            WeierstrassCurve.Affine.Point.add_of_X_ne hx₂_ne_x]
          change phiHatHom B hB (phiFun B hB (.some x y h)) = _
          simp only [phiFun, dif_neg hx]
          rw [phiHatHom_apply_some hB _ hX_ne]
          have hℓ₃ : (curveB B).slope ((curveB B).addX x x ((curveB B).slope x x y y)) x
              ((curveB B).addY x x y ((curveB B).slope x x y y)) y =
              ((curveB B).addY x x y ((curveB B).slope x x y y) - y) /
              ((curveB B).addX x x ((curveB B).slope x x y y) - x) :=
            curveB_slope_of_X_ne B _ x _ y hx₂_ne_x
          apply point_some_eq
          · rw [curveB_addX, hℓ₃, hx₂_sub, hx₂, hy₂]
            exact alg_phiHat_comp_x x y B hx hy heq h4B
          · rw [curveB_addY, hℓ₃, hx₂_sub, hx₂, hy₂]
            exact alg_phiHat_comp_y x y B hx hy heq h4B

/- ## Section 2: Explicit 3-isogeny descent homomorphism `α_B` and `ker(α_B) ≤ im(φ̂_B)` -/

/-- Subgroup of cubes in `Kˣ`. -/
def cubesSubgroup (K : Type*) [Field K] : Subgroup Kˣ :=
  (powMonoidHom 3 : Kˣ →* Kˣ).range

/-- Quotient `Kˣ / (Kˣ)³`. -/
abbrev ModCubes (K : Type*) [Field K] := Kˣ ⧸ cubesSubgroup K

lemma modCubes_eq_one_iff {K : Type*} [Field K] (u : Kˣ) :
    (QuotientGroup.mk u : ModCubes K) = 1 ↔ u ∈ cubesSubgroup K := by
  change QuotientGroup.mk' (cubesSubgroup K) u = 1 ↔ _
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']

lemma mk_cube_eq_one {K : Type*} [Field K] (u : Kˣ) :
    (QuotientGroup.mk (u ^ 3) : ModCubes K) = 1 :=
  (modCubes_eq_one_iff _).mpr ⟨u, rfl⟩

lemma mk_eq_one_of_val_eq_cube {K : Type*} [Field K] (u : Kˣ) {b : K} (hb : b ≠ 0)
    (h : (u : K) = b ^ 3) :
    (QuotientGroup.mk u : ModCubes K) = 1 := by
  have hu : u = (Units.mk0 b hb) ^ 3 := by
    ext; simpa using h
  rw [hu]
  exact mk_cube_eq_one _

private lemma two_ne_zero_of_algQ {K : Type*} [Field K] [Algebra ℚ K] : (2 : K) ≠ 0 := by
  have h : (2 : K) = algebraMap ℚ K 2 := by simp
  rw [h]
  exact (map_ne_zero_iff (algebraMap ℚ K) (RingHom.injective _)).mpr (by norm_num)

private lemma neg_one_ne_zero_of_algQ {K : Type*} [Field K] [Algebra ℚ K] : (-1 : K) ≠ 0 := by
  exact neg_ne_zero.mpr one_ne_zero

private lemma delta_ne_zero {B : ℚ} (hB : B ≠ 0) {K : Type*} [Field K] [Algebra ℚ K]
    (δ : K) (hδ : δ ^ 2 = algebraMap ℚ K B) : δ ≠ 0 := by
  intro h0
  rw [h0, zero_pow (by norm_num)] at hδ
  exact hB ((map_eq_zero_iff (algebraMap ℚ K) (RingHom.injective _)).mp hδ.symm)

open Classical in
/-- Raw representative `α(P) ∈ Kˣ` for `P ∈ E_B(ℚ)` given `δ ∈ K` with `δ² = B`. -/
noncomputable def alphaVal {B : ℚ} (hB : B ≠ 0) {K : Type*} [Field K] [Algebra ℚ K]
    (δ : K) (hδ : δ ^ 2 = algebraMap ℚ K B) : (curveB B).Point → Kˣ
  | 0 => 1
  | .some _ y _ =>
    if hy : algebraMap ℚ K y = δ then
      Units.mk0 (2 * δ)⁻¹ (inv_ne_zero (mul_ne_zero two_ne_zero_of_algQ (delta_ne_zero hB δ hδ)))
    else
      Units.mk0 (algebraMap ℚ K y - δ) (sub_ne_zero.mpr hy)

lemma alphaVal_zero {B : ℚ} (hB : B ≠ 0) {K : Type*} [Field K] [Algebra ℚ K]
    (δ : K) (hδ : δ ^ 2 = algebraMap ℚ K B) : alphaVal hB δ hδ 0 = 1 := rfl

lemma alphaVal_neg {B : ℚ} (hB : B ≠ 0) {K : Type*} [Field K] [Algebra ℚ K]
    (δ : K) (hδ : δ ^ 2 = algebraMap ℚ K B) (P : (curveB B).Point) :
    (QuotientGroup.mk (alphaVal hB δ hδ (-P)) : ModCubes K) =
      (QuotientGroup.mk (alphaVal hB δ hδ P) : ModCubes K)⁻¹ := by
  have hδ0 : δ ≠ 0 := delta_ne_zero hB δ hδ
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_algQ
  rw [eq_inv_iff_mul_eq_one, ← QuotientGroup.mk_mul]
  cases P with
  | zero =>
    change (QuotientGroup.mk (alphaVal hB δ hδ (-0) * alphaVal hB δ hδ 0) : ModCubes K) = 1
    simp [alphaVal_zero]
  | some x y h =>
    have heq := (curveB_nonsingular_iff hB x y).mp h
    rw [WeierstrassCurve.Affine.Point.neg_some]
    by_cases hy : algebraMap ℚ K y = δ
    · have hny : algebraMap ℚ K ((curveB B).negY x y) ≠ δ := by
        rw [curveB_negY, map_neg, hy]; intro h'
        have : (2 : K) * δ = 0 := by linear_combination -h'
        exact hδ0 ((mul_eq_zero.mp this).resolve_left h2K)
      apply mk_eq_one_of_val_eq_cube _ neg_one_ne_zero_of_algQ
      rw [Units.val_mul]
      have h1 : (alphaVal hB δ hδ (.some x ((curveB B).negY x y)
          ((WeierstrassCurve.Affine.nonsingular_neg x y).mpr h)) : K) =
          algebraMap ℚ K ((curveB B).negY x y) - δ := by
        simp only [alphaVal, dif_neg hny, Units.val_mk0]
      have h2 : (alphaVal hB δ hδ (.some x y h) : K) = (2 * δ)⁻¹ := by
        simp only [alphaVal, dif_pos hy, Units.val_mk0]
      rw [h1, h2, curveB_negY, map_neg, hy]
      field_simp [h2K, hδ0]; ring
    · by_cases hny : algebraMap ℚ K ((curveB B).negY x y) = δ
      · apply mk_eq_one_of_val_eq_cube _ neg_one_ne_zero_of_algQ
        rw [Units.val_mul]
        have h1 : (alphaVal hB δ hδ (.some x ((curveB B).negY x y)
            ((WeierstrassCurve.Affine.nonsingular_neg x y).mpr h)) : K) = (2 * δ)⁻¹ := by
          simp only [alphaVal, dif_pos hny, Units.val_mk0]
        have h2 : (alphaVal hB δ hδ (.some x y h) : K) = algebraMap ℚ K y - δ := by
          simp only [alphaVal, dif_neg hy, Units.val_mk0]
        rw [h1, h2]
        have hyeq : algebraMap ℚ K y = -δ := by
          rw [curveB_negY, map_neg] at hny; linear_combination -hny
        rw [hyeq]; field_simp [h2K, hδ0]; ring
      · have hx0 : algebraMap ℚ K x ≠ 0 := by
          intro hx0
          have hx' : x = 0 := (map_eq_zero_iff (algebraMap ℚ K) (RingHom.injective _)).mp hx0
          rw [hx'] at heq
          have hy2 : (algebraMap ℚ K y) ^ 2 = δ ^ 2 := by
            rw [hδ, ← map_pow, heq]; simp
          have hfac : (algebraMap ℚ K y - δ) * (algebraMap ℚ K y + δ) = 0 := by linear_combination hy2
          rcases mul_eq_zero.mp hfac with h1 | h1
          · exact hy (sub_eq_zero.mp h1)
          · apply hny; rw [curveB_negY, map_neg]; linear_combination -h1
        apply mk_eq_one_of_val_eq_cube _ (neg_ne_zero.mpr hx0)
        simp only [Units.val_mul, alphaVal, dif_neg hny, dif_neg hy, Units.val_mk0,
          curveB_negY, map_neg]
        have hy2 : (algebraMap ℚ K y) ^ 2 = (algebraMap ℚ K x) ^ 3 + δ ^ 2 := by
          rw [hδ, ← map_pow, ← map_pow, ← map_add, heq]
        linear_combination -hy2

/-- Key collinearity identity: if `P₁ + P₂ + P₃ = 0` with affine points `Pᵢ = (xᵢ, yᵢ)` on a
non-vertical line `y = ℓ x + ν`, then `α(P₁) α(P₂) α(P₃) ∈ (Kˣ)³`. -/
lemma alphaVal_collinear {B : ℚ} (hB : B ≠ 0) {K : Type*} [Field K] [Algebra ℚ K]
    (δ : K) (hδ : δ ^ 2 = algebraMap ℚ K B)
    {x₁ y₁ x₂ y₂ x₃ y₃ ℓ ν : ℚ}
    (h₁ : (curveB B).Nonsingular x₁ y₁) (h₂ : (curveB B).Nonsingular x₂ y₂)
    (h₃ : (curveB B).Nonsingular x₃ y₃)
    (hy₁ : y₁ = ℓ * x₁ + ν) (hy₂ : y₂ = ℓ * x₂ + ν) (hy₃ : y₃ = ℓ * x₃ + ν)
    (he₁ : x₁ + x₂ + x₃ = ℓ ^ 2)
    (he₂ : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = -2 * ℓ * ν)
    (he₃ : x₁ * x₂ * x₃ = ν ^ 2 - B) :
    (QuotientGroup.mk (alphaVal hB δ hδ (.some x₁ y₁ h₁) *
      alphaVal hB δ hδ (.some x₂ y₂ h₂) * alphaVal hB δ hδ (.some x₃ y₃ h₃)) : ModCubes K) = 1 := by
  have hδ0 : δ ≠ 0 := delta_ne_zero hB δ hδ
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_algQ
  set ι := algebraMap ℚ K
  have hB' : ι B = δ ^ 2 := hδ.symm
  have hpoly : (ι y₁ - δ) * (ι y₂ - δ) * (ι y₃ - δ) = (ι ν - δ) ^ 3 := by
    have h1 : ι y₁ = ι ℓ * ι x₁ + ι ν := by rw [hy₁, map_add, map_mul]
    have h2 : ι y₂ = ι ℓ * ι x₂ + ι ν := by rw [hy₂, map_add, map_mul]
    have h3 : ι y₃ = ι ℓ * ι x₃ + ι ν := by rw [hy₃, map_add, map_mul]
    have hs1 : ι x₁ + ι x₂ + ι x₃ = (ι ℓ) ^ 2 := by
      rw [← map_add, ← map_add, ← map_pow, he₁]
    have hs2 : ι x₁ * ι x₂ + ι x₂ * ι x₃ + ι x₃ * ι x₁ = -2 * ι ℓ * ι ν := by
      have := congrArg ι he₂
      simp only [map_add, map_mul, map_neg, map_ofNat] at this
      exact this
    have hs3 : ι x₁ * ι x₂ * ι x₃ = (ι ν) ^ 2 - δ ^ 2 := by
      have := congrArg ι he₃
      simp only [map_mul, map_sub, map_pow, hB'] at this
      exact this
    rw [h1, h2, h3]
    linear_combination (ι ℓ) ^ 3 * hs3 + (ι ℓ) ^ 2 * (ι ν - δ) * hs2 + (ι ℓ) * (ι ν - δ) ^ 2 * hs1
  by_cases hν : algebraMap ℚ K ν = δ
  · by_cases hℓ : ℓ = 0
    · have h1 : algebraMap ℚ K y₁ = δ := by rw [hy₁, hℓ]; simp [hν]
      have h2 : algebraMap ℚ K y₂ = δ := by rw [hy₂, hℓ]; simp [hν]
      have h3 : algebraMap ℚ K y₃ = δ := by rw [hy₃, hℓ]; simp [hν]
      have h2δ_inv : (2 * δ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero h2K hδ0)
      apply mk_eq_one_of_val_eq_cube _ h2δ_inv
      simp only [Units.val_mul, alphaVal, dif_pos h1, dif_pos h2, dif_pos h3, Units.val_mk0]
      ring
    · have hℓK : ι ℓ ≠ 0 := by
        intro h0; exact hℓ ((map_eq_zero_iff ι (RingHom.injective _)).mp h0)
      have hprod0 : x₁ * x₂ * x₃ = 0 := by
        have h0 : ι (x₁ * x₂ * x₃) = 0 := by
          rw [he₃, map_sub, map_pow, hB', hν, sub_self]
        exact (map_eq_zero_iff ι (RingHom.injective _)).mp h0
      have hν' : ι ν = δ := hν
      have hpair_ne : ι (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) ≠ 0 := by
        rw [he₂]; simp only [map_mul, map_neg, map_ofNat, hν']
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2K) hℓK) hδ0
      have hcond : ∀ x y, y = ℓ * x + ν → (algebraMap ℚ K y = δ ↔ x = 0) := by
        intro x y hy
        rw [hy, map_add, map_mul]
        change ι ℓ * ι x + ι ν = δ ↔ x = 0
        rw [hν']
        constructor
        · intro h
          have : ι ℓ * ι x = 0 := by linear_combination h
          exact (map_eq_zero_iff ι (RingHom.injective _)).mp ((mul_eq_zero.mp this).resolve_left hℓK)
        · intro hx; rw [hx]; simp
      have hc1 := hcond x₁ y₁ hy₁
      have hc2 := hcond x₂ y₂ hy₂
      have hc3 := hcond x₃ y₃ hy₃
      rcases mul_eq_zero.mp hprod0 with h12 | hx₃0
      · rcases mul_eq_zero.mp h12 with hx₁0 | hx₂0
        · have hx₂_ne : x₂ ≠ 0 := by
            intro h0; rw [hx₁0, h0] at hpair_ne; simp at hpair_ne
          have hx₃_ne : x₃ ≠ 0 := by
            intro h0; rw [hx₁0, h0] at hpair_ne; simp at hpair_ne
          have h1 : algebraMap ℚ K y₁ = δ := hc1.mpr hx₁0
          have h2 : algebraMap ℚ K y₂ ≠ δ := fun h => hx₂_ne (hc2.mp h)
          have h3 : algebraMap ℚ K y₃ ≠ δ := fun h => hx₃_ne (hc3.mp h)
          apply mk_eq_one_of_val_eq_cube _ (neg_ne_zero.mpr hℓK)
          simp only [Units.val_mul, alphaVal, dif_pos h1, dif_neg h2, dif_neg h3, Units.val_mk0]
          have hx₂₃ : x₂ * x₃ = -2 * ℓ * ν := by rw [hx₁0] at he₂; linarith
          have hy2' : algebraMap ℚ K y₂ - δ = ι ℓ * ι x₂ := by rw [hy₂, map_add, map_mul]; change ι ℓ * ι x₂ + ι ν - δ = _; rw [hν']; ring
          have hy3' : algebraMap ℚ K y₃ - δ = ι ℓ * ι x₃ := by rw [hy₃, map_add, map_mul]; change ι ℓ * ι x₃ + ι ν - δ = _; rw [hν']; ring
          have h23K : ι x₂ * ι x₃ = -2 * ι ℓ * δ := by
            have := congrArg ι hx₂₃; simp only [map_mul, map_neg, map_ofNat, hν'] at this; exact this
          rw [hy2', hy3']
          calc (2 * δ)⁻¹ * (ι ℓ * ι x₂) * (ι ℓ * ι x₃)
              = (2 * δ)⁻¹ * (ι ℓ) ^ 2 * (ι x₂ * ι x₃) := by ring
            _ = (2 * δ)⁻¹ * (ι ℓ) ^ 2 * (-2 * ι ℓ * δ) := by rw [h23K]
            _ = (-ι ℓ) ^ 3 := by field_simp [h2K, hδ0]
        · have hx₁_ne : x₁ ≠ 0 := by
            intro h0; rw [hx₂0, h0] at hpair_ne; simp at hpair_ne
          have hx₃_ne : x₃ ≠ 0 := by
            intro h0; rw [hx₂0, h0] at hpair_ne; simp at hpair_ne
          have h1 : algebraMap ℚ K y₁ ≠ δ := fun h => hx₁_ne (hc1.mp h)
          have h2 : algebraMap ℚ K y₂ = δ := hc2.mpr hx₂0
          have h3 : algebraMap ℚ K y₃ ≠ δ := fun h => hx₃_ne (hc3.mp h)
          apply mk_eq_one_of_val_eq_cube _ (neg_ne_zero.mpr hℓK)
          simp only [Units.val_mul, alphaVal, dif_neg h1, dif_pos h2, dif_neg h3, Units.val_mk0]
          have hx₁₃ : x₃ * x₁ = -2 * ℓ * ν := by rw [hx₂0] at he₂; linarith
          have hy1' : algebraMap ℚ K y₁ - δ = ι ℓ * ι x₁ := by rw [hy₁, map_add, map_mul]; change ι ℓ * ι x₁ + ι ν - δ = _; rw [hν']; ring
          have hy3' : algebraMap ℚ K y₃ - δ = ι ℓ * ι x₃ := by rw [hy₃, map_add, map_mul]; change ι ℓ * ι x₃ + ι ν - δ = _; rw [hν']; ring
          have h13K : ι x₃ * ι x₁ = -2 * ι ℓ * δ := by
            have := congrArg ι hx₁₃; simp only [map_mul, map_neg, map_ofNat, hν'] at this; exact this
          rw [hy1', hy3']
          calc (ι ℓ * ι x₁) * (2 * δ)⁻¹ * (ι ℓ * ι x₃)
              = (2 * δ)⁻¹ * (ι ℓ) ^ 2 * (ι x₃ * ι x₁) := by ring
            _ = (2 * δ)⁻¹ * (ι ℓ) ^ 2 * (-2 * ι ℓ * δ) := by rw [h13K]
            _ = (-ι ℓ) ^ 3 := by field_simp [h2K, hδ0]
      · have hx₁_ne : x₁ ≠ 0 := by
          intro h0; rw [hx₃0, h0] at hpair_ne; simp at hpair_ne
        have hx₂_ne : x₂ ≠ 0 := by
          intro h0; rw [hx₃0, h0] at hpair_ne; simp at hpair_ne
        have h1 : algebraMap ℚ K y₁ ≠ δ := fun h => hx₁_ne (hc1.mp h)
        have h2 : algebraMap ℚ K y₂ ≠ δ := fun h => hx₂_ne (hc2.mp h)
        have h3 : algebraMap ℚ K y₃ = δ := hc3.mpr hx₃0
        apply mk_eq_one_of_val_eq_cube _ (neg_ne_zero.mpr hℓK)
        simp only [Units.val_mul, alphaVal, dif_neg h1, dif_neg h2, dif_pos h3, Units.val_mk0]
        have hx₁₂ : x₁ * x₂ = -2 * ℓ * ν := by rw [hx₃0] at he₂; linarith
        have hy1' : algebraMap ℚ K y₁ - δ = ι ℓ * ι x₁ := by rw [hy₁, map_add, map_mul]; change ι ℓ * ι x₁ + ι ν - δ = _; rw [hν']; ring
        have hy2' : algebraMap ℚ K y₂ - δ = ι ℓ * ι x₂ := by rw [hy₂, map_add, map_mul]; change ι ℓ * ι x₂ + ι ν - δ = _; rw [hν']; ring
        have h12K : ι x₁ * ι x₂ = -2 * ι ℓ * δ := by
          have := congrArg ι hx₁₂; simp only [map_mul, map_neg, map_ofNat, hν'] at this; exact this
        rw [hy1', hy2']
        calc (ι ℓ * ι x₁) * (ι ℓ * ι x₂) * (2 * δ)⁻¹
            = (2 * δ)⁻¹ * (ι ℓ) ^ 2 * (ι x₁ * ι x₂) := by ring
          _ = (2 * δ)⁻¹ * (ι ℓ) ^ 2 * (-2 * ι ℓ * δ) := by rw [h12K]
          _ = (-ι ℓ) ^ 3 := by field_simp [h2K, hδ0]
  · have hno : ∀ x y, (curveB B).Nonsingular x y → y = ℓ * x + ν → algebraMap ℚ K y ≠ δ := by
      intro x y h hy hyeq
      have heq := (curveB_nonsingular_iff hB x y).mp h
      have hx3 : (ι x) ^ 3 = 0 := by
        have := congrArg ι heq
        simp only [map_pow, map_add, hB'] at this
        change (algebraMap ℚ K y) ^ 2 = _ at this
        rw [hyeq] at this
        linear_combination -this
      have hx0 : x = 0 := (map_eq_zero_iff ι (RingHom.injective _)).mp (eq_zero_of_pow_eq_zero hx3)
      rw [hx0] at hy
      have : ι ν = δ := by change algebraMap ℚ K ν = δ; rw [← hyeq, hy]; simp
      exact hν this
    have h1 := hno x₁ y₁ h₁ hy₁
    have h2 := hno x₂ y₂ h₂ hy₂
    have h3 := hno x₃ y₃ h₃ hy₃
    apply mk_eq_one_of_val_eq_cube _ (sub_ne_zero.mpr hν)
    simp only [Units.val_mul, alphaVal, dif_neg h1, dif_neg h2, dif_neg h3, Units.val_mk0]
    exact hpoly

/-- The 3-isogeny descent homomorphism `α_B : E_B(ℚ) →+ Additive (Kˣ / (Kˣ)³)`. -/
noncomputable def alphaHom {B : ℚ} (hB : B ≠ 0) {K : Type*} [Field K] [Algebra ℚ K]
    (δ : K) (hδ : δ ^ 2 = algebraMap ℚ K B) :
    (curveB B).Point →+ Additive (ModCubes K) where
  toFun P := Additive.ofMul (QuotientGroup.mk (alphaVal hB δ hδ P))
  map_zero' := rfl
  map_add' P Q := by
    change Additive.ofMul (QuotientGroup.mk (alphaVal hB δ hδ (P + Q))) =
      Additive.ofMul ((QuotientGroup.mk (alphaVal hB δ hδ P) : ModCubes K) *
        QuotientGroup.mk (alphaVal hB δ hδ Q))
    congr 1
    cases P with
    | zero =>
      change (QuotientGroup.mk (alphaVal hB δ hδ (0 + Q)) : ModCubes K) =
        QuotientGroup.mk (alphaVal hB δ hδ 0) * QuotientGroup.mk (alphaVal hB δ hδ Q)
      rw [zero_add, alphaVal_zero, QuotientGroup.mk_one]
      exact (one_mul (QuotientGroup.mk (alphaVal hB δ hδ Q) : ModCubes K)).symm
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        change (QuotientGroup.mk (alphaVal hB δ hδ (.some x₁ y₁ h₁ + 0)) : ModCubes K) =
          QuotientGroup.mk (alphaVal hB δ hδ (.some x₁ y₁ h₁)) * QuotientGroup.mk (alphaVal hB δ hδ 0)
        rw [add_zero, alphaVal_zero, QuotientGroup.mk_one]
        exact (mul_one (QuotientGroup.mk (alphaVal hB δ hδ (.some x₁ y₁ h₁)) : ModCubes K)).symm
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = (curveB B).negY x₂ y₂
        · rcases hxy with ⟨rfl, hy⟩
          have hPneg : (.some x₁ y₁ h₁ : (curveB B).Point) = -.some x₁ y₂ h₂ := by
            rw [WeierstrassCurve.Affine.Point.neg_some]
            exact point_some_eq rfl hy
          rw [hPneg, neg_add_cancel, alphaVal_neg hB δ hδ, inv_mul_cancel]
          rfl
        · set ℓ := (curveB B).slope x₁ x₂ y₁ y₂
          set x₃ := (curveB B).addX x₁ x₂ ℓ
          set ν := y₁ - ℓ * x₁
          set y₃' := ℓ * x₃ + ν
          have heq₁ := (curveB_nonsingular_iff hB x₁ y₁).mp h₁
          have heq₂ := (curveB_nonsingular_iff hB x₂ y₂).mp h₂
          have hsum := WeierstrassCurve.Affine.Point.add_some hxy (h₁ := h₁) (h₂ := h₂)
          have h₃_ns : (curveB B).Nonsingular x₃ y₃' := by
            have hns := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
            have hny : (curveB B).negY x₃ ((curveB B).addY x₁ x₂ y₁ ℓ) = y₃' := by
              rw [curveB_negY, curveB_addY]; dsimp only [y₃', ν, x₃]; rw [curveB_addX]; ring
            rw [← hny]
            exact (WeierstrassCurve.Affine.nonsingular_neg x₃ _).mpr hns
          have hneg_sum : -(.some x₁ y₁ h₁ + .some x₂ y₂ h₂ : (curveB B).Point) = .some x₃ y₃' h₃_ns := by
            rw [hsum, WeierstrassCurve.Affine.Point.neg_some]
            apply point_some_eq rfl
            rw [curveB_negY, curveB_addY]; dsimp only [y₃', ν, x₃]; rw [curveB_addX]; ring
          have hy₁ : y₁ = ℓ * x₁ + ν := by dsimp only [ν]; ring
          have hy₂ : y₂ = ℓ * x₂ + ν := by
            by_cases hx : x₁ = x₂
            · subst hx
              have hy : y₁ ≠ -y₂ := fun h => hxy ⟨rfl, by rw [curveB_negY]; exact h⟩
              have : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination heq₁ - heq₂
              have hy_eq : y₁ = y₂ := by
                rcases mul_eq_zero.mp this with h | h
                · linarith
                · exact absurd (by linarith) hy
              rw [← hy_eq]; dsimp only [ν]; ring
            · have hℓ' : ℓ = (y₁ - y₂) / (x₁ - x₂) := curveB_slope_of_X_ne B x₁ x₂ y₁ y₂ hx
              dsimp only [ν]; rw [hℓ']; have := sub_ne_zero.mpr hx; field_simp; ring
          have hy₃ : y₃' = ℓ * x₃ + ν := rfl
          have he₁ : x₁ + x₂ + x₃ = ℓ ^ 2 := by dsimp only [x₃]; rw [curveB_addX]; ring
          have he₂ : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = -2 * ℓ * ν := by
            have hquad : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - ℓ ^ 2 * (x₁ + x₂) = 2 * ℓ * ν := by
              by_cases hx : x₁ = x₂
              · subst hx
                have hy : y₁ ≠ -y₂ := fun h => hxy ⟨rfl, by rw [curveB_negY]; exact h⟩
                have : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination heq₁ - heq₂
                have hy_eq : y₁ = y₂ := by
                  rcases mul_eq_zero.mp this with h | h
                  · linarith
                  · exact absurd (by linarith) hy
                subst hy_eq
                have hy0 : y₁ ≠ 0 := fun h => hy (by linarith)
                have hℓ' : ℓ = 3 * x₁ ^ 2 / (2 * y₁) := curveB_slope_of_Y_ne B x₁ y₁ hy0
                have h2ly : 2 * ℓ * y₁ = 3 * x₁ ^ 2 := by rw [hℓ']; field_simp
                dsimp only [ν]; linear_combination -h2ly
              · have h1 : (ℓ * x₁ + ν) ^ 2 - x₁ ^ 3 = (ℓ * x₂ + ν) ^ 2 - x₂ ^ 3 := by
                  rw [← hy₁, ← hy₂]; linarith
                have h2 : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - ℓ ^ 2 * (x₁ + x₂) - 2 * ℓ * ν) = 0 := by
                  linear_combination -h1
                have := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hx)
                linarith
            dsimp only [x₃]; rw [curveB_addX]; linear_combination -hquad
          have he₃ : x₁ * x₂ * x₃ = ν ^ 2 - B := by
            have h1 : x₁ ^ 3 - ℓ ^ 2 * x₁ ^ 2 - 2 * ℓ * ν * x₁ + (B - ν ^ 2) = 0 := by
              linear_combination -heq₁ + (y₁ + ℓ * x₁ + ν) * hy₁
            linear_combination h1 - x₁ ^ 2 * he₁ + x₁ * he₂
          have hcol := alphaVal_collinear hB δ hδ h₁ h₂ h₃_ns hy₁ hy₂ hy₃ he₁ he₂ he₃
          have h3_inv : (QuotientGroup.mk (alphaVal hB δ hδ (.some x₃ y₃' h₃_ns)) : ModCubes K) =
              (QuotientGroup.mk (alphaVal hB δ hδ (.some x₁ y₁ h₁ + .some x₂ y₂ h₂)) : ModCubes K)⁻¹ := by
            rw [← hneg_sum, alphaVal_neg hB δ hδ]
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, h3_inv] at hcol
          exact (eq_of_mul_inv_eq_one hcol).symm

/-- Kernel containment in the quadratic case: if `y - δ = (a + b δ)³` with `a, b ∈ ℚ`,
then `some x y h ∈ range(φ̂_B)`. -/
lemma mem_range_phiHat_of_cube_decomp {B : ℚ} (hB : B ≠ 0) {x y a b : ℚ}
    (h : (curveB B).Nonsingular x y)
    (hy_eq : y = a ^ 3 + 3 * a * b ^ 2 * B)
    (hb_eq : 3 * a ^ 2 * b + b ^ 3 * B = -1) :
    (.some x y h : (curveB B).Point) ∈ (phiHatHom B hB).range := by
  have heq := (curveB_nonsingular_iff hB x y).mp h
  have hb0 : b ≠ 0 := by intro h0; rw [h0] at hb_eq; norm_num at hb_eq
  have hx_eq : x = a ^ 2 - b ^ 2 * B := by
    apply rat_cube_injective
    have hnorm : (a ^ 2 - b ^ 2 * B) ^ 3 =
        (a ^ 3 + 3 * a * b ^ 2 * B) ^ 2 - (3 * a ^ 2 * b + b ^ 3 * B) ^ 2 * B := by ring
    rw [← hy_eq, hb_eq] at hnorm
    linarith
  have hB_sol : B = (-1 - 3 * a ^ 2 * b) / b ^ 3 := by
    field_simp [hb0]; linarith
  set X := -3 / b
  set Y := -9 * a / b
  have hX0 : X ≠ 0 := div_ne_zero (by norm_num) hb0
  have hXY : (curveB (-27 * B)).Nonsingular X Y := by
    rw [curveB_nonsingular_iff (mul_ne_zero (by norm_num) hB)]
    dsimp only [X, Y]
    rw [hB_sol]; field_simp [hb0]; ring
  refine ⟨.some X Y hXY, ?_⟩
  rw [phiHatHom_apply_some hB hXY hX0]
  dsimp only [X, Y]
  apply point_some_eq
  · rw [hx_eq, hB_sol]; field_simp [hb0]; ring
  · rw [hy_eq, hB_sol]; field_simp [hb0]; ring

/-- Kernel containment when `B = m²` (`K = ℚ`, `δ = m`): `ker(α_B) ≤ range(φ̂_B)`. -/
lemma ker_alphaHom_rat_le_range_phiHat {B m : ℚ} (hB : B ≠ 0) (hm : m ^ 2 = B) :
    (alphaHom hB m hm).ker ≤ (phiHatHom B hB).range := by
  have hm0 : m ≠ 0 := by intro h0; rw [h0] at hm; simp at hm; exact hB hm.symm
  intro P hP
  cases P with
  | zero => exact (phiHatHom B hB).range.zero_mem
  | some x y h =>
    have heq := (curveB_nonsingular_iff hB x y).mp h
    rw [AddMonoidHom.mem_ker] at hP
    change (QuotientGroup.mk (alphaVal hB m hm (.some x y h)) : ModCubes ℚ) = 1 at hP
    obtain ⟨u, hu⟩ := (modCubes_eq_one_iff _).mp hP
    have hu_val : (u : ℚ) ^ 3 = (alphaVal hB m hm (.some x y h) : ℚ) := by
      simpa using congrArg Units.val hu
    by_cases hx : x = 0
    · subst hx
      have hy2 : y ^ 2 = m ^ 2 := by rw [hm]; simpa using heq
      have hfac : (y - m) * (y + m) = 0 := by linear_combination hy2
      rcases mul_eq_zero.mp hfac with hym | hym
      · have hy_eq : y = m := by linarith
        subst y
        have hval_m : (alphaVal hB m hm (.some 0 m h) : ℚ) = (2 * m)⁻¹ := by
          simp only [alphaVal, Algebra.algebraMap_self, RingHom.id_apply, ↓reduceDIte, Units.val_mk0]
        rw [hval_m] at hu_val
        have h2m : 2 * m = ((u : ℚ)⁻¹) ^ 3 := by
          have : ((u : ℚ) ^ 3)⁻¹ = 2 * m := by rw [hu_val, inv_inv]
          rw [← inv_pow] at this; exact this.symm
        set c := (u : ℚ)⁻¹
        have hc0 : c ≠ 0 := inv_ne_zero u.ne_zero
        have hc6 : c ^ 6 = 4 * m ^ 2 := by
          have := congrArg (· ^ 2) h2m.symm; linear_combination this
        set X := 3 * c ^ 2
        set Y := 9 * m
        have hX0 : X ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hc0)
        have hXY : (curveB (-27 * B)).Nonsingular X Y := by
          rw [curveB_nonsingular_iff (mul_ne_zero (by norm_num) hB)]
          dsimp only [X, Y]
          linear_combination -27 * hc6 - 27 * hm
        refine ⟨.some X Y hXY, ?_⟩
        rw [phiHatHom_apply_some hB hXY hX0]
        dsimp only [X, Y]
        apply point_some_eq
        · field_simp [hc0]; linear_combination 27 * hc6 + 108 * hm
        · field_simp [hc0]
          rw [show B = m ^ 2 from hm.symm, show c ^ 6 = 4 * m ^ 2 from hc6]
          ring
      · have hy_eq : y = -m := by linarith
        subst y
        have hne : -m ≠ m := by intro h0; exact hm0 (by linarith)
        simp only [alphaVal, Algebra.algebraMap_self, RingHom.id_apply, dif_neg hne,
          Units.val_mk0] at hu_val
        have h2m : 2 * m = (-(u : ℚ)) ^ 3 := by linear_combination hu_val
        set c := -(u : ℚ)
        have hc0 : c ≠ 0 := neg_ne_zero.mpr u.ne_zero
        have hc6 : c ^ 6 = 4 * m ^ 2 := by
          have := congrArg (· ^ 2) h2m.symm; linear_combination this
        set X := 3 * c ^ 2
        set Y := -9 * m
        have hX0 : X ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hc0)
        have hXY : (curveB (-27 * B)).Nonsingular X Y := by
          rw [curveB_nonsingular_iff (mul_ne_zero (by norm_num) hB)]
          dsimp only [X, Y]
          linear_combination -27 * hc6 - 27 * hm
        refine ⟨.some X Y hXY, ?_⟩
        rw [phiHatHom_apply_some hB hXY hX0]
        dsimp only [X, Y]
        apply point_some_eq
        · field_simp [hc0]; linear_combination 27 * hc6 + 108 * hm
        · field_simp [hc0]
          rw [show B = m ^ 2 from hm.symm, show c ^ 6 = 4 * m ^ 2 from hc6]
          ring
    · have hne : y ≠ m := by
        intro h0; subst h0; have : x ^ 3 = 0 := by linarith
        exact hx (eq_zero_of_pow_eq_zero this)
      simp only [alphaVal, Algebra.algebraMap_self, RingHom.id_apply, dif_neg hne,
        Units.val_mk0] at hu_val
      set u0 : ℚ := (u : ℚ)
      set v0 : ℚ := x / u0
      have hv0 : v0 ^ 3 = y + m := by
        have hprod : (y - m) * (y + m) = x ^ 3 := by linear_combination heq - hm
        dsimp only [v0]
        have hu0 : u0 ≠ 0 := u.ne_zero
        field_simp
        rw [hu_val]; linear_combination -hprod
      set a := (v0 + u0) / 2
      set b := (u0 - v0) / (2 * m)
      apply mem_range_phiHat_of_cube_decomp hB h (a := a) (b := b)
      · dsimp only [a, b]; field_simp
        rw [show B = m ^ 2 from hm.symm]
        linear_combination -4 * m ^ 2 * (hu_val + hv0)
      · dsimp only [a, b]; field_simp
        rw [show B = m ^ 2 from hm.symm]
        linear_combination 4 * m ^ 2 * (hu_val - hv0)

/-- Kernel containment when `X² - d` is irreducible (`K = AdjoinRoot (X² - d)`, `δ = m * root`):
`ker(α_B) ≤ range(φ̂_B)`. -/
lemma ker_alphaHom_quad_le_range_phiHat {d : ℤ} {m : ℕ} (hm0 : m ≠ 0)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))]
    (hB : (d : ℚ) * (m : ℚ) ^ 2 ≠ 0)
    (hδ : ((m : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) *
        AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ^ 2 =
      algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ((d : ℚ) * (m : ℚ) ^ 2)) :
    (alphaHom hB ((m : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) *
        AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) hδ).ker ≤
      (phiHatHom ((d : ℚ) * (m : ℚ) ^ 2) hB).range := by
  intro P hP
  cases P with
  | zero => exact (phiHatHom ((d : ℚ) * (m : ℚ) ^ 2) hB).range.zero_mem
  | some x y h =>
    let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
    let B : ℚ := (d : ℚ) * (m : ℚ) ^ 2
    let δ : K := (m : K) * AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
    have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    let hpb := AdjoinRoot.powerBasis (Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 2) (d : ℚ))
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)).natDegree = 2 := by
      compute_degree!
    have hpb_dim : hpb.dim = 2 := by
      change (AdjoinRoot.powerBasis _).dim = 2
      rw [AdjoinRoot.powerBasis_dim, hdeg]
    have hlin : ∀ a b : ℚ, algebraMap ℚ K a + algebraMap ℚ K b *
        AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have hrep : hpb.basis.repr (algebraMap ℚ K a + algebraMap ℚ K b *
          AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = 0 := by
        rw [hab, map_zero]
      have h0 : hpb.basis ⟨0, by rw [hpb_dim]; omega⟩ = 1 := by
        simp [hpb]
      have h1 : hpb.basis ⟨1, by rw [hpb_dim]; omega⟩ =
          AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) := by
        simp [hpb]
      have hsmul : algebraMap ℚ K a + algebraMap ℚ K b *
          AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) =
          a • hpb.basis ⟨0, by rw [hpb_dim]; omega⟩ +
          b • hpb.basis ⟨1, by rw [hpb_dim]; omega⟩ := by
        rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one]
      rw [hsmul, map_add, map_smul, map_smul, hpb.basis.repr_self, hpb.basis.repr_self] at hrep
      have ha : a = 0 := by
        have := congrFun (congrArg DFunLike.coe hrep) ⟨0, by rw [hpb_dim]; omega⟩
        simpa using this
      have hb : b = 0 := by
        have := congrFun (congrArg DFunLike.coe hrep) ⟨1, by rw [hpb_dim]; omega⟩
        simpa using this
      exact ⟨ha, hb⟩
    have hny : algebraMap ℚ K y ≠ δ := by
      intro hyδ
      have h0 : algebraMap ℚ K y + algebraMap ℚ K (-(m : ℚ)) *
          AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) = 0 := by
        dsimp only [δ] at hyδ
        have hmK : (m : K) = algebraMap ℚ K (m : ℚ) := by simp
        rw [hmK] at hyδ
        rw [map_neg]
        linear_combination hyδ
      have ⟨_, hbm⟩ := hlin y (-(m : ℚ)) h0
      exact hmQ (by linarith)
    rw [AddMonoidHom.mem_ker] at hP
    change (QuotientGroup.mk (alphaVal hB δ hδ (.some x y h)) : ModCubes K) = 1 at hP
    obtain ⟨u, hu⟩ := (modCubes_eq_one_iff _).mp hP
    have hu_val : (u : K) ^ 3 = algebraMap ℚ K y - δ := by
      have h' := congrArg Units.val hu
      simp only [alphaVal, dif_neg hny, Units.val_mk0] at h'
      exact h'
    set a := hpb.basis.repr (u : K) ⟨0, by rw [hpb_dim]; omega⟩
    set b' := hpb.basis.repr (u : K) ⟨1, by rw [hpb_dim]; omega⟩
    set b := b' / (m : ℚ)
    have hu_decomp : (u : K) = algebraMap ℚ K a + algebraMap ℚ K b * δ := by
      have hsum := (hpb.basis.sum_repr (u : K)).symm
      have hsum2 : ∑ i : Fin hpb.dim,
          hpb.basis.repr (u : K) i • hpb.basis i =
          a • hpb.basis ⟨0, by rw [hpb_dim]; omega⟩ +
          b' • hpb.basis ⟨1, by rw [hpb_dim]; omega⟩ := by
        have hfin : ∀ (k : ℕ) (hk : k = 2) (f : Fin k → K),
            ∑ i : Fin k, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
          rintro _ rfl f; simp [Fin.sum_univ_two]
        simpa [a, b'] using hfin hpb.dim hpb_dim (fun i => hpb.basis.repr (u : K) i • hpb.basis i)
      rw [hsum2] at hsum
      have h0 : hpb.basis ⟨0, by rw [hpb_dim]; omega⟩ = 1 := by simp [hpb]
      have h1 : hpb.basis ⟨1, by rw [hpb_dim]; omega⟩ =
          AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) := by simp [hpb]
      rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one] at hsum
      rw [hsum]
      dsimp only [b, δ]
      have hmK : (m : K) = algebraMap ℚ K (m : ℚ) := by simp
      rw [hmK, map_div₀]
      have hmK0 : algebraMap ℚ K (m : ℚ) ≠ 0 := by
        intro h0'; exact hmQ ((map_eq_zero_iff (algebraMap ℚ K) (RingHom.injective _)).mp h0')
      field_simp [hmK0]; ring
    have hcube : algebraMap ℚ K (a ^ 3 + 3 * a * b ^ 2 * B - y) +
        algebraMap ℚ K ((3 * a ^ 2 * b + b ^ 3 * B + 1) * (m : ℚ)) *
          AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) = 0 := by
      have h3 : (algebraMap ℚ K a + algebraMap ℚ K b * δ) ^ 3 = algebraMap ℚ K y - δ := by
        rw [← hu_decomp, hu_val]
      have hδ3 : δ ^ 3 = algebraMap ℚ K B * δ := by
        rw [pow_succ', hδ, mul_comm]
      have h3' : algebraMap ℚ K (a ^ 3 + 3 * a * b ^ 2 * B) +
          algebraMap ℚ K (3 * a ^ 2 * b + b ^ 3 * B) * δ = algebraMap ℚ K y - δ := by
        simp only [map_add, map_mul, map_pow, map_ofNat]
        linear_combination h3 - 3 * algebraMap ℚ K a * (algebraMap ℚ K b) ^ 2 * hδ -
          (algebraMap ℚ K b) ^ 3 * hδ3
      have hmK : (m : K) = algebraMap ℚ K (m : ℚ) := by simp
      simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat] at h3' ⊢
      dsimp only [δ] at h3'
      rw [hmK] at h3'
      linear_combination h3'
    obtain ⟨hcy, hcb⟩ := hlin _ _ hcube
    have hy_eq : y = a ^ 3 + 3 * a * b ^ 2 * B := by linarith
    have hb_eq : 3 * a ^ 2 * b + b ^ 3 * B = -1 := by
      have := (mul_eq_zero.mp hcb).resolve_right hmQ
      linarith
    exact mem_range_phiHat_of_cube_decomp hB h hy_eq hb_eq

/- ## Section 3: Bounding `|range(α_B)|` in the rational and quadratic cases -/

/- ### 3A: Rational case (`B = m²`) -/

private lemma padicValRat_eq_zero_of_not_dvd_int {p : ℕ} [Fact p.Prime] {z : ℤ}
    (hz : ¬(p : ℤ) ∣ z) : padicValRat p (z : ℚ) = 0 := by
  rw [padicValRat.of_int]
  have hz0 : z ≠ 0 := by intro h0; subst h0; exact hz (dvd_zero _)
  have hnat : ¬p ∣ z.natAbs := fun h => hz (Int.natCast_dvd.mpr h)
  rw [padicValInt, padicValNat.eq_zero_of_not_dvd hnat]
  rfl

private lemma three_dvd_padicValRat_alphaVal {B m : ℤ} (hB : (B : ℚ) ≠ 0)
    (hm : (m : ℚ) ^ 2 = (B : ℚ)) {p : ℕ} (hp : p.Prime) (hpS : ¬p ∣ 6 * B.natAbs)
    (P : (curveB (B : ℚ)).Point) :
    (3 : ℤ) ∣ padicValRat p (alphaVal hB (m : ℚ) hm P : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro h2; subst h2; apply hpS; exact dvd_mul_of_dvd_left (by decide : 2 ∣ 6) _
  have hpB : ¬(p : ℤ) ∣ B := by
    intro h; apply hpS; exact dvd_mul_of_dvd_right (Int.natCast_dvd.mp h) 6
  have hpm : ¬(p : ℤ) ∣ m := by
    intro h; apply hpB
    have hmZ : m ^ 2 = B := by exact_mod_cast hm
    rw [← hmZ]; exact dvd_pow h (by norm_num)
  have hp2m : ¬(p : ℤ) ∣ 2 * m := by
    intro h
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpZ.dvd_or_dvd h with h2 | hm'
    · exact hp2 (by have : p ∣ 2 := Int.natCast_dvd.mp h2; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    · exact hpm hm'
  have hvm : padicValRat p (m : ℚ) = 0 := padicValRat_eq_zero_of_not_dvd_int hpm
  have hv2m : padicValRat p ((2 * m : ℤ) : ℚ) = 0 := padicValRat_eq_zero_of_not_dvd_int hp2m
  have hm0 : (m : ℚ) ≠ 0 := by intro h0; rw [h0] at hm; simp at hm; exact hB hm.symm
  cases P with
  | zero =>
    change (3 : ℤ) ∣ padicValRat p (1 : ℚ)
    rw [padicValRat.one]; exact dvd_zero 3
  | some x y h =>
    have heq := (curveB_nonsingular_iff hB x y).mp h
    by_cases hym : y = (m : ℚ)
    · subst hym
      have hval : (alphaVal hB (m : ℚ) hm (.some x (m : ℚ) h) : ℚ) = (2 * (m : ℚ))⁻¹ := by
        simp only [alphaVal, Algebra.algebraMap_self, RingHom.id_apply, ↓reduceDIte, Units.val_mk0]
      rw [hval, padicValRat.inv]
      have : (2 * (m : ℚ)) = ((2 * m : ℤ) : ℚ) := by push_cast; rfl
      rw [this, hv2m]; simp
    · have hval : (alphaVal hB (m : ℚ) hm (.some x y h) : ℚ) = y - (m : ℚ) := by
        simp only [alphaVal, Algebra.algebraMap_self, RingHom.id_apply, dif_neg hym, Units.val_mk0]
      rw [hval]
      by_cases hym' : y = -(m : ℚ)
      · subst hym'
        have : -(m : ℚ) - (m : ℚ) = -((2 * m : ℤ) : ℚ) := by push_cast; ring
        rw [this, padicValRat.neg, hv2m]; simp
      · have hy0_sub : y - (m : ℚ) ≠ 0 := sub_ne_zero.mpr hym
        have hy0_add : y + (m : ℚ) ≠ 0 := by intro h0; exact hym' (by linarith)
        have hx0 : x ≠ 0 := by
          intro h0; subst h0
          have : (y - (m : ℚ)) * (y + (m : ℚ)) = 0 := by linear_combination heq - hm
          rcases mul_eq_zero.mp this with h1 | h1
          · exact hy0_sub h1
          · exact hy0_add h1
        have hprod : (y - (m : ℚ)) * (y + (m : ℚ)) = x ^ 3 := by linear_combination heq - hm
        have hvprod : padicValRat p (y - (m : ℚ)) + padicValRat p (y + (m : ℚ)) =
            3 * padicValRat p x := by
          rw [← padicValRat.mul hy0_sub hy0_add, hprod, pow_succ, pow_succ, pow_one,
            padicValRat.mul (mul_ne_zero hx0 hx0) hx0, padicValRat.mul hx0 hx0]
          ring
        by_cases hvy : padicValRat p y < 0
        · have hy0 : y ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hvy; omega
          have hv_ym : padicValRat p (y - (m : ℚ)) = padicValRat p y := by
            rw [sub_eq_add_neg]
            have hlt : padicValRat p y < padicValRat p (-(m : ℚ)) := by
              rw [padicValRat.neg, hvm]; exact hvy
            have h1 := padicValRat.add_eq_min (p := p) (by rwa [← sub_eq_add_neg]) hy0
              (neg_ne_zero.mpr hm0) hlt.ne
            rw [h1, min_eq_left hlt.le]
          have hv_yp : padicValRat p (y + (m : ℚ)) = padicValRat p y := by
            have hlt : padicValRat p y < padicValRat p (m : ℚ) := by rw [hvm]; exact hvy
            have h1 := padicValRat.add_eq_min (p := p) hy0_add hy0 hm0 hlt.ne
            rw [h1, min_eq_left hlt.le]
          rw [hv_ym, hv_yp] at hvprod
          rw [hv_ym]
          omega
        · push Not at hvy
          have hle1 : 0 ≤ padicValRat p (y - (m : ℚ)) := by
            rw [sub_eq_add_neg]
            calc (0 : ℤ) ≤ min (padicValRat p y) (padicValRat p (-(m : ℚ))) := by
                  rw [padicValRat.neg, hvm]; exact le_min hvy le_rfl
              _ ≤ padicValRat p (y + -(m : ℚ)) := padicValRat.min_le_padicValRat_add (by rwa [← sub_eq_add_neg])
          have hle2 : 0 ≤ padicValRat p (y + (m : ℚ)) := by
            calc (0 : ℤ) ≤ min (padicValRat p y) (padicValRat p (m : ℚ)) := by
                  rw [hvm]; exact le_min hvy le_rfl
              _ ≤ padicValRat p (y + (m : ℚ)) := padicValRat.min_le_padicValRat_add hy0_add
          have hmin0 : min (padicValRat p (y - (m : ℚ))) (padicValRat p (y + (m : ℚ))) ≤ 0 := by
            have hdiff : (y + (m : ℚ)) + (-(y - (m : ℚ))) = ((2 * m : ℤ) : ℚ) := by push_cast; ring
            have hne2m : ((2 * m : ℤ) : ℚ) ≠ 0 := by
              intro h0
              have h2m0 : (2 * m : ℤ) = 0 := by exact_mod_cast h0
              exact hp2m (h2m0.symm ▸ dvd_zero _)
            have hle := padicValRat.min_le_padicValRat_add (p := p) (q := y + (m : ℚ))
              (r := -(y - (m : ℚ))) (by rw [hdiff]; exact hne2m)
            rw [hdiff, hv2m, padicValRat.neg, min_comm] at hle
            exact hle
          rcases le_or_gt (padicValRat p (y - (m : ℚ))) (padicValRat p (y + (m : ℚ))) with hle | hgt
          · rw [min_eq_left hle] at hmin0
            have h0 : padicValRat p (y - (m : ℚ)) = 0 := le_antisymm hmin0 hle1
            rw [h0]; exact dvd_zero 3
          · rw [min_eq_right hgt.le] at hmin0
            have h0 : padicValRat p (y + (m : ℚ)) = 0 := le_antisymm hmin0 hle2
            rw [h0, add_zero] at hvprod
            exact ⟨padicValRat p x, hvprod⟩

private lemma rat_is_cube_of_three_dvd_padicValRat (u : ℚˣ)
    (h : ∀ p : ℕ, p.Prime → (3 : ℤ) ∣ padicValRat p (u : ℚ)) :
    u ∈ cubesSubgroup ℚ := by
  have hnum0 : (u : ℚ).num ≠ 0 := Rat.num_ne_zero.mpr u.ne_zero
  have hden0 : (u : ℚ).den ≠ 0 := (u : ℚ).den_nz
  have hnat_cube : ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → 3 ∣ n.factorization p) →
      ∃ k : ℕ, k ^ 3 = n := by
    intro n hn h3
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 3), ?_⟩
    rw [← Finset.prod_pow]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_mul, Nat.div_mul_cancel (h3 p (Nat.prime_of_mem_primeFactors hp))]
  have hfac_div : ∀ p : ℕ, p.Prime →
      3 ∣ (u : ℚ).num.natAbs.factorization p ∧ 3 ∣ (u : ℚ).den.factorization p := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have hv := h p hp
    have hq : (u : ℚ) = ((u : ℚ).num : ℚ) / ((u : ℚ).den : ℚ) := (Rat.num_div_den (u : ℚ)).symm
    have hv_eq : padicValRat p (u : ℚ) =
        ((u : ℚ).num.natAbs.factorization p : ℤ) - ((u : ℚ).den.factorization p : ℤ) := by
      have h1 : padicValRat p (u : ℚ) = padicValRat p ((u : ℚ).num : ℚ) - padicValRat p ((u : ℚ).den : ℚ) := by
        conv_lhs => rw [hq]
        exact padicValRat.div (Int.cast_ne_zero.mpr hnum0) (Nat.cast_ne_zero.mpr hden0)
      rw [h1, padicValRat.of_int, padicValInt, padicValRat.of_nat,
        ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp]
    rw [hv_eq] at hv
    have hcop := (u : ℚ).reduced
    by_cases hp1 : p ∣ (u : ℚ).num.natAbs
    · have hp2 : ¬p ∣ (u : ℚ).den := fun h2 =>
        hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp1 h2)
      have hf2 : (u : ℚ).den.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp2
      rw [hf2] at hv ⊢
      exact ⟨by exact_mod_cast (by simpa using hv : (3 : ℤ) ∣ ((u : ℚ).num.natAbs.factorization p : ℤ)), dvd_zero 3⟩
    · have hf1 : (u : ℚ).num.natAbs.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp1
      rw [hf1] at hv ⊢
      refine ⟨dvd_zero 3, ?_⟩
      have : (3 : ℤ) ∣ ((u : ℚ).den.factorization p : ℤ) := by
        simpa using dvd_neg.mp (by simpa using hv)
      exact_mod_cast this
  obtain ⟨kn, hkn⟩ := hnat_cube (u : ℚ).num.natAbs (Int.natAbs_ne_zero.mpr hnum0)
    (fun p hp => (hfac_div p hp).1)
  obtain ⟨kd, hkd⟩ := hnat_cube (u : ℚ).den hden0 (fun p hp => (hfac_div p hp).2)
  have hkn0 : (kn : ℚ) ≠ 0 := by
    intro h0; have : kn = 0 := Nat.cast_eq_zero.mp h0
    rw [this] at hkn; simp at hkn; exact hnum0 (Int.natAbs_eq_zero.mp hkn.symm)
  have hkd0 : (kd : ℚ) ≠ 0 := by
    intro h0; have : kd = 0 := Nat.cast_eq_zero.mp h0
    rw [this] at hkd; simp at hkd; exact hden0 hkd.symm
  rcases Int.natAbs_eq (u : ℚ).num with hpos | hneg
  · refine ⟨Units.mk0 ((kn : ℚ) / (kd : ℚ)) (div_ne_zero hkn0 hkd0), ?_⟩
    ext
    change ((kn : ℚ) / (kd : ℚ)) ^ 3 = (u : ℚ)
    rw [div_pow, ← Rat.num_div_den (u : ℚ)]
    have hknQ : (kn : ℚ) ^ 3 = ((u : ℚ).num : ℚ) := by
      have : ((kn ^ 3 : ℕ) : ℤ) = (u : ℚ).num := by rw [hkn]; exact hpos.symm
      exact_mod_cast this
    have hkdQ : (kd : ℚ) ^ 3 = ((u : ℚ).den : ℚ) := by exact_mod_cast hkd
    rw [hknQ, hkdQ]
  · refine ⟨Units.mk0 (-((kn : ℚ) / (kd : ℚ))) (neg_ne_zero.mpr (div_ne_zero hkn0 hkd0)), ?_⟩
    ext
    change (-((kn : ℚ) / (kd : ℚ))) ^ 3 = (u : ℚ)
    rw [neg_pow, div_pow, ← Rat.num_div_den (u : ℚ)]
    have hknQ : -((kn : ℚ) ^ 3) = ((u : ℚ).num : ℚ) := by
      have : -((kn ^ 3 : ℕ) : ℤ) = (u : ℚ).num := by rw [hkn]; exact hneg.symm
      exact_mod_cast this
    have hkdQ : (kd : ℚ) ^ 3 = ((u : ℚ).den : ℚ) := by exact_mod_cast hkd
    rw [hkdQ, ← hknQ]; ring

/-- Bound on `|range(α_B)|` in the rational case `B = m²`. -/
lemma card_range_alphaHom_rat_le {B m : ℤ} (hB : (B : ℚ) ≠ 0) (hm : (m : ℚ) ^ 2 = (B : ℚ)) :
    Finite (Set.range (alphaHom hB (m : ℚ) hm)) ∧
      Nat.card (Set.range (alphaHom hB (m : ℚ) hm)) ≤ 3 ^ (6 * B.natAbs).primeFactors.card := by
  let S := (6 * B.natAbs).primeFactors
  have hψ_hom : ∀ p ∈ S, ∀ u v : ℚˣ,
      (padicValRat p ((u * v : ℚˣ) : ℚ) : ZMod 3) =
        (padicValRat p (u : ℚ) : ZMod 3) + (padicValRat p (v : ℚ) : ZMod 3) := by
    intro p hp u v
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rw [Units.val_mul, padicValRat.mul u.ne_zero v.ne_zero, Int.cast_add]
  let ψ : ℚˣ →* Multiplicative (S → ZMod 3) :=
    { toFun := fun u => Multiplicative.ofAdd (fun p => (padicValRat p.1 (u : ℚ) : ZMod 3))
      map_one' := by
        apply Multiplicative.toAdd.injective
        ext p; simp [padicValRat.one]
      map_mul' := fun u v => by
        apply Multiplicative.toAdd.injective
        ext p; exact hψ_hom p.1 p.2 u v }
  have hker : cubesSubgroup ℚ ≤ ψ.ker := by
    rintro _ ⟨u, rfl⟩
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    ext p
    have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one, Pi.zero_apply,
      powMonoidHom_apply]
    have hp3 : padicValRat p.1 ((u ^ 3 : ℚˣ) : ℚ) = 3 * padicValRat p.1 (u : ℚ) := by
      rw [Units.val_pow_eq_pow_val, pow_succ, pow_succ, pow_one,
        padicValRat.mul (mul_ne_zero u.ne_zero u.ne_zero) u.ne_zero,
        padicValRat.mul u.ne_zero u.ne_zero]
      ring
    rw [hp3]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (dvd_mul_right 3 _)
  let ψbar : ModCubes ℚ →* Multiplicative (S → ZMod 3) := QuotientGroup.lift (cubesSubgroup ℚ) ψ hker
  let f : Set.range (alphaHom hB (m : ℚ) hm) → (S → ZMod 3) :=
    fun x => Multiplicative.toAdd (ψbar (Additive.toMul x.1))
  have hf_inj : Function.Injective f := by
    rintro ⟨_, ⟨P, rfl⟩⟩ ⟨_, ⟨Q, rfl⟩⟩ hPQ
    apply Subtype.ext
    have hdiff : alphaHom hB (m : ℚ) hm (P - Q) = 0 := by
      have hPQ' : ψbar (QuotientGroup.mk (alphaVal hB (m : ℚ) hm (P - Q))) = 1 := by
        have h1 : Additive.toMul (alphaHom hB (m : ℚ) hm (P - Q)) =
            QuotientGroup.mk (alphaVal hB (m : ℚ) hm P) *
            (QuotientGroup.mk (alphaVal hB (m : ℚ) hm Q))⁻¹ := by
          have hadd := map_add (alphaHom hB (m : ℚ) hm) (P - Q) Q
          rw [sub_add_cancel] at hadd
          have hmul : Additive.toMul (alphaHom hB (m : ℚ) hm (P - Q)) *
              Additive.toMul (alphaHom hB (m : ℚ) hm Q) =
              Additive.toMul (alphaHom hB (m : ℚ) hm P) := hadd.symm
          exact eq_mul_inv_of_mul_eq hmul
        have h2 : ψbar (QuotientGroup.mk (alphaVal hB (m : ℚ) hm P)) =
            ψbar (QuotientGroup.mk (alphaVal hB (m : ℚ) hm Q)) :=
          Multiplicative.toAdd.injective hPQ
        change ψbar (Additive.toMul (alphaHom hB (m : ℚ) hm (P - Q))) = 1
        rw [h1, map_mul, map_inv, h2, mul_inv_cancel]
      have h3all : ∀ p : ℕ, p.Prime → (3 : ℤ) ∣ padicValRat p (alphaVal hB (m : ℚ) hm (P - Q) : ℚ) := by
        intro p hp
        by_cases hpS : p ∈ S
        · have h0 : (padicValRat p (alphaVal hB (m : ℚ) hm (P - Q) : ℚ) : ZMod 3) = 0 := by
            have := congrFun (congrArg Multiplicative.toAdd hPQ') ⟨p, hpS⟩
            simpa [ψbar, ψ] using this
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
        · have hndvd : ¬p ∣ 6 * B.natAbs := by
            intro hdvd; apply hpS
            exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, mul_ne_zero (by norm_num) (Int.natAbs_ne_zero.mpr (by exact_mod_cast hB))⟩
          exact three_dvd_padicValRat_alphaVal hB hm hp hndvd (P - Q)
      have hmem := rat_is_cube_of_three_dvd_padicValRat (alphaVal hB (m : ℚ) hm (P - Q)) h3all
      have hmk1 : (QuotientGroup.mk (alphaVal hB (m : ℚ) hm (P - Q)) : ModCubes ℚ) = 1 :=
        (modCubes_eq_one_iff _).mpr hmem
      change Additive.ofMul (QuotientGroup.mk (alphaVal hB (m : ℚ) hm (P - Q))) = Additive.ofMul 1
      rw [hmk1]
    have hadd := map_add (alphaHom hB (m : ℚ) hm) (P - Q) Q
    rw [sub_add_cancel, hdiff, zero_add] at hadd
    exact hadd
  have : Finite (Set.range (alphaHom hB (m : ℚ) hm)) := Finite.of_injective f hf_inj
  refine ⟨this, ?_⟩
  calc Nat.card (Set.range (alphaHom hB (m : ℚ) hm))
      ≤ Nat.card (S → ZMod 3) := Nat.card_le_card_of_injective f hf_inj
    _ = 3 ^ S.card := by simp [Nat.card_eq_fintype_card]

/- ### 3B: Quadratic case (`K = AdjoinRoot (X² - d)`, `X² - d` irreducible) -/

private lemma quadratic_numberField {d : ℤ}
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))] :
    NumberField (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
  let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
  have hpb := AdjoinRoot.powerBasis (Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 2) (d : ℚ))
  have : FiniteDimensional ℚ K := hpb.finite
  exact ⟨⟩

local instance quadratic_numberField_inst {d : ℤ}
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))] :
    NumberField (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :=
  quadratic_numberField

private lemma quadratic_finrank {d : ℤ}
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))] :
    Module.finrank ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = 2 := by
  let hpb := AdjoinRoot.powerBasis (Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 2) (d : ℚ))
  rw [hpb.finrank, AdjoinRoot.powerBasis_dim]
  compute_degree!

/-- Integer-valued valuation exponent `vExp v u : ℤ` at a height-1 prime `v` of `𝒪_K`. -/
noncomputable def vExp {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (u : Kˣ) : ℤ :=
  -Multiplicative.toAdd (WithZero.unzero (mt (Valuation.zero_iff (v.valuation K)).mp u.ne_zero))

lemma valuation_eq_exp_neg_vExp {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (u : Kˣ) :
    v.valuation K (u : K) = WithZero.coe (Multiplicative.ofAdd (-vExp v u)) := by
  unfold vExp
  rw [neg_neg, ofAdd_toAdd, WithZero.coe_unzero]

lemma vExp_mul {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (u w : Kˣ) :
    vExp v (u * w) = vExp v u + vExp v w := by
  have h1 := valuation_eq_exp_neg_vExp v (u * w)
  rw [Units.val_mul, map_mul, valuation_eq_exp_neg_vExp v u, valuation_eq_exp_neg_vExp v w,
    ← WithZero.coe_mul, ← ofAdd_add] at h1
  have h2 := Multiplicative.ofAdd.injective (WithZero.coe_injective h1)
  omega

lemma vExp_one {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    vExp v 1 = 0 := by
  have h1 := valuation_eq_exp_neg_vExp v 1
  rw [Units.val_one, map_one] at h1
  have h2 : (1 : WithZero (Multiplicative ℤ)) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) := rfl
  rw [h2] at h1
  have h3 := Multiplicative.ofAdd.injective (WithZero.coe_injective h1)
  omega

lemma vExp_pow {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (u : Kˣ) (n : ℕ) :
    vExp v (u ^ n) = n * vExp v u := by
  induction n with
  | zero => simp [vExp_one]
  | succ k ih => rw [pow_succ, vExp_mul, ih]; push_cast; ring

lemma vExp_algebraMap {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    (r : NumberField.RingOfIntegers K) (hr : r ≠ 0) :
    vExp v (Units.mk0 (algebraMap (NumberField.RingOfIntegers K) K r)
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hr)) =
      ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {r})).count v.asIdeal : ℤ) := by
  have h1 := valuation_eq_exp_neg_vExp v (Units.mk0 (algebraMap (NumberField.RingOfIntegers K) K r)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hr))
  simp only [Units.val_mk0] at h1
  have hsr : Ideal.span {r} ≠ ⊥ := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hr
  rw [v.valuation_of_algebraMap, v.intValuation_if_neg hr,
    Ideal.count_associates_factors_eq hsr v.isPrime v.ne_bot] at h1
  have h2 := Multiplicative.ofAdd.injective (WithZero.coe_injective h1)
  omega

/-- Number of height-1 primes of `𝒪_K` (`[K:ℚ] = 2`) lying over a rational prime `p` is at most 2. -/
private lemma card_primes_above_le_two {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    (T : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (hT : ∀ v ∈ T, (p : NumberField.RingOfIntegers K) ∈ v.asIdeal) :
    T.card ≤ 2 := by
  let R := NumberField.RingOfIntegers K
  have hdvd_each : ∀ v ∈ T, v.asIdeal ∣ Ideal.span {(p : R)} := fun v hv =>
    Ideal.dvd_span_singleton.mpr (hT v hv)
  have hprod_dvd : (∏ v ∈ T, v.asIdeal) ∣ Ideal.span {(p : R)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ hvw => by
      have hne : v.asIdeal ≠ w.asIdeal := fun h => hvw (IsDedekindDomain.HeightOneSpectrum.ext h)
      dsimp only [Function.onFun]
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hnot
      have h1 : v.asIdeal = v.asIdeal ⊔ w.asIdeal := v.isMaximal.eq_of_le hnot le_sup_left
      have h2 : w.asIdeal = v.asIdeal ⊔ w.asIdeal := w.isMaximal.eq_of_le hnot le_sup_right
      exact hne (h1.trans h2.symm)) hdvd_each
  have hnorm_p : Ideal.absNorm (Ideal.span {(p : R)}) = p ^ 2 := by
    rw [Ideal.absNorm_span_singleton]
    have h1 : Algebra.norm ℤ (p : R) = (p : ℤ) ^ Module.finrank ℤ R := by
      have : (p : R) = algebraMap ℤ R (p : ℤ) := by simp
      rw [this, Algebra.norm_algebraMap]
    have hfr : Module.finrank ℤ R = 2 := by
      rw [NumberField.RingOfIntegers.rank, hdeg]
    rw [h1, hfr]
    simp [Int.natAbs_pow]
  have hnorm_dvd : Ideal.absNorm (∏ v ∈ T, v.asIdeal) ∣ p ^ 2 := by
    rw [← hnorm_p]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hprod_dvd)
  rw [map_prod] at hnorm_dvd
  have hle_each : ∀ v ∈ T, p ≤ Ideal.absNorm v.asIdeal := by
    intro v hv
    have hd : Ideal.absNorm v.asIdeal ∣ p ^ 2 := by
      rw [← hnorm_p]
      exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd (hdvd_each v hv))
    have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
      rw [ne_eq, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
    obtain ⟨k, _, hkeq⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hk1 : 1 ≤ k := by
      by_contra h0; push Not at h0
      have : k = 0 := by omega
      rw [this, pow_zero] at hkeq; exact hne1 hkeq
    rw [hkeq]
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1
  have hpow_le : p ^ T.card ≤ p ^ 2 := by
    calc p ^ T.card = ∏ _v ∈ T, p := by simp
      _ ≤ ∏ v ∈ T, Ideal.absNorm v.asIdeal := Finset.prod_le_prod' hle_each
      _ ≤ p ^ 2 := Nat.le_of_dvd (pow_pos hp.pos 2) hnorm_dvd
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le

/-- Bound on `|(𝒪_K)ˣ / ((𝒪_K)ˣ)³| ≤ 9` for any quadratic number field `K`. -/
private lemma card_units_mod_cubes_le_nine {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) :
    let R := NumberField.RingOfIntegers K
    Finite (Rˣ ⧸ (powMonoidHom 3 : Rˣ →* Rˣ).range) ∧
      Nat.card (Rˣ ⧸ (powMonoidHom 3 : Rˣ →* Rˣ).range) ≤ 9 := by
  classical
  let R := NumberField.RingOfIntegers K
  let T := NumberField.Units.torsion K
  have hrank : NumberField.Units.rank K ≤ 1 := by
    unfold NumberField.Units.rank
    have h1 := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
    have h2 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  have hT3 : Nat.card (powMonoidHom 3 : T →* T).ker ≤ 3 := by
    let p : Polynomial K := Polynomial.X ^ 3 - 1
    have hp0 : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 3) (1 : K)
    have hpdeg : p.natDegree ≤ 3 := by
      dsimp only [p]; compute_degree!
    let g : (powMonoidHom 3 : T →* T).ker → {x : K // x ∈ p.roots.toFinset} := fun ζ =>
      ⟨((ζ.1.1 : R) : K), by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
        have hζ3 : ζ.1 ^ 3 = 1 := ζ.2
        have hval : (((ζ.1.1 : R) : K)) ^ 3 = 1 := by
          have := congrArg (fun u : T => ((u.1 : R) : K)) hζ3
          simpa using this
        simp [p, hval]⟩
    have hg_inj : Function.Injective g := by
      intro a b hab
      apply Subtype.ext; apply Subtype.ext; apply Units.ext; apply Subtype.ext
      exact congrArg (fun z : {x : K // x ∈ p.roots.toFinset} => z.1) hab
    calc Nat.card (powMonoidHom 3 : T →* T).ker
        ≤ Nat.card {x : K // x ∈ p.roots.toFinset} := Nat.card_le_card_of_injective g hg_inj
      _ = p.roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ ≤ 3 := hpdeg
  have hTquot : Nat.card (T ⧸ (powMonoidHom 3 : T →* T).range) ≤ 3 := by
    have hcard_mul := Subgroup.card_mul_index (powMonoidHom 3 : T →* T).range
    have hcard_ker := Subgroup.card_mul_index (powMonoidHom 3 : T →* T).ker
    have hrange_eq : Nat.card (powMonoidHom 3 : T →* T).range =
        Nat.card (T ⧸ (powMonoidHom 3 : T →* T).ker) :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange (powMonoidHom 3 : T →* T)).symm.toEquiv
    have hpos : 0 < Nat.card (powMonoidHom 3 : T →* T).range := Nat.card_pos
    have hidx_eq : (powMonoidHom 3 : T →* T).range.index = Nat.card (powMonoidHom 3 : T →* T).ker := by
      have h1 : Nat.card (powMonoidHom 3 : T →* T).range * (powMonoidHom 3 : T →* T).range.index =
          Nat.card T := hcard_mul
      have h2 : Nat.card (powMonoidHom 3 : T →* T).ker * Nat.card (powMonoidHom 3 : T →* T).range =
          Nat.card T := by
        rw [hrange_eq]; exact hcard_ker
      nlinarith
    rw [← Subgroup.index_eq_card, hidx_eq]
    exact hT3
  let π : (T ⧸ (powMonoidHom 3 : T →* T).range) × (Fin (NumberField.Units.rank K) → ZMod 3) →
      (Rˣ ⧸ (powMonoidHom 3 : Rˣ →* Rˣ).range) := fun p =>
    QuotientGroup.mk ((Quotient.out p.1).1 * ∏ i, (NumberField.Units.fundSystem K i) ^ ((p.2 i).val : ℤ))
  have hπ_surj : Function.Surjective π := by
    intro z
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨⟨ζ, e⟩, hu, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
    refine ⟨(QuotientGroup.mk ζ, fun i => (e i : ZMod 3)), ?_⟩
    dsimp only [π]
    rw [QuotientGroup.eq]
    have hζ_rel : (Quotient.out (QuotientGroup.mk ζ : T ⧸ (powMonoidHom 3 : T →* T).range))⁻¹ * ζ ∈
        (powMonoidHom 3 : T →* T).range :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
    obtain ⟨w, hw⟩ := hζ_rel
    have hmod : ∀ i, ∃ q : ℤ, e i - ((e i : ZMod 3).val : ℤ) = 3 * q := by
      intro i
      have h0 : ((e i - ((e i : ZMod 3).val : ℤ) : ℤ) : ZMod 3) = 0 := by simp
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
    choose q hq using hmod
    refine ⟨w.1 * ∏ i, (NumberField.Units.fundSystem K i) ^ (q i), ?_⟩
    change (w.1 * ∏ i, (NumberField.Units.fundSystem K i) ^ (q i)) ^ 3 =
      ((Quotient.out (QuotientGroup.mk ζ : T ⧸ (powMonoidHom 3 : T →* T).range)).1 *
        ∏ i, (NumberField.Units.fundSystem K i) ^ (((e i : ZMod 3).val : ℤ)))⁻¹ * u
    rw [hu, mul_pow, ← Finset.prod_pow]
    have hw' : w.1 ^ 3 = (Quotient.out (QuotientGroup.mk ζ : T ⧸ (powMonoidHom 3 : T →* T).range)).1⁻¹ * ζ.1 := by
      have := congrArg Subtype.val hw
      simpa using this
    rw [hw']
    rw [mul_inv, ← Finset.prod_inv_distrib]
    have hprod_eq : (∏ i, ((NumberField.Units.fundSystem K i) ^ (q i)) ^ 3) =
        (∏ i, ((NumberField.Units.fundSystem K i) ^ (((e i : ZMod 3).val : ℤ)))⁻¹) *
        (∏ i, (NumberField.Units.fundSystem K i) ^ (e i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add]
      congr 1; norm_cast; linarith [hq i]
    rw [hprod_eq]
    simp only [mul_assoc, mul_left_comm]
  have hfin : Finite (Rˣ ⧸ (powMonoidHom 3 : Rˣ →* Rˣ).range) := Finite.of_surjective π hπ_surj
  refine ⟨hfin, ?_⟩
  calc Nat.card (Rˣ ⧸ (powMonoidHom 3 : Rˣ →* Rˣ).range)
      ≤ Nat.card ((T ⧸ (powMonoidHom 3 : T →* T).range) × (Fin (NumberField.Units.rank K) → ZMod 3)) :=
        Nat.card_le_card_of_surjective π hπ_surj
    _ = Nat.card (T ⧸ (powMonoidHom 3 : T →* T).range) * 3 ^ (NumberField.Units.rank K) := by
        rw [Nat.card_prod]; simp [Nat.card_eq_fintype_card]
    _ ≤ 3 * 3 ^ 1 := Nat.mul_le_mul hTquot (Nat.pow_le_pow_right (by norm_num) hrank)
    _ = 9 := by norm_num

/-- For `v ∉ S_K` (primes not dividing `6 B`), `3 ∣ vExp v (alphaVal P)` in the quadratic case. -/
private lemma three_dvd_vExp_alphaVal_quad {d : ℤ} {m : ℕ} (hm0 : m ≠ 0)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))]
    (hB : (d : ℚ) * (m : ℚ) ^ 2 ≠ 0)
    (hδ : ((m : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) *
        AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ^ 2 =
      algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ((d : ℚ) * (m : ℚ) ^ 2)) :
    ∀ (v : IsDedekindDomain.HeightOneSpectrum
        (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))))),
      ((6 * (d * (m : ℤ) ^ 2) : ℤ) :
        NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) ∉ v.asIdeal →
      ∀ P : (curveB ((d : ℚ) * (m : ℚ) ^ 2)).Point,
        (3 : ℤ) ∣ vExp v (alphaVal hB ((m : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) *
          AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) hδ P) := by
  let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
  let R := NumberField.RingOfIntegers K
  let Bz : ℤ := d * (m : ℤ) ^ 2
  let B : ℚ := (d : ℚ) * (m : ℚ) ^ 2
  let δ : K := (m : K) * AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
  intro v hv P
  have hv_2 : v.valuation K (2 : K) = 1 := by
    have h2mem : (2 : R) ∉ v.asIdeal := by
      intro h2; apply hv
      have : ((6 * Bz : ℤ) : R) = (2 : R) * ((3 * Bz : ℤ) : R) := by
        rw [show (6 * Bz : ℤ) = 2 * (3 * Bz) by ring, Int.cast_mul]; norm_num
      rw [this]; exact v.asIdeal.mul_mem_right _ h2
    have h1 : v.valuation K (algebraMap R K (2 : R)) = 1 :=
      v.valuation_eq_one_iff_notMem.mpr h2mem
    have h2eq : algebraMap R K (2 : R) = (2 : K) := map_ofNat _ 2
    rwa [h2eq] at h1
  have hv_B : v.valuation K (algebraMap ℚ K B) = 1 := by
    have hBmem : (Bz : R) ∉ v.asIdeal := by
      intro hBm; apply hv
      have : ((6 * Bz : ℤ) : R) = (6 : R) * (Bz : R) := by rw [Int.cast_mul]; norm_num
      rw [this]; exact v.asIdeal.mul_mem_left _ hBm
    have h1 : v.valuation K (algebraMap R K (Bz : R)) = 1 :=
      v.valuation_eq_one_iff_notMem.mpr hBmem
    have hBK : algebraMap R K (Bz : R) = algebraMap ℚ K B := by
      rw [map_intCast]
      simp only [Bz, B, map_mul, map_pow, map_intCast, map_natCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rwa [hBK] at h1
  have hv_δ : v.valuation K δ = 1 := by
    have hsq : (v.valuation K δ) ^ 2 = 1 := by rw [← map_pow, hδ, hv_B]
    have hne0 : v.valuation K δ ≠ 0 := by intro h0; rw [h0] at hsq; simp at hsq
    obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hne0
    rw [← hg] at hsq ⊢
    have h2 : (Multiplicative.toAdd g) * 2 = 0 := by
      have : (WithZero.coe (g ^ 2) : WithZero (Multiplicative ℤ)) = WithZero.coe 1 := by
        simpa [sq] using hsq
      have hg2 : g ^ 2 = 1 := WithZero.coe_injective this
      have := congrArg Multiplicative.toAdd hg2
      simp only [toAdd_pow, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat] at this
      linarith
    have hg0 : Multiplicative.toAdd g = 0 := by omega
    have hg1 : g = 1 := Multiplicative.toAdd.injective (by simpa using hg0)
    rw [hg1]; rfl
  have hv_2δ : v.valuation K (2 * δ) = 1 := by rw [map_mul, hv_2, hv_δ, mul_one]
  cases P with
  | zero =>
    change (3 : ℤ) ∣ vExp v 1
    rw [vExp_one]; exact dvd_zero 3
  | some x y h =>
    have heq := (curveB_nonsingular_iff hB x y).mp h
    have hny : algebraMap ℚ K y ≠ δ := by
      intro hyδ
      have hsq : (y : ℚ) ^ 2 = (d : ℚ) * (m : ℚ) ^ 2 := by
        have := congrArg (· ^ 2) hyδ
        rw [hδ, ← map_pow] at this
        exact (RingHom.injective (algebraMap ℚ K)) this
      have hfac : Polynomial.X ^ 2 - Polynomial.C (d : ℚ) =
          (Polynomial.X - Polynomial.C (y / (m : ℚ))) * (Polynomial.X + Polynomial.C (y / (m : ℚ))) := by
        have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
        have hd_eq : (d : ℚ) = (y / (m : ℚ)) ^ 2 := by field_simp [hmQ]; linarith
        rw [hd_eq, Polynomial.C_pow]; ring
      have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) := Fact.out
      rcases hirr.isUnit_or_isUnit hfac with hu | hu
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h1 : (Polynomial.X - Polynomial.C (y / (m : ℚ))).natDegree = 1 := by compute_degree!
        omega
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h1 : (Polynomial.X + Polynomial.C (y / (m : ℚ))).natDegree = 1 := by compute_degree!
        omega
    have hpy : algebraMap ℚ K y + δ ≠ 0 := by
      intro h0
      have : algebraMap ℚ K (-y) = δ := by rw [map_neg]; linear_combination -h0
      have hsq : (-y : ℚ) ^ 2 = (d : ℚ) * (m : ℚ) ^ 2 := by
        have := congrArg (· ^ 2) this
        rw [hδ, ← map_pow] at this
        exact (RingHom.injective (algebraMap ℚ K)) this
      have hfac : Polynomial.X ^ 2 - Polynomial.C (d : ℚ) =
          (Polynomial.X - Polynomial.C ((-y) / (m : ℚ))) * (Polynomial.X + Polynomial.C ((-y) / (m : ℚ))) := by
        have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
        have hd_eq : (d : ℚ) = ((-y) / (m : ℚ)) ^ 2 := by field_simp [hmQ]; linarith
        rw [hd_eq, Polynomial.C_pow]; ring
      have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) := Fact.out
      rcases hirr.isUnit_or_isUnit hfac with hu | hu
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h1 : (Polynomial.X - Polynomial.C ((-y) / (m : ℚ))).natDegree = 1 := by compute_degree!
        omega
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h1 : (Polynomial.X + Polynomial.C ((-y) / (m : ℚ))).natDegree = 1 := by compute_degree!
        omega
    have hval_eq : alphaVal hB δ hδ (.some x y h) = Units.mk0 (algebraMap ℚ K y - δ) (sub_ne_zero.mpr hny) := by
      simp only [alphaVal, dif_neg hny]
    rw [hval_eq]
    set u₁ := Units.mk0 (algebraMap ℚ K y - δ) (sub_ne_zero.mpr hny)
    set u₂ := Units.mk0 (algebraMap ℚ K y + δ) hpy
    have hprodK : (algebraMap ℚ K y - δ) * (algebraMap ℚ K y + δ) = (algebraMap ℚ K x) ^ 3 := by
      have := congrArg (algebraMap ℚ K) heq
      simp only [map_pow, map_add] at this
      have hδ' : δ ^ 2 = algebraMap ℚ K ((d : ℚ) * (m : ℚ) ^ 2) := hδ
      linear_combination this - hδ'
    have hxK0 : algebraMap ℚ K x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hprodK
      rcases mul_eq_zero.mp hprodK with h1 | h1
      · exact sub_ne_zero.mpr hny h1
      · exact hpy h1
    set ux := Units.mk0 (algebraMap ℚ K x) hxK0
    have hu12 : u₁ * u₂ = ux ^ 3 := by
      ext
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, u₁, u₂, ux, Units.val_mk0]
      exact hprodK
    have hvsum : vExp v u₁ + vExp v u₂ = 3 * vExp v ux := by
      rw [← vExp_mul, hu12, vExp_pow]; norm_num
    by_cases hvy : 1 < v.valuation K (algebraMap ℚ K y)
    · have hyK0 : algebraMap ℚ K y ≠ 0 := by intro h0; rw [h0, map_zero] at hvy; exact not_lt_of_ge bot_le hvy
      set uy := Units.mk0 (algebraMap ℚ K y) hyK0
      have hv1 : v.valuation K (u₁ : K) = v.valuation K (uy : K) := by
        change v.valuation K (algebraMap ℚ K y - δ) = v.valuation K (algebraMap ℚ K y)
        have hsub : algebraMap ℚ K y - δ = algebraMap ℚ K y + (-δ) := sub_eq_add_neg _ _
        rw [hsub]
        exact Valuation.map_add_eq_of_lt_left (v.valuation K) (by rw [Valuation.map_neg, hv_δ]; exact hvy)
      have hv2 : v.valuation K (u₂ : K) = v.valuation K (uy : K) := by
        change v.valuation K (algebraMap ℚ K y + δ) = v.valuation K (algebraMap ℚ K y)
        exact Valuation.map_add_eq_of_lt_left (v.valuation K) (by rw [hv_δ]; exact hvy)
      have he1 : vExp v u₁ = vExp v uy := by
        rw [valuation_eq_exp_neg_vExp, valuation_eq_exp_neg_vExp] at hv1
        have := Multiplicative.ofAdd.injective (WithZero.coe_injective hv1); omega
      have he2 : vExp v u₂ = vExp v uy := by
        rw [valuation_eq_exp_neg_vExp, valuation_eq_exp_neg_vExp] at hv2
        have := Multiplicative.ofAdd.injective (WithZero.coe_injective hv2); omega
      rw [he1, he2] at hvsum
      rw [he1]
      omega
    · push Not at hvy
      have hv1_le : v.valuation K (u₁ : K) ≤ 1 := by
        change v.valuation K (algebraMap ℚ K y - δ) ≤ 1
        exact le_trans (Valuation.map_sub _ _ _) (max_le hvy hv_δ.le)
      have hv2_le : v.valuation K (u₂ : K) ≤ 1 := by
        change v.valuation K (algebraMap ℚ K y + δ) ≤ 1
        exact le_trans (Valuation.map_add _ _ _) (max_le hvy hv_δ.le)
      have hmax1 : 1 ≤ max (v.valuation K (u₂ : K)) (v.valuation K (u₁ : K)) := by
        calc (1 : WithZero (Multiplicative ℤ))
            = v.valuation K (2 * δ) := hv_2δ.symm
          _ = v.valuation K ((u₂ : K) - (u₁ : K)) := by
              congr 1; simp only [u₁, u₂, Units.val_mk0]; ring
          _ ≤ max (v.valuation K (u₂ : K)) (v.valuation K (u₁ : K)) := Valuation.map_sub _ _ _
      rcases le_max_iff.mp hmax1 with h2_ge | h1_ge
      · have hv2_eq : v.valuation K (u₂ : K) = 1 := le_antisymm hv2_le h2_ge
        have he2_0 : vExp v u₂ = 0 := by
          rw [valuation_eq_exp_neg_vExp] at hv2_eq
          have h0 : (1 : WithZero (Multiplicative ℤ)) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) := rfl
          rw [h0] at hv2_eq
          have := Multiplicative.ofAdd.injective (WithZero.coe_injective hv2_eq); omega
        rw [he2_0, add_zero] at hvsum
        exact ⟨vExp v ux, hvsum⟩
      · have hv1_eq : v.valuation K (u₁ : K) = 1 := le_antisymm hv1_le h1_ge
        have he1_0 : vExp v u₁ = 0 := by
          rw [valuation_eq_exp_neg_vExp] at hv1_eq
          have h0 : (1 : WithZero (Multiplicative ℤ)) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) := rfl
          rw [h0] at hv1_eq
          have := Multiplicative.ofAdd.injective (WithZero.coe_injective hv1_eq); omega
        rw [he1_0]; exact dvd_zero 3

/-- Selmer-group bound in the quadratic case:
`|range(α_B)| ≤ 9 * 3^(2 * ω(6|B|)) * |Cl(𝒪_K)[3]|`. -/
lemma card_range_alphaHom_quad_le {d : ℤ} {m : ℕ} (hm0 : m ≠ 0)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))]
    (hB : (d : ℚ) * (m : ℚ) ^ 2 ≠ 0)
    (hδ : ((m : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) *
        AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ^ 2 =
      algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ((d : ℚ) * (m : ℚ) ^ 2)) :
    Finite (Set.range (alphaHom hB
        ((m : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) *
          AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) hδ)) ∧
      Nat.card (Set.range (alphaHom hB
        ((m : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) *
          AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) hδ)) ≤
        9 * 3 ^ (2 * (6 * (d * (m : ℤ) ^ 2).natAbs).primeFactors.card) *
          Nat.card {x : ClassGroup (NumberField.RingOfIntegers
            (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) // x ^ 3 = 1} := by
  classical
  let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
  let R := NumberField.RingOfIntegers K
  let Bz : ℤ := d * (m : ℤ) ^ 2
  let B : ℚ := (d : ℚ) * (m : ℚ) ^ 2
  let δ : K := (m : K) * AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
  have hBz0 : Bz ≠ 0 := by
    intro h0; apply hB; dsimp only [Bz] at h0; exact_mod_cast h0
  have h6B_R : ((6 * Bz : ℤ) : R) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero (by norm_num) hBz0)
  have hI6B_ne : Ideal.span {((6 * Bz : ℤ) : R)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact h6B_R
  let nf6B := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((6 * Bz : ℤ) : R)})
  let S_K : Finset (IsDedekindDomain.HeightOneSpectrum R) :=
    nf6B.toFinset.attach.image fun P =>
      ⟨P.1,
        Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P.1 (Multiset.mem_toFinset.mp P.2)),
        (UniqueFactorizationMonoid.prime_of_normalized_factor P.1 (Multiset.mem_toFinset.mp P.2)).ne_zero⟩
  have hmem_SK : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
      ((6 * Bz : ℤ) : R) ∈ v.asIdeal ↔ v ∈ S_K := by
    intro v
    constructor
    · intro hv
      have hdvd : v.asIdeal ∣ Ideal.span {((6 * Bz : ℤ) : R)} := Ideal.dvd_span_singleton.mpr hv
      have hpr : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
      obtain ⟨Q, hQmem, hQassoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI6B_ne hpr.irreducible hdvd
      have hQeq : Q = v.asIdeal := associated_iff_eq.mp hQassoc.symm
      refine Finset.mem_image.mpr ⟨⟨Q, Multiset.mem_toFinset.mpr hQmem⟩, Finset.mem_attach _ _, ?_⟩
      exact IsDedekindDomain.HeightOneSpectrum.ext hQeq
    · intro hv
      obtain ⟨⟨Q, hQmem⟩, _, hQeq⟩ := Finset.mem_image.mp hv
      have hdvd : Q ∣ Ideal.span {((6 * Bz : ℤ) : R)} :=
        UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hQmem)
      have hvas : v.asIdeal = Q := by rw [← hQeq]
      rw [hvas]
      exact Ideal.dvd_span_singleton.mp hdvd
  have hSK_card : S_K.card ≤ 2 * (6 * Bz.natAbs).primeFactors.card := by
    let Pset := (6 * Bz.natAbs).primeFactors
    have hcov : ∀ v ∈ S_K, ∃ p ∈ Pset, (p : R) ∈ v.asIdeal := by
      intro v hv
      have h6Bmem : ((6 * Bz : ℤ) : R) ∈ v.asIdeal := (hmem_SK v).mpr hv
      have hnat_mem : ((6 * Bz.natAbs : ℕ) : R) ∈ v.asIdeal := by
        rcases Int.natAbs_eq Bz with hpos | hneg
        · have h1 : ((6 * Bz.natAbs : ℕ) : ℤ) = 6 * Bz := by
            rw [Nat.cast_mul, ← hpos]; rfl
          have h2 : ((6 * Bz.natAbs : ℕ) : R) = ((6 * Bz : ℤ) : R) := by
            rw [← Int.cast_natCast, h1]
          rw [h2]; exact h6Bmem
        · have h1 : ((6 * Bz.natAbs : ℕ) : ℤ) = -(6 * Bz) := by
            rw [Nat.cast_mul]; conv_rhs => rw [hneg]
            norm_num
          have h2 : ((6 * Bz.natAbs : ℕ) : R) = -((6 * Bz : ℤ) : R) := by
            rw [← Int.cast_natCast, h1, Int.cast_neg]
          rw [h2]; exact v.asIdeal.neg_mem h6Bmem
      have hprod_eq : (∏ p ∈ Pset, ((p : R) ^ (6 * Bz.natAbs).factorization p)) = ((6 * Bz.natAbs : ℕ) : R) := by
        have h1 := Nat.prod_factorization_pow_eq_self (n := 6 * Bz.natAbs)
          (mul_ne_zero (by norm_num) (Int.natAbs_ne_zero.mpr hBz0))
        rw [Finsupp.prod, Nat.support_factorization] at h1
        have h2 := congrArg (Nat.cast (R := R)) h1
        rw [Nat.cast_prod] at h2
        simp only [Nat.cast_pow] at h2
        exact h2
      rw [← hprod_eq] at hnat_mem
      obtain ⟨p, hpP, hppow⟩ := (v.isPrime.prod_mem_iff).mp hnat_mem
      exact ⟨p, hpP, v.isPrime.mem_of_pow_mem _ hppow⟩
    have hsub : S_K ⊆ Pset.biUnion (fun p => S_K.filter (fun v => (p : R) ∈ v.asIdeal)) := by
      intro v hv
      obtain ⟨p, hpP, hpv⟩ := hcov v hv
      exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_filter.mpr ⟨hv, hpv⟩⟩
    calc S_K.card
        ≤ (Pset.biUnion (fun p => S_K.filter (fun v => (p : R) ∈ v.asIdeal))).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ Pset, (S_K.filter (fun v => (p : R) ∈ v.asIdeal)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Pset, 2 := Finset.sum_le_sum fun p hp =>
          card_primes_above_le_two quadratic_finrank (Nat.prime_of_mem_primeFactors hp) _
            (fun v hv => (Finset.mem_filter.mp hv).2)
      _ = 2 * Pset.card := by simp [mul_comm]
  let ν0 : Kˣ →* Multiplicative (S_K → ZMod 3) :=
    { toFun := fun u => Multiplicative.ofAdd (fun v => (vExp v.1 u : ZMod 3))
      map_one' := by
        apply Multiplicative.toAdd.injective; ext v; simp [vExp_one]
      map_mul' := fun u w => by
        apply Multiplicative.toAdd.injective; ext v
        change (vExp v.1 (u * w) : ZMod 3) = (vExp v.1 u : ZMod 3) + (vExp v.1 w : ZMod 3)
        rw [vExp_mul, Int.cast_add] }
  have hν_ker : cubesSubgroup K ≤ ν0.ker := by
    rintro _ ⟨u, rfl⟩
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective; ext v
    simp only [ν0, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one, Pi.zero_apply,
      powMonoidHom_apply]
    rw [vExp_pow]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (dvd_mul_right 3 _)
  let R_alpha : AddSubgroup (Additive (ModCubes K)) :=
    { carrier := Set.range (alphaHom hB δ hδ)
      zero_mem' := ⟨0, map_zero _⟩
      add_mem' := by rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩; exact ⟨P + Q, map_add _ P Q⟩
      neg_mem' := by
        rintro _ ⟨P, rfl⟩
        refine ⟨-P, ?_⟩
        have hadd := map_add (alphaHom hB δ hδ) P (-P)
        rw [add_neg_cancel, map_zero] at hadd
        exact eq_neg_of_add_eq_zero_right hadd.symm }
  let ν : ModCubes K →* Multiplicative (S_K → ZMod 3) := QuotientGroup.lift (cubesSubgroup K) ν0 hν_ker
  let ν_add : R_alpha →+ (S_K → ZMod 3) :=
    { toFun := fun x => Multiplicative.toAdd (ν (Additive.toMul x.1))
      map_zero' := by simp [map_one]
      map_add' := fun x y => by
        change Multiplicative.toAdd (ν (Additive.toMul x.1 * Additive.toMul y.1)) =
          Multiplicative.toAdd (ν (Additive.toMul x.1)) + Multiplicative.toAdd (ν (Additive.toMul y.1))
        rw [map_mul, toAdd_mul] }
  have hker_all3 : ∀ x : ν_add.ker, ∃ u : Kˣ,
      (QuotientGroup.mk u : ModCubes K) = Additive.toMul x.1.1 ∧
      ∀ v : IsDedekindDomain.HeightOneSpectrum R, (3 : ℤ) ∣ vExp v u := by
    rintro ⟨⟨_, ⟨P, rfl⟩⟩, hxker⟩
    refine ⟨alphaVal hB δ hδ P, rfl, fun v => ?_⟩
    by_cases hv : v ∈ S_K
    · have h0 : (vExp v (alphaVal hB δ hδ P) : ZMod 3) = 0 := by
        have := congrFun hxker ⟨v, hv⟩
        change (vExp v (alphaVal hB δ hδ P) : ZMod 3) = 0 at this
        exact this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
    · exact three_dvd_vExp_alphaVal_quad hm0 hB hδ v (mt (hmem_SK v).mp hv) P
  have hexists_J : ∀ u : Kˣ, (∀ v : IsDedekindDomain.HeightOneSpectrum R, (3 : ℤ) ∣ vExp v u) →
      ∃ (r : R) (hr : r ≠ 0) (J : nonZeroDivisors (Ideal R)),
        (QuotientGroup.mk (Units.mk0 (algebraMap R K r)
          ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr)) : ModCubes K) =
          QuotientGroup.mk u ∧
        (J : Ideal R) ^ 3 = Ideal.span {r} := by
    intro u hall3
    obtain ⟨⟨a, b⟩, hu_eq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (u : K)
    dsimp only at hu_eq
    have hb0 : (b : R) ≠ 0 := nonZeroDivisors.coe_ne_zero b
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0, IsLocalization.mk'_zero] at hu_eq; exact u.ne_zero hu_eq.symm
    let r : R := a * (b : R) ^ 2
    have hr : r ≠ 0 := mul_ne_zero ha0 (pow_ne_zero 2 hb0)
    have hrK : algebraMap R K r = (u : K) * (algebraMap R K (b : R)) ^ 3 := by
      have hmul : algebraMap R K a = (u : K) * algebraMap R K (b : R) := by
        rw [← hu_eq, mul_comm, IsLocalization.mk'_spec' K a b]
      dsimp only [r]; rw [map_mul, map_pow, hmul]; ring
    have hmk_eq : (QuotientGroup.mk (Units.mk0 (algebraMap R K r)
        ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr)) : ModCubes K) =
        QuotientGroup.mk u := by
      rw [QuotientGroup.eq]
      refine ⟨(Units.mk0 (algebraMap R K (b : R)) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0))⁻¹, ?_⟩
      ext
      simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_mk0]
      rw [hrK, mul_inv, inv_pow, mul_comm ((u : K)⁻¹), mul_assoc, inv_mul_cancel₀ u.ne_zero, mul_one]
    have hr3 : ∀ P : Ideal R, P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {r}) →
        3 ∣ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {r})).count P := by
      intro P hPmem
      have hPpr := UniqueFactorizationMonoid.prime_of_normalized_factor P hPmem
      let vP : IsDedekindDomain.HeightOneSpectrum R := ⟨P, Ideal.isPrime_of_prime hPpr, hPpr.ne_zero⟩
      have hcnt_eq : ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {r})).count P : ℤ) =
          vExp vP (Units.mk0 (algebraMap R K r) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr)) :=
        (vExp_algebraMap vP r hr).symm
      have h3r : (3 : ℤ) ∣ vExp vP (Units.mk0 (algebraMap R K r)
          ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr)) := by
        have hrel : Units.mk0 (algebraMap R K r) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr) =
            u * (Units.mk0 (algebraMap R K (b : R)) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0)) ^ 3 := by
          ext; simpa using hrK
        rw [hrel, vExp_mul, vExp_pow]
        exact dvd_add (hall3 vP) (dvd_mul_right 3 _)
      rw [← hcnt_eq] at h3r
      exact_mod_cast h3r
    let nf := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {r})
    let J_ideal : Ideal R := ∏ P ∈ nf.toFinset, P ^ (nf.count P / 3)
    have hJ3 : J_ideal ^ 3 = Ideal.span {r} := by
      dsimp only [J_ideal]
      rw [← Finset.prod_pow]
      have hIr0 : Ideal.span {r} ≠ ⊥ := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hr
      conv_rhs => rw [← Ideal.prod_normalizedFactors_eq_self hIr0]
      change ∏ P ∈ nf.toFinset, (P ^ (nf.count P / 3)) ^ 3 = nf.prod
      rw [Finset.prod_multiset_count nf]
      refine Finset.prod_congr rfl fun P hP => ?_
      rw [← pow_mul, Nat.div_mul_cancel (hr3 P (Multiset.mem_toFinset.mp hP))]
    have hJ0 : J_ideal ∈ nonZeroDivisors (Ideal R) := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0; rw [h0, zero_pow (by norm_num)] at hJ3
      exact (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hr : Ideal.span {r} ≠ ⊥) hJ3.symm
    exact ⟨r, hr, ⟨J_ideal, hJ0⟩, hmk_eq, hJ3⟩
  have hcl_witness : ∀ x : ν_add.ker,
      ∃ (r : R) (hr : r ≠ 0) (J : nonZeroDivisors (Ideal R)),
        (QuotientGroup.mk (Units.mk0 (algebraMap R K r)
          ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr)) : ModCubes K) =
          Additive.toMul x.1.1 ∧
        (J : Ideal R) ^ 3 = Ideal.span {r} := by
    intro x
    obtain ⟨u, hu_eq, hall3⟩ := hker_all3 x
    obtain ⟨r, hr, J, hmk, hJ3⟩ := hexists_J u hall3
    exact ⟨r, hr, J, hmk.trans hu_eq, hJ3⟩
  let κ : ν_add.ker → {c : ClassGroup R // c ^ 3 = 1} := fun x =>
    let J := (hcl_witness x).choose_spec.choose_spec.choose
    ⟨ClassGroup.mk0 J, by
      rw [← map_pow]
      have hJ3 : ((J ^ 3 : nonZeroDivisors (Ideal R)) : Ideal R) = Ideal.span {(hcl_witness x).choose} := by
        rw [SubmonoidClass.coe_pow]
        exact (hcl_witness x).choose_spec.choose_spec.choose_spec.2
      rw [ClassGroup.mk0_eq_one_iff]
      exact ⟨(hcl_witness x).choose, hJ3⟩⟩
  let embedU : (Rˣ ⧸ (powMonoidHom 3 : Rˣ →* Rˣ).range) → ModCubes K :=
    QuotientGroup.lift (powMonoidHom 3 : Rˣ →* Rˣ).range
      ((QuotientGroup.mk' (cubesSubgroup K)).comp (Units.map (algebraMap R K).toMonoidHom))
      (by
        rintro _ ⟨ε, rfl⟩
        rw [MonoidHom.mem_ker]
        exact mk_cube_eq_one (Units.map (algebraMap R K).toMonoidHom ε))
  have hfiber_unit : ∀ x y : ν_add.ker, κ x = κ y →
      ∃ w : Rˣ ⧸ (powMonoidHom 3 : Rˣ →* Rˣ).range,
        Additive.toMul (x.1.1 - y.1.1) = embedU w := by
    intro x y hxy
    let rx := (hcl_witness x).choose
    have hrx : rx ≠ 0 := (hcl_witness x).choose_spec.choose
    let Jx := (hcl_witness x).choose_spec.choose_spec.choose
    have hmkx := (hcl_witness x).choose_spec.choose_spec.choose_spec.1
    have hJx3 := (hcl_witness x).choose_spec.choose_spec.choose_spec.2
    let ry := (hcl_witness y).choose
    have hry : ry ≠ 0 := (hcl_witness y).choose_spec.choose
    let Jy := (hcl_witness y).choose_spec.choose_spec.choose
    have hmky := (hcl_witness y).choose_spec.choose_spec.choose_spec.1
    have hJy3 := (hcl_witness y).choose_spec.choose_spec.choose_spec.2
    have hmk0_eq : ClassGroup.mk0 Jx = ClassGroup.mk0 Jy := congrArg Subtype.val hxy
    obtain ⟨a, b, ha0, hb0, hab_ideal⟩ := ClassGroup.mk0_eq_mk0_iff.mp hmk0_eq
    have hcubed : Ideal.span {a ^ 3 * rx} = Ideal.span {b ^ 3 * ry} := by
      have h3 := congrArg (· ^ 3) hab_ideal
      rw [mul_pow, mul_pow, hJx3, hJy3, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
        Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton] at h3
      exact h3
    obtain ⟨ε, hε⟩ := Ideal.span_singleton_eq_span_singleton.mp hcubed.symm
    refine ⟨QuotientGroup.mk ε, ?_⟩
    have hsub_toMul : Additive.toMul (x.1.1 - y.1.1) =
        Additive.toMul x.1.1 * (Additive.toMul y.1.1)⁻¹ := by
      rw [sub_eq_add_neg x.1.1 y.1.1, toMul_add, toMul_neg]
    rw [hsub_toMul, ← hmkx, ← hmky]
    change (QuotientGroup.mk (Units.mk0 (algebraMap R K rx) _) : ModCubes K) *
      (QuotientGroup.mk (Units.mk0 (algebraMap R K ry) _) : ModCubes K)⁻¹ =
      QuotientGroup.mk (Units.map (algebraMap R K).toMonoidHom ε)
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have haK : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha0
    have hbK : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0
    have hrxK : algebraMap R K rx ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hrx
    have hryK : algebraMap R K ry ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hry
    refine ⟨Units.mk0 (algebraMap R K a / algebraMap R K b) (div_ne_zero haK hbK), ?_⟩
    ext
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_mk0, Units.coe_map]
    change (algebraMap R K a / algebraMap R K b) ^ 3 =
      (algebraMap R K rx * (algebraMap R K ry)⁻¹)⁻¹ * algebraMap R K (ε : R)
    have hεK : algebraMap R K (b ^ 3 * ry * (ε : R)) = algebraMap R K (a ^ 3 * rx) :=
      congrArg (algebraMap R K) hε
    simp only [map_mul, map_pow] at hεK
    rw [div_pow, mul_inv, inv_inv]
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 3 hbK) hrxK)
    calc (algebraMap R K a) ^ 3 / (algebraMap R K b) ^ 3 * ((algebraMap R K b) ^ 3 * algebraMap R K rx)
        = (algebraMap R K a) ^ 3 * algebraMap R K rx := by
          rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 hbK)]
      _ = (algebraMap R K b) ^ 3 * algebraMap R K ry * algebraMap R K (ε : R) := hεK.symm
      _ = (algebraMap R K rx)⁻¹ * algebraMap R K ry * algebraMap R K (ε : R) *
            ((algebraMap R K b) ^ 3 * algebraMap R K rx) := by
          have : (algebraMap R K rx)⁻¹ * algebraMap R K rx = 1 := inv_mul_cancel₀ hrxK
          linear_combination -(algebraMap R K b) ^ 3 * algebraMap R K ry * algebraMap R K (ε : R) * this
  have ⟨hU_fin, hU_card⟩ := card_units_mod_cubes_le_nine (K := K) quadratic_finrank
  have : Finite (Rˣ ⧸ (powMonoidHom 3 : Rˣ →* Rˣ).range) := hU_fin
  have : Finite {c : ClassGroup R // c ^ 3 = 1} := inferInstance
  let inj_ker : ν_add.ker → {c : ClassGroup R // c ^ 3 = 1} × (Rˣ ⧸ (powMonoidHom 3 : Rˣ →* Rˣ).range) :=
    fun x =>
      let y0 := (⟨x, rfl⟩ : ∃ y : ν_add.ker, κ y = κ x).choose
      have hy0 : κ y0 = κ x := (⟨x, rfl⟩ : ∃ y : ν_add.ker, κ y = κ x).choose_spec
      (κ x, (hfiber_unit x y0 hy0.symm).choose)
  have hinj_ker : Function.Injective inj_ker := by
    intro x₁ x₂ h12
    have hκeq : κ x₁ = κ x₂ := congrArg Prod.fst h12
    have hy0_eq : (⟨x₁, rfl⟩ : ∃ y : ν_add.ker, κ y = κ x₁).choose =
        (⟨x₂, rfl⟩ : ∃ y : ν_add.ker, κ y = κ x₂).choose := by
      congr 1
      ext y; rw [hκeq]
    have hw_eq := congrArg Prod.snd h12
    dsimp only [inj_ker] at hw_eq
    have h1 := (hfiber_unit x₁ (⟨x₁, rfl⟩ : ∃ y : ν_add.ker, κ y = κ x₁).choose
      ((⟨x₁, rfl⟩ : ∃ y : ν_add.ker, κ y = κ x₁).choose_spec).symm).choose_spec
    have h2 := (hfiber_unit x₂ (⟨x₂, rfl⟩ : ∃ y : ν_add.ker, κ y = κ x₂).choose
      ((⟨x₂, rfl⟩ : ∃ y : ν_add.ker, κ y = κ x₂).choose_spec).symm).choose_spec
    have hsub_eq : x₁.1.1 - (⟨x₁, rfl⟩ : ∃ y : ν_add.ker, κ y = κ x₁).choose.1.1 =
        x₂.1.1 - (⟨x₂, rfl⟩ : ∃ y : ν_add.ker, κ y = κ x₂).choose.1.1 := by
      apply Additive.toMul.injective
      rw [h1, h2]
      exact congrArg embedU hw_eq
    rw [hy0_eq] at hsub_eq
    exact Subtype.ext (Subtype.ext (sub_left_injective hsub_eq))
  have : Finite ν_add.ker := Finite.of_injective inj_ker hinj_ker
  have hker_card : Nat.card ν_add.ker ≤ 9 * Nat.card {c : ClassGroup R // c ^ 3 = 1} := by
    calc Nat.card ν_add.ker
        ≤ Nat.card ({c : ClassGroup R // c ^ 3 = 1} × (Rˣ ⧸ (powMonoidHom 3 : Rˣ →* Rˣ).range)) :=
          Nat.card_le_card_of_injective inj_ker hinj_ker
      _ = Nat.card {c : ClassGroup R // c ^ 3 = 1} * Nat.card (Rˣ ⧸ (powMonoidHom 3 : Rˣ →* Rˣ).range) :=
          Nat.card_prod _ _
      _ ≤ Nat.card {c : ClassGroup R // c ^ 3 = 1} * 9 := Nat.mul_le_mul_left _ hU_card
      _ = 9 * Nat.card {c : ClassGroup R // c ^ 3 = 1} := mul_comm _ _
  have hquot_equiv := QuotientAddGroup.quotientKerEquivRange ν_add
  have : Finite (R_alpha ⧸ ν_add.ker) :=
    Finite.of_equiv ν_add.range hquot_equiv.symm.toEquiv
  have htot_eq : Nat.card R_alpha =
      Nat.card ν_add.ker * Nat.card ν_add.range := by
    have hmul := AddSubgroup.card_mul_index ν_add.ker
    rw [AddSubgroup.index_eq_card] at hmul
    rw [← hmul, Nat.card_congr hquot_equiv.toEquiv]
  have hfin_tot : Finite R_alpha := by
    apply Nat.finite_of_card_ne_zero
    rw [htot_eq]
    exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  have hfin_set : Finite (Set.range (alphaHom hB δ hδ)) := hfin_tot
  refine ⟨hfin_set, ?_⟩
  have hrange_card : Nat.card ν_add.range ≤ 3 ^ (2 * (6 * Bz.natAbs).primeFactors.card) := by
    calc Nat.card ν_add.range
        ≤ Nat.card (S_K → ZMod 3) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = 3 ^ S_K.card := by simp [Nat.card_eq_fintype_card]
      _ ≤ 3 ^ (2 * (6 * Bz.natAbs).primeFactors.card) := Nat.pow_le_pow_right (by norm_num) hSK_card
  calc Nat.card (Set.range (alphaHom hB δ hδ))
      = Nat.card R_alpha := rfl
    _ = Nat.card ν_add.ker * Nat.card ν_add.range := htot_eq
    _ ≤ (9 * Nat.card {c : ClassGroup R // c ^ 3 = 1}) *
        3 ^ (2 * (6 * Bz.natAbs).primeFactors.card) := Nat.mul_le_mul hker_card hrange_card
    _ = 9 * 3 ^ (2 * (6 * Bz.natAbs).primeFactors.card) *
        Nat.card {c : ClassGroup R // c ^ 3 = 1} := by ring

/- ## Section 4: Naive Height and Mordell–Weil Finite Generation -/

/-- Multiplicative naive height `max(|num|, den)` of a rational number. -/
def ratH (x : ℚ) : ℕ := max x.num.natAbs x.den

lemma ratH_pos (x : ℚ) : 1 ≤ ratH x := le_trans x.den_pos (le_max_right _ _)

/-- Naive height of a rational point on `E_B`. -/
def ptH {B : ℚ} : (curveB B).Point → ℕ
  | 0 => 1
  | .some x _ _ => ratH x

lemma ptH_pos {B : ℚ} (P : (curveB B).Point) : 1 ≤ ptH P := by
  cases P with
  | zero => exact le_rfl
  | some x _ _ => exact ratH_pos x

lemma ratH_div_le (n : ℤ) (d : ℕ) (hd : 0 < d) : ratH ((n : ℚ) / d) ≤ max n.natAbs d := by
  set q : ℚ := (n : ℚ) / d
  have hcross : q.num * (d : ℤ) = n * (q.den : ℤ) := by
    have hq : (q.num : ℚ) / (q.den : ℚ) = (n : ℚ) / (d : ℚ) := Rat.num_div_den q
    have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hmul : (q.num : ℚ) * (d : ℚ) = (n : ℚ) * (q.den : ℚ) := by
      field_simp [hqden, hdQ] at hq; linarith
    exact_mod_cast hmul
  have hcross_nat : q.num.natAbs * d = n.natAbs * q.den := by
    have := congrArg Int.natAbs hcross
    simpa [Int.natAbs_mul] using this
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hden_dvd : q.den ∣ d :=
    hcop.symm.dvd_of_dvd_mul_left ⟨n.natAbs, hcross_nat.trans (mul_comm _ _)⟩
  have hden_le : q.den ≤ d := Nat.le_of_dvd hd hden_dvd
  have hnum_le : q.num.natAbs ≤ n.natAbs := by
    by_cases hn0 : n.natAbs = 0
    · have : q.num.natAbs * d = 0 := by rw [hcross_nat, hn0, zero_mul]
      have hq0 : q.num.natAbs = 0 := (mul_eq_zero.mp this).resolve_right hd.ne'
      omega
    · have hnum_dvd : q.num.natAbs ∣ n.natAbs :=
        hcop.dvd_of_dvd_mul_right ⟨d, hcross_nat.symm⟩
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hnum_dvd
  exact max_le (le_trans hnum_le (le_max_left _ _)) (le_trans hden_le (le_max_right _ _))

lemma ratH_mul_gcd_ge (n : ℤ) (d : ℕ) (hd : 0 < d) :
    max n.natAbs d ≤ ratH ((n : ℚ) / d) * Nat.gcd n.natAbs d := by
  set q : ℚ := (n : ℚ) / d
  set g := Nat.gcd n.natAbs d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hcross : q.num * (d : ℤ) = n * (q.den : ℤ) := by
    have hq : (q.num : ℚ) / (q.den : ℚ) = (n : ℚ) / (d : ℚ) := Rat.num_div_den q
    have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hmul : (q.num : ℚ) * (d : ℚ) = (n : ℚ) * (q.den : ℚ) := by
      field_simp [hqden, hdQ] at hq; linarith
    exact_mod_cast hmul
  have hcross_nat : q.num.natAbs * d = n.natAbs * q.den := by
    have := congrArg Int.natAbs hcross
    simpa [Int.natAbs_mul] using this
  have hcop_nd : Nat.Coprime (n.natAbs / g) (d / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcross_red : q.num.natAbs * (d / g) = (n.natAbs / g) * q.den := by
    apply Nat.eq_of_mul_eq_mul_right hg_pos
    calc q.num.natAbs * (d / g) * g = q.num.natAbs * (d / g * g) := by ring
      _ = q.num.natAbs * d := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
      _ = n.natAbs * q.den := hcross_nat
      _ = (n.natAbs / g * g) * q.den := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
      _ = (n.natAbs / g) * q.den * g := by ring
  have hcop_q : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hdvd1 : q.den ∣ d / g :=
    hcop_q.symm.dvd_of_dvd_mul_left ⟨n.natAbs / g, hcross_red.trans (mul_comm _ _)⟩
  have hdvd2 : d / g ∣ q.den :=
    hcop_nd.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, hcross_red.symm.trans (mul_comm _ _)⟩
  have hden_eq : d / g = q.den := Nat.dvd_antisymm hdvd2 hdvd1
  have hnum_eq : n.natAbs / g = q.num.natAbs := by
    have hqden_pos : 0 < q.den := q.den_pos
    have : q.num.natAbs * q.den = (n.natAbs / g) * q.den := by rwa [hden_eq] at hcross_red
    exact (Nat.eq_of_mul_eq_mul_right hqden_pos this).symm
  have hd_eq : d = q.den * g := by rw [← hden_eq, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  have hn_eq : n.natAbs = q.num.natAbs * g := by rw [← hnum_eq, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  exact max_le (by rw [hn_eq]; exact Nat.mul_le_mul_right g (le_max_left _ _))
    (by rw [hd_eq]; exact Nat.mul_le_mul_right g (le_max_right _ _))

lemma ratH_div_nine_ge (x : ℚ) : ratH x ≤ 9 * ratH (x / 9) := by
  have hx : x / 9 = (x.num : ℚ) / ((9 * x.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x]
    push_cast; ring
  rw [hx]
  have hg : Nat.gcd x.num.natAbs (9 * x.den) ∣ 9 := by
    have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
    rw [Nat.Coprime.gcd_mul_right_cancel_right 9 hcop.symm]
    exact Nat.gcd_dvd_right _ 9
  have hgle : Nat.gcd x.num.natAbs (9 * x.den) ≤ 9 := Nat.le_of_dvd (by norm_num) hg
  have hge := ratH_mul_gcd_ge x.num (9 * x.den) (by positivity [x.den_pos])
  calc ratH x ≤ max x.num.natAbs (9 * x.den) := max_le_max_left _ (by omega)
    _ ≤ ratH ((x.num : ℚ) / (9 * x.den : ℕ)) * Nat.gcd x.num.natAbs (9 * x.den) := hge
    _ ≤ ratH ((x.num : ℚ) / (9 * x.den : ℕ)) * 9 := Nat.mul_le_mul_left _ hgle
    _ = 9 * ratH ((x.num : ℚ) / (9 * x.den : ℕ)) := mul_comm _ _

/-- Only finitely many points on `E_B` have naive height `≤ M`. -/
lemma ptH_finite {B : ℚ} (hB : B ≠ 0) (M : ℕ) :
    Set.Finite {P : (curveB B).Point | ptH P ≤ M} := by
  let Sx : Finset ℚ := ((Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ Finset.Icc 1 M).image
    (fun p => (p.1 : ℚ) / (p.2 : ℚ))
  have hsub : {P : (curveB B).Point | ptH P ≤ M} ⊆
      ({0} : Set (curveB B).Point) ∪ ⋃ x ∈ (Sx : Set ℚ), {P : (curveB B).Point |
        ∃ y h, P = .some x y h} := by
    intro P hP
    cases P with
    | zero => exact Or.inl rfl
    | some x y h =>
      right
      refine Set.mem_iUnion₂.mpr ⟨x, ?_, y, h, rfl⟩
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨(x.num, x.den), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩,
        Rat.num_div_den x⟩
      · have h1 : x.num.natAbs ≤ M := le_trans (le_max_left _ _) hP
        omega
      · exact ⟨x.den_pos, le_trans (le_max_right _ _) hP⟩
  refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton 0)
    (Set.Finite.biUnion Sx.finite_toSet fun x _ => ?_)) hsub
  -- For fixed x, at most 2 points (x, y) satisfy y^2 = x^3 + B!
  by_cases hex : ∃ y₀ : ℚ, y₀ ^ 2 = x ^ 3 + B
  · obtain ⟨y₀, hy₀⟩ := hex
    have hsub2 : {P : (curveB B).Point | ∃ y h, P = .some x y h} ⊆
        {.some x y₀ ((curveB_nonsingular_iff hB x y₀).mpr hy₀),
         .some x (-y₀) ((curveB_nonsingular_iff hB x (-y₀)).mpr (by linear_combination hy₀))} := by
      rintro P ⟨y, h, rfl⟩
      have heq := (curveB_nonsingular_iff hB x y).mp h
      have hfac : (y - y₀) * (y + y₀) = 0 := by linear_combination heq - hy₀
      rcases mul_eq_zero.mp hfac with h1 | h1
      · left; exact point_some_eq rfl (by linarith)
      · right; exact point_some_eq rfl (by linarith)
    exact Set.Finite.subset (Set.toFinite _) hsub2
  · have hemp : {P : (curveB B).Point | ∃ y h, P = .some x y h} = ∅ := by
      ext P; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, h, rfl⟩; exact hex ⟨y, (curveB_nonsingular_iff hB x y).mp h⟩
    rw [hemp]; exact Set.finite_empty

/-- Cubic height growth under the 3-isogeny `φ_B`: `ptH P ^ 3 ≤ 8 * |B|^2 * ptH (φ_B P)`. -/
lemma ptH_phiHom_ge {B : ℤ} (hB : (B : ℚ) ≠ 0) (P : (curveB (B : ℚ)).Point) :
    ptH P ^ 3 ≤ 8 * B.natAbs ^ 2 * ptH (phiHom (B : ℚ) hB P) := by
  have hBpos : 1 ≤ B.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (by exact_mod_cast hB))
  cases P with
  | zero =>
    change 1 ^ 3 ≤ 8 * B.natAbs ^ 2 * 1
    nlinarith
  | some x y h =>
    change ratH x ^ 3 ≤ 8 * B.natAbs ^ 2 * ptH (phiFun (B : ℚ) hB (.some x y h))
    by_cases hx : x = 0
    · subst hx
      simp only [phiFun, ↓reduceDIte, ptH, ratH]
      norm_num
      nlinarith
    · simp only [phiFun, dif_neg hx, ptH]
      set a : ℤ := x.num
      set d : ℕ := x.den
      have hd : 0 < d := x.den_pos
      have ha0 : a ≠ 0 := Rat.num_ne_zero.mpr hx
      have ha_pos : 1 ≤ a.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha0)
      have hcop : Nat.Coprime a.natAbs d := x.reduced
      have hx_div : (x ^ 3 + 4 * (B : ℚ)) / x ^ 2 =
          ((a ^ 3 + 4 * B * (d : ℤ) ^ 3 : ℤ) : ℚ) / ((a.natAbs ^ 2 * d : ℕ) : ℚ) := by
        have hx' : x = (a : ℚ) / (d : ℚ) := (Rat.num_div_den x).symm
        have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha0
        have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        have ha_sq : (a.natAbs : ℚ) ^ 2 = (a : ℚ) ^ 2 := by
          have := congrArg (Int.cast (R := ℚ)) (Int.natAbs_sq a)
          simp only [Int.cast_pow, Int.cast_natCast] at this
          exact this
        rw [hx']; push_cast; rw [ha_sq]; field_simp [haQ, hdQ]
      rw [hx_div]
      set numZ : ℤ := a ^ 3 + 4 * B * (d : ℤ) ^ 3
      set denN : ℕ := a.natAbs ^ 2 * d
      have hden_pos : 0 < denN := mul_pos (pow_pos ha_pos 2) hd
      have hgcd_dvd : Nat.gcd numZ.natAbs denN ∣ 4 * B.natAbs := by
        have h1 : Nat.gcd numZ.natAbs (a.natAbs ^ 2 * d) ∣ 4 * B.natAbs * d ^ 3 := by
          have hdvd_num : Nat.gcd numZ.natAbs denN ∣ numZ.natAbs := Nat.gcd_dvd_left _ _
          have hdvd_den : Nat.gcd numZ.natAbs denN ∣ denN := Nat.gcd_dvd_right _ _
          -- Wait: gcd(numZ.natAbs, d) = 1 since gcd(a.natAbs, d) = 1!
          have hcop_d : Nat.Coprime numZ.natAbs d := by
            apply Nat.Coprime.symm
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hne1
            obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
            have hpd : p ∣ d := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
            have hpnum : p ∣ numZ.natAbs := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
            have hpnumZ : (p : ℤ) ∣ numZ := Int.natCast_dvd.mpr hpnum
            have hpdZ : (p : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hpd
            have hpa3 : (p : ℤ) ∣ a ^ 3 := by
              have : a ^ 3 = numZ - 4 * B * (d : ℤ) ^ 3 := by dsimp only [numZ]; ring
              rw [this]; exact dvd_sub hpnumZ (dvd_mul_of_dvd_right (dvd_pow hpdZ (by norm_num)) _)
            have hpa : p ∣ a.natAbs := by
              have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
              exact Int.natCast_dvd.mp (hpZ.dvd_of_dvd_pow hpa3)
            exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpd)
          have hgcd_eq : Nat.gcd numZ.natAbs (a.natAbs ^ 2 * d) = Nat.gcd numZ.natAbs (a.natAbs ^ 2) :=
            Nat.Coprime.gcd_mul_right_cancel_right (a.natAbs ^ 2) hcop_d.symm
          rw [hgcd_eq]
          have hdvd_a2 : (Nat.gcd numZ.natAbs (a.natAbs ^ 2) : ℤ) ∣ a ^ 2 := by
            have := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right numZ.natAbs (a.natAbs ^ 2))
            simpa [Int.natAbs_sq] using this
          have hdvd_a3 : (Nat.gcd numZ.natAbs (a.natAbs ^ 2) : ℤ) ∣ a ^ 3 :=
            dvd_trans hdvd_a2 ⟨a, by ring⟩
          have hdvd_n : (Nat.gcd numZ.natAbs (a.natAbs ^ 2) : ℤ) ∣ numZ :=
            Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
          have hdvd_4Bd3 : (Nat.gcd numZ.natAbs (a.natAbs ^ 2) : ℤ) ∣ 4 * B * (d : ℤ) ^ 3 := by
            have : 4 * B * (d : ℤ) ^ 3 = numZ - a ^ 3 := by dsimp only [numZ]; ring
            rw [this]; exact dvd_sub hdvd_n hdvd_a3
          have hnat : Nat.gcd numZ.natAbs (a.natAbs ^ 2) ∣ (4 * B * (d : ℤ) ^ 3).natAbs :=
            Int.natCast_dvd.mp hdvd_4Bd3
          simpa [Int.natAbs_mul, Int.natAbs_pow] using hnat
        have hcop_d3 : Nat.Coprime (Nat.gcd numZ.natAbs denN) (d ^ 3) := by
          have hcop_d : Nat.Coprime numZ.natAbs d := by
            apply Nat.Coprime.symm
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hne1
            obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
            have hpd : p ∣ d := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
            have hpnumZ : (p : ℤ) ∣ numZ := Int.natCast_dvd.mpr (dvd_trans hpdvd (Nat.gcd_dvd_right _ _))
            have hpdZ : (p : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hpd
            have hpa3 : (p : ℤ) ∣ a ^ 3 := by
              have : a ^ 3 = numZ - 4 * B * (d : ℤ) ^ 3 := by dsimp only [numZ]; ring
              rw [this]; exact dvd_sub hpnumZ (dvd_mul_of_dvd_right (dvd_pow hpdZ (by norm_num)) _)
            have hpa : p ∣ a.natAbs :=
              Int.natCast_dvd.mp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpa3)
            exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpd)
          exact (hcop_d.coprime_dvd_left (Nat.gcd_dvd_left _ _)).pow_right 3
        exact hcop_d3.dvd_of_dvd_mul_right h1
      have hgcd_le : Nat.gcd numZ.natAbs denN ≤ 4 * B.natAbs :=
        Nat.le_of_dvd (by positivity) hgcd_dvd
      have hmax_ge : ratH x ^ 3 ≤ 2 * B.natAbs * max numZ.natAbs denN := by
        -- Compare a.natAbs and d!
        have htri : 4 * B.natAbs * d ^ 3 ≤ numZ.natAbs + a.natAbs ^ 3 ∧
            a.natAbs ^ 3 ≤ numZ.natAbs + 4 * B.natAbs * d ^ 3 := by
          have h1 : (4 * B * (d : ℤ) ^ 3).natAbs ≤ numZ.natAbs + (a ^ 3).natAbs := by
            have := Int.natAbs_add_le numZ (-(a ^ 3))
            have heq : numZ + -(a ^ 3) = 4 * B * (d : ℤ) ^ 3 := by dsimp only [numZ]; ring
            rw [heq, Int.natAbs_neg] at this; exact this
          have h2 : (a ^ 3).natAbs ≤ numZ.natAbs + (4 * B * (d : ℤ) ^ 3).natAbs := by
            have := Int.natAbs_add_le numZ (-(4 * B * (d : ℤ) ^ 3))
            have heq : numZ + -(4 * B * (d : ℤ) ^ 3) = a ^ 3 := by dsimp only [numZ]; ring
            rw [heq, Int.natAbs_neg] at this; exact this
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1 h2
          have h4 : (4 : ℤ).natAbs = 4 := rfl
          rw [h4] at h1 h2
          exact ⟨h1, h2⟩
        rcases le_or_gt d a.natAbs with hda | had
        · have hH : ratH x = a.natAbs := max_eq_left hda
          rw [hH]
          by_cases hbig : a.natAbs ^ 3 ≤ 2 * numZ.natAbs
          · calc a.natAbs ^ 3 ≤ 2 * numZ.natAbs := hbig
              _ ≤ 2 * B.natAbs * numZ.natAbs := Nat.mul_le_mul_right _ (by nlinarith)
              _ ≤ 2 * B.natAbs * max numZ.natAbs denN := Nat.mul_le_mul_left _ (le_max_left _ _)
          · push Not at hbig
            have h4Bd3 : a.natAbs ^ 3 < 8 * B.natAbs * d ^ 3 := by
              have h2 : 2 * (4 * B.natAbs * d ^ 3) = 8 * B.natAbs * d ^ 3 := by ring
              omega
            -- Multiply by a.natAbs ^ 6: a^9 < 8 * |B| * (a^2 * d)^3 <= (2*|B| * (a^2 * d))^3!
            have hcube : a.natAbs ^ 9 ≤ (2 * B.natAbs * denN) ^ 3 := by
              have h8 : 8 * B.natAbs ≤ (2 * B.natAbs) ^ 3 := by
                have hb2 : 1 ≤ B.natAbs ^ 2 := by nlinarith
                calc 8 * B.natAbs = 8 * B.natAbs * 1 := (mul_one _).symm
                  _ ≤ 8 * B.natAbs * B.natAbs ^ 2 := Nat.mul_le_mul_left _ hb2
                  _ = (2 * B.natAbs) ^ 3 := by ring
              calc a.natAbs ^ 9 = a.natAbs ^ 3 * a.natAbs ^ 6 := by ring
                _ ≤ (8 * B.natAbs * d ^ 3) * a.natAbs ^ 6 := Nat.mul_le_mul_right _ h4Bd3.le
                _ = (8 * B.natAbs) * (a.natAbs ^ 2 * d) ^ 3 := by ring
                _ ≤ (2 * B.natAbs) ^ 3 * denN ^ 3 := Nat.mul_le_mul_right _ h8
                _ = (2 * B.natAbs * denN) ^ 3 := by ring
            have ha3_le : a.natAbs ^ 3 ≤ 2 * B.natAbs * denN := by
              have hcube' : (a.natAbs ^ 3) ^ 3 ≤ (2 * B.natAbs * denN) ^ 3 := by
                rwa [← pow_mul]
              exact (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp hcube'
            exact le_trans ha3_le (Nat.mul_le_mul_left _ (le_max_right _ _))
        · have hH : ratH x = d := max_eq_right had.le
          rw [hH]
          have hd3_le : d ^ 3 ≤ numZ.natAbs := by
            have ha3_le : a.natAbs ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left had.le 3
            have h4d : 4 * d ^ 3 ≤ 4 * B.natAbs * d ^ 3 := by
              calc 4 * d ^ 3 = (4 * 1) * d ^ 3 := by ring
                _ ≤ (4 * B.natAbs) * d ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hBpos)
            omega
          calc d ^ 3 ≤ numZ.natAbs := hd3_le
            _ ≤ 2 * B.natAbs * numZ.natAbs := Nat.le_mul_of_pos_left _ (by omega)
            _ ≤ 2 * B.natAbs * max numZ.natAbs denN := Nat.mul_le_mul_left _ (le_max_left _ _)
      have hge := ratH_mul_gcd_ge numZ denN hden_pos
      calc ratH x ^ 3 ≤ 2 * B.natAbs * max numZ.natAbs denN := hmax_ge
        _ ≤ 2 * B.natAbs * (ratH ((numZ : ℚ) / denN) * Nat.gcd numZ.natAbs denN) := Nat.mul_le_mul_left _ hge
        _ ≤ 2 * B.natAbs * (ratH ((numZ : ℚ) / denN) * (4 * B.natAbs)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hgcd_le)
        _ = 8 * B.natAbs ^ 2 * ratH ((numZ : ℚ) / denN) := by ring

/-- Non-trivial degree-9 height growth under triplication `[3] = φ̂_B ∘ φ_B`. -/
lemma ptH_triplication_ge {B : ℤ} (hB : (B : ℚ) ≠ 0) :
    ∃ C : ℕ, 0 < C ∧ ∀ P : (curveB (B : ℚ)).Point, ptH P ^ 9 ≤ C * ptH (3 • P) := by
  have hBpos : 0 < B.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (by exact_mod_cast hB))
  have h27B_int : (-27 * B : ℤ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hB)
  have h27Bpos : 0 < (-27 * B : ℤ).natAbs := Int.natAbs_pos.mpr h27B_int
  have h27B : ((-27 * B : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h27B_int
  let C₁ := 8 * B.natAbs ^ 2
  let C₂ := 9 * (8 * (-27 * B : ℤ).natAbs ^ 2)
  have hC1pos : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC2pos : 0 < C₂ := by dsimp only [C₂]; positivity
  refine ⟨C₁ ^ 3 * C₂, by positivity, fun P => ?_⟩
  have h1 : ptH P ^ 3 ≤ C₁ * ptH (phiHom (B : ℚ) hB P) := ptH_phiHom_ge hB P
  have h2 : ptH (phiHom (B : ℚ) hB P) ^ 3 ≤ C₂ * ptH (phiHatHom (B : ℚ) hB (phiHom (B : ℚ) hB P)) := by
    have hphi2_gen : ∀ (B' : ℚ) (hB' : B' ≠ 0), B' = ((-27 * B : ℤ) : ℚ) →
        ∀ Q : (curveB B').Point, ptH Q ^ 3 ≤ 8 * (-27 * B : ℤ).natAbs ^ 2 * ptH (phiHom B' hB' Q) := by
      rintro _ hB' rfl Q; exact ptH_phiHom_ge hB' Q
    have hphi2' : ptH (phiHom (B : ℚ) hB P) ^ 3 ≤
        8 * (-27 * B : ℤ).natAbs ^ 2 *
          ptH (phiHom (-27 * (B : ℚ)) (mul_ne_zero (by norm_num) hB) (phiHom (B : ℚ) hB P)) :=
      hphi2_gen (-27 * (B : ℚ)) (mul_ne_zero (by norm_num) hB) (by push_cast; rfl) (phiHom (B : ℚ) hB P)
    have hunsc : ∀ R : (curveB (-27 * (-27 * (B : ℚ)))).Point,
        ptH R ≤ 9 * ptH (unscaleHom (B : ℚ) hB R) := by
      intro R
      cases R with
      | zero => change 1 ≤ 9 * 1; norm_num
      | some X Y hR => exact ratH_div_nine_ge X
    have hcomp_eq : phiHatHom (B : ℚ) hB (phiHom (B : ℚ) hB P) =
        unscaleHom (B : ℚ) hB (phiHom (-27 * (B : ℚ)) (mul_ne_zero (by norm_num) hB) (phiHom (B : ℚ) hB P)) := rfl
    calc ptH (phiHom (B : ℚ) hB P) ^ 3
        ≤ 8 * (-27 * B : ℤ).natAbs ^ 2 *
            ptH (phiHom (-27 * (B : ℚ)) (mul_ne_zero (by norm_num) hB) (phiHom (B : ℚ) hB P)) := hphi2'
      _ ≤ 8 * (-27 * B : ℤ).natAbs ^ 2 *
            (9 * ptH (unscaleHom (B : ℚ) hB
              (phiHom (-27 * (B : ℚ)) (mul_ne_zero (by norm_num) hB) (phiHom (B : ℚ) hB P)))) :=
          Nat.mul_le_mul_left _ (hunsc _)
      _ = C₂ * ptH (phiHatHom (B : ℚ) hB (phiHom (B : ℚ) hB P)) := by rw [hcomp_eq]; dsimp only [C₂]; ring
  rw [← phiHat_comp_phi hB P]
  calc ptH P ^ 9 = (ptH P ^ 3) ^ 3 := by ring
    _ ≤ (C₁ * ptH (phiHom (B : ℚ) hB P)) ^ 3 := Nat.pow_le_pow_left h1 3
    _ = C₁ ^ 3 * ptH (phiHom (B : ℚ) hB P) ^ 3 := by ring
    _ ≤ C₁ ^ 3 * (C₂ * ptH (phiHatHom (B : ℚ) hB (phiHom (B : ℚ) hB P))) :=
        Nat.mul_le_mul_left _ h2
    _ = (C₁ ^ 3 * C₂) * ptH (phiHatHom (B : ℚ) hB (phiHom (B : ℚ) hB P)) := by ring

/-- Degree-6 translation height bound: for each fixed `Q ∈ E_B(ℚ)`, `ptH (P - Q) ≤ C_Q * ptH P ^ 6`. -/
lemma ptH_sub_le {B : ℤ} (hB : (B : ℚ) ≠ 0) (Q : (curveB (B : ℚ)).Point) :
    ∃ C : ℕ, ∀ P : (curveB (B : ℚ)).Point, ptH (P - Q) ≤ C * ptH P ^ 6 := by
  cases Q with
  | zero =>
    refine ⟨1, fun P => ?_⟩
    change ptH (P - 0) ≤ 1 * ptH P ^ 6
    rw [sub_zero, one_mul]
    have hp := ptH_pos P
    exact le_self_pow₀ hp (by norm_num)
  | some pQ rQ hQ =>
    set p : ℤ := pQ.num
    set q : ℕ := pQ.den
    set r : ℤ := rQ.num
    set s : ℕ := rQ.den
    have hq : 0 < q := pQ.den_pos
    have hs : 0 < s := rQ.den_pos
    -- Constant covering generic case + exceptional cases P = 0, P = Q, P = -Q:
    let C_gen : ℕ :=
      max (2 * q ^ 3 * ((1 + B.natAbs) * s ^ 2 + r.natAbs ^ 2) + s ^ 2 * (p.natAbs + q) ^ 3)
          (q * s ^ 2 * (p.natAbs + q) ^ 2)
    let C_exc : ℕ := max (ptH (0 - .some pQ rQ hQ : (curveB (B : ℚ)).Point))
      (max (ptH (.some pQ rQ hQ - .some pQ rQ hQ : (curveB (B : ℚ)).Point))
           (ptH ((-.some pQ rQ hQ) - .some pQ rQ hQ : (curveB (B : ℚ)).Point)))
    refine ⟨max C_gen C_exc, fun P => ?_⟩
    have hPpos := ptH_pos P
    cases P with
    | zero =>
      calc ptH ((0 : (curveB (B : ℚ)).Point) - .some pQ rQ hQ)
          ≤ C_exc := le_max_left _ _
        _ ≤ max C_gen C_exc := le_max_right _ _
        _ = max C_gen C_exc * 1 ^ 6 := by ring
    | some x y h =>
      by_cases hxQ : x = pQ
      · subst hxQ
        have heqP := (curveB_nonsingular_iff hB x y).mp h
        have heqQ := (curveB_nonsingular_iff hB x rQ).mp hQ
        have hfac : (y - rQ) * (y + rQ) = 0 := by linear_combination heqP - heqQ
        rcases mul_eq_zero.mp hfac with h1 | h1
        · have hy : y = rQ := by linarith
          have hPQ : (.some x y h : (curveB (B : ℚ)).Point) = .some x rQ hQ := point_some_eq rfl hy
          rw [hPQ]
          calc ptH (.some x rQ hQ - .some x rQ hQ : (curveB (B : ℚ)).Point)
              ≤ C_exc := le_trans (le_max_left _ _) (le_max_right _ _)
            _ ≤ max C_gen C_exc := le_max_right _ _
            _ ≤ max C_gen C_exc * ptH (.some x rQ hQ : (curveB (B : ℚ)).Point) ^ 6 :=
                Nat.le_mul_of_pos_right _ (pow_pos (ptH_pos _) 6)
        · have hy : y = (curveB (B : ℚ)).negY x rQ := by rw [curveB_negY]; linarith
          have hPQ : (.some x y h : (curveB (B : ℚ)).Point) = -.some x rQ hQ := by
            rw [WeierstrassCurve.Affine.Point.neg_some]; exact point_some_eq rfl hy
          rw [hPQ]
          calc ptH ((-.some x rQ hQ) - .some x rQ hQ : (curveB (B : ℚ)).Point)
              ≤ C_exc := le_trans (le_max_right _ _) (le_max_right _ _)
            _ ≤ max C_gen C_exc := le_max_right _ _
            _ ≤ max C_gen C_exc * ptH (-.some x rQ hQ : (curveB (B : ℚ)).Point) ^ 6 :=
                Nat.le_mul_of_pos_right _ (pow_pos (ptH_pos _) 6)
      · -- Generic case x ≠ pQ:
        have hsub_eq : (.some x y h : (curveB (B : ℚ)).Point) - .some pQ rQ hQ =
            .some x y h + .some pQ (-rQ) ((curveB_nonsingular_iff hB pQ (-rQ)).mpr (by
              have := (curveB_nonsingular_iff hB pQ rQ).mp hQ; linear_combination this)) := by
          rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some]
          congr 1; exact point_some_eq rfl (curveB_negY _ _ _)
        rw [hsub_eq, WeierstrassCurve.Affine.Point.add_of_X_ne hxQ]
        change ratH ((curveB (B : ℚ)).addX x pQ ((curveB (B : ℚ)).slope x pQ y (-rQ))) ≤
          max C_gen C_exc * ratH x ^ 6
        rw [curveB_addX, curveB_slope_of_X_ne _ x pQ y (-rQ) hxQ, sub_neg_eq_add]
        set H := ratH x
        have hHpos : 1 ≤ H := ratH_pos x
        have ha_le : x.num.natAbs ≤ H := le_max_left _ _
        have hd_le : x.den ≤ H := le_max_right _ _
        -- Bound y.den^2 ≤ H^3 and y.num.natAbs^2 ≤ (1 + |B|) * H^3 from y^2 = x^3 + B:
        have heq := (curveB_nonsingular_iff hB x y).mp h
        have hy_cross : y.num ^ 2 * (x.den : ℤ) ^ 3 = (x.num ^ 3 + B * (x.den : ℤ) ^ 3) * (y.den : ℤ) ^ 2 := by
          have hxQ' : (x.num : ℚ) / (x.den : ℚ) = x := Rat.num_div_den x
          have hyQ' : (y.num : ℚ) / (y.den : ℚ) = y := Rat.num_div_den y
          have h1 : ((y.num : ℚ) / (y.den : ℚ)) ^ 2 = ((x.num : ℚ) / (x.den : ℚ)) ^ 3 + (B : ℚ) := by
            rw [hxQ', hyQ']; exact heq
          have hxd0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
          have hyd0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
          field_simp [hxd0, hyd0] at h1
          have h1' : (y.num : ℚ) ^ 2 * (x.den : ℚ) ^ 3 =
              ((x.num : ℚ) ^ 3 + (B : ℚ) * (x.den : ℚ) ^ 3) * (y.den : ℚ) ^ 2 := by
            linear_combination h1
          exact_mod_cast h1'
        have hy_cross_nat : y.num.natAbs ^ 2 * x.den ^ 3 =
            (x.num ^ 3 + B * (x.den : ℤ) ^ 3).natAbs * y.den ^ 2 := by
          have := congrArg Int.natAbs hy_cross
          simpa [Int.natAbs_mul, Int.natAbs_pow] using this
        have hcop_y : Nat.Coprime (y.num.natAbs ^ 2) (y.den ^ 2) := (y.reduced.pow_left 2).pow_right 2
        have hyd_dvd : y.den ^ 2 ∣ x.den ^ 3 :=
          hcop_y.symm.dvd_of_dvd_mul_left ⟨(x.num ^ 3 + B * (x.den : ℤ) ^ 3).natAbs,
            hy_cross_nat.trans (mul_comm _ _)⟩
        have hyd2_le : y.den ^ 2 ≤ H ^ 3 :=
          le_trans (Nat.le_of_dvd (pow_pos x.den_pos 3) hyd_dvd) (Nat.pow_le_pow_left hd_le 3)
        have hyn2_le : y.num.natAbs ^ 2 ≤ (1 + B.natAbs) * H ^ 3 := by
          have hnum_le_rhs : (x.num ^ 3 + B * (x.den : ℤ) ^ 3).natAbs ≤ (1 + B.natAbs) * H ^ 3 := by
            calc (x.num ^ 3 + B * (x.den : ℤ) ^ 3).natAbs
                ≤ (x.num ^ 3).natAbs + (B * (x.den : ℤ) ^ 3).natAbs := Int.natAbs_add_le _ _
              _ = x.num.natAbs ^ 3 + B.natAbs * x.den ^ 3 := by
                  simp [Int.natAbs_mul, Int.natAbs_pow]
              _ ≤ H ^ 3 + B.natAbs * H ^ 3 :=
                  Nat.add_le_add (Nat.pow_le_pow_left ha_le 3) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd_le 3))
              _ = (1 + B.natAbs) * H ^ 3 := by ring
          by_cases hrhs0 : (x.num ^ 3 + B * (x.den : ℤ) ^ 3).natAbs = 0
          · have : y.num.natAbs ^ 2 * x.den ^ 3 = 0 := by rw [hy_cross_nat, hrhs0, zero_mul]
            have h0 : y.num.natAbs ^ 2 = 0 := (mul_eq_zero.mp this).resolve_right (pow_ne_zero 3 x.den_nz)
            omega
          · have hyn_dvd : y.num.natAbs ^ 2 ∣ (x.num ^ 3 + B * (x.den : ℤ) ^ 3).natAbs :=
              hcop_y.dvd_of_dvd_mul_right ⟨x.den ^ 3, hy_cross_nat.symm⟩
            exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hrhs0) hyn_dvd) hnum_le_rhs
        -- Write ((y + rQ)/(x - pQ))^2 - x - pQ as N / D!
        set Δ : ℤ := x.num * (q : ℤ) - p * (x.den : ℤ)
        have hΔ0 : Δ ≠ 0 := by
          intro h0; apply hxQ
          rw [← Rat.num_div_den x, ← Rat.num_div_den pQ]
          have hxd0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
          have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
          field_simp [hxd0, hq0]
          have : (x.num : ℚ) * (q : ℚ) = (p : ℚ) * (x.den : ℚ) := by
            have : x.num * (q : ℤ) = p * (x.den : ℤ) := by dsimp only [Δ] at h0; omega
            exact_mod_cast this
          linarith
        set N : ℤ := (x.den : ℤ) * (q : ℤ) * ((y.num * (s : ℤ) + r * (y.den : ℤ)) * (x.den : ℤ) * (q : ℤ)) ^ 2 -
          (x.num * (q : ℤ) + p * (x.den : ℤ)) * ((y.den : ℤ) * (s : ℤ) * Δ) ^ 2
        set D : ℕ := x.den * q * (y.den * s * Δ.natAbs) ^ 2
        have hD_pos : 0 < D := mul_pos (mul_pos x.den_pos hq)
          (pow_pos (mul_pos (mul_pos y.den_pos hs) (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hΔ0))) 2)
        have hval_eq : ((y + rQ) / (x - pQ)) ^ 2 - x - pQ = (N : ℚ) / (D : ℚ) := by
          have hx' : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
          have hy' : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
          have hp' : pQ = (p : ℚ) / (q : ℚ) := (Rat.num_div_den pQ).symm
          have hr' : rQ = (r : ℚ) / (s : ℚ) := (Rat.num_div_den rQ).symm
          have hΔQ : (Δ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΔ0
          have hΔ_sq : (Δ.natAbs : ℚ) ^ 2 = (Δ : ℚ) ^ 2 := by
            have := congrArg (Int.cast (R := ℚ)) (Int.natAbs_sq Δ)
            simp only [Int.cast_pow, Int.cast_natCast] at this
            exact this
          have hxd0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
          have hyd0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
          have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
          have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
          have hΔ_def : (Δ : ℚ) = (x.num : ℚ) * (q : ℚ) - (p : ℚ) * (x.den : ℚ) := by
            dsimp only [Δ]; push_cast; rfl
          have hsub_eq' : (x.num : ℚ) / (x.den : ℚ) - (p : ℚ) / (q : ℚ) =
              (Δ : ℚ) / ((x.den : ℚ) * (q : ℚ)) := by
            field_simp [hxd0, hq0]; linarith [hΔ_def]
          rw [hx', hy', hp', hr', hsub_eq']
          dsimp only [N, D]
          push_cast
          have hmul_pow : (((y.den : ℚ) * (s : ℚ) * (Δ.natAbs : ℚ)) ^ 2) =
              ((y.den : ℚ) * (s : ℚ) * (Δ : ℚ)) ^ 2 := by
            linear_combination (y.den : ℚ) ^ 2 * (s : ℚ) ^ 2 * hΔ_sq
          rw [hmul_pow]
          field_simp [hxd0, hyd0, hq0, hs0, hΔQ]
          ring
        rw [hval_eq]
        have hΔ_le : Δ.natAbs ≤ (p.natAbs + q) * H := by
          dsimp only [Δ]
          calc (x.num * (q : ℤ) - p * (x.den : ℤ)).natAbs ≤ (x.num * (q : ℤ)).natAbs + (p * (x.den : ℤ)).natAbs := by
                have := Int.natAbs_add_le (x.num * (q : ℤ)) (-(p * (x.den : ℤ)))
                simpa [sub_eq_add_neg, Int.natAbs_neg] using this
            _ = x.num.natAbs * q + p.natAbs * x.den := by simp [Int.natAbs_mul]
            _ ≤ H * q + p.natAbs * H := Nat.add_le_add (Nat.mul_le_mul_right _ ha_le) (Nat.mul_le_mul_left _ hd_le)
            _ = (p.natAbs + q) * H := by ring
        have hsum_le : (x.num * (q : ℤ) + p * (x.den : ℤ)).natAbs ≤ (p.natAbs + q) * H := by
          calc (x.num * (q : ℤ) + p * (x.den : ℤ)).natAbs
              ≤ (x.num * (q : ℤ)).natAbs + (p * (x.den : ℤ)).natAbs := Int.natAbs_add_le _ _
            _ = x.num.natAbs * q + p.natAbs * x.den := by simp [Int.natAbs_mul]
            _ ≤ H * q + p.natAbs * H := Nat.add_le_add (Nat.mul_le_mul_right _ ha_le) (Nat.mul_le_mul_left _ hd_le)
            _ = (p.natAbs + q) * H := by ring
        have hD_le : D ≤ q * s ^ 2 * (p.natAbs + q) ^ 2 * H ^ 6 := by
          calc D = x.den * q * y.den ^ 2 * s ^ 2 * Δ.natAbs ^ 2 := by dsimp only [D]; ring
            _ ≤ H * q * H ^ 3 * s ^ 2 * ((p.natAbs + q) * H) ^ 2 := by
                gcongr
            _ = q * s ^ 2 * (p.natAbs + q) ^ 2 * H ^ 6 := by ring
        have hys_sq : (y.num * (s : ℤ) + r * (y.den : ℤ)).natAbs ^ 2 ≤
            2 * ((1 + B.natAbs) * s ^ 2 + r.natAbs ^ 2) * H ^ 3 := by
          have h1 : (y.num * (s : ℤ) + r * (y.den : ℤ)).natAbs ≤ y.num.natAbs * s + r.natAbs * y.den := by
            calc (y.num * (s : ℤ) + r * (y.den : ℤ)).natAbs
                ≤ (y.num * (s : ℤ)).natAbs + (r * (y.den : ℤ)).natAbs := Int.natAbs_add_le _ _
              _ = y.num.natAbs * s + r.natAbs * y.den := by simp [Int.natAbs_mul]
          have h2 : (y.num.natAbs * s + r.natAbs * y.den) ^ 2 ≤
              2 * (y.num.natAbs ^ 2 * s ^ 2 + r.natAbs ^ 2 * y.den ^ 2) := by
            zify
            nlinarith [sq_nonneg (|y.num| * (s : ℤ) - |r| * (y.den : ℤ))]
          calc (y.num * (s : ℤ) + r * (y.den : ℤ)).natAbs ^ 2
              ≤ (y.num.natAbs * s + r.natAbs * y.den) ^ 2 := Nat.pow_le_pow_left h1 2
            _ ≤ 2 * (y.num.natAbs ^ 2 * s ^ 2 + r.natAbs ^ 2 * y.den ^ 2) := h2
            _ ≤ 2 * (((1 + B.natAbs) * H ^ 3) * s ^ 2 + r.natAbs ^ 2 * H ^ 3) := by gcongr
            _ = 2 * ((1 + B.natAbs) * s ^ 2 + r.natAbs ^ 2) * H ^ 3 := by ring
        have hN_le : N.natAbs ≤
            (2 * q ^ 3 * ((1 + B.natAbs) * s ^ 2 + r.natAbs ^ 2) + s ^ 2 * (p.natAbs + q) ^ 3) * H ^ 6 := by
          have htri : N.natAbs ≤
              x.den ^ 3 * q ^ 3 * (y.num * (s : ℤ) + r * (y.den : ℤ)).natAbs ^ 2 +
              (x.num * (q : ℤ) + p * (x.den : ℤ)).natAbs * y.den ^ 2 * s ^ 2 * Δ.natAbs ^ 2 := by
            have h0 := Int.natAbs_add_le
              ((x.den : ℤ) * (q : ℤ) * ((y.num * (s : ℤ) + r * (y.den : ℤ)) * (x.den : ℤ) * (q : ℤ)) ^ 2)
              (-((x.num * (q : ℤ) + p * (x.den : ℤ)) * ((y.den : ℤ) * (s : ℤ) * Δ) ^ 2))
            simp only [← sub_eq_add_neg, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow,
              Int.natAbs_natCast] at h0
            calc N.natAbs ≤ x.den * q * ((y.num * (s : ℤ) + r * (y.den : ℤ)).natAbs * x.den * q) ^ 2 +
                  (x.num * (q : ℤ) + p * (x.den : ℤ)).natAbs * (y.den * s * Δ.natAbs) ^ 2 := h0
              _ = x.den ^ 3 * q ^ 3 * (y.num * (s : ℤ) + r * (y.den : ℤ)).natAbs ^ 2 +
                  (x.num * (q : ℤ) + p * (x.den : ℤ)).natAbs * y.den ^ 2 * s ^ 2 * Δ.natAbs ^ 2 := by ring
          calc N.natAbs
              ≤ x.den ^ 3 * q ^ 3 * (y.num * (s : ℤ) + r * (y.den : ℤ)).natAbs ^ 2 +
                (x.num * (q : ℤ) + p * (x.den : ℤ)).natAbs * y.den ^ 2 * s ^ 2 * Δ.natAbs ^ 2 := htri
            _ ≤ H ^ 3 * q ^ 3 * (2 * ((1 + B.natAbs) * s ^ 2 + r.natAbs ^ 2) * H ^ 3) +
                ((p.natAbs + q) * H) * H ^ 3 * s ^ 2 * ((p.natAbs + q) * H) ^ 2 := by gcongr
            _ = (2 * q ^ 3 * ((1 + B.natAbs) * s ^ 2 + r.natAbs ^ 2) + s ^ 2 * (p.natAbs + q) ^ 3) * H ^ 6 := by ring
        calc ratH ((N : ℚ) / (D : ℚ))
            ≤ max N.natAbs D := ratH_div_le N D hD_pos
          _ ≤ C_gen * H ^ 6 := max_le
              (le_trans hN_le (Nat.mul_le_mul_right _ (le_max_left _ _)))
              (le_trans hD_le (Nat.mul_le_mul_right _ (le_max_right _ _)))
          _ ≤ max C_gen C_exc * H ^ 6 := Nat.mul_le_mul_right _ (le_max_left _ _)

/-- Mordell–Weil descent theorem: if `E_B(ℚ) / 3 E_B(ℚ)` is finite, then `Module.Finite ℤ E_B(ℚ)`. -/
lemma mordell_weil_of_finite_quot_three {B : ℤ} (hB : (B : ℚ) ≠ 0)
    (hfin : Finite ((curveB (B : ℚ)).Point ⧸
      (3 • AddMonoidHom.id (curveB (B : ℚ)).Point).range)) :
    Module.Finite ℤ (curveB (B : ℚ)).Point := by
  classical
  let Qgrp := (curveB (B : ℚ)).Point ⧸ (3 • AddMonoidHom.id (curveB (B : ℚ)).Point).range
  have : Fintype Qgrp := Fintype.ofFinite Qgrp
  let T : Finset (curveB (B : ℚ)).Point := Finset.univ.image (fun z : Qgrp => Quotient.out z)
  have hT_rep : ∀ P : (curveB (B : ℚ)).Point, ∃ Q ∈ T, ∃ R : (curveB (B : ℚ)).Point, P - Q = 3 • R := by
    intro P
    let z : Qgrp := QuotientAddGroup.mk P
    refine ⟨Quotient.out z, Finset.mem_image_of_mem _ (Finset.mem_univ z), ?_⟩
    have hrel : -Quotient.out z + P ∈ (3 • AddMonoidHom.id (curveB (B : ℚ)).Point).range :=
      QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' z)
    obtain ⟨R, hR⟩ := hrel
    refine ⟨R, ?_⟩
    change 3 • R = -Quotient.out z + P at hR
    rw [sub_eq_add_neg, add_comm, ← hR]
  choose C_Q hC_Q using fun Q : (curveB (B : ℚ)).Point => ptH_sub_le hB Q
  obtain ⟨C_tri, _, hC_tri⟩ := ptH_triplication_ge hB
  let C_max := T.sup C_Q
  let M₀ := max 1 (C_tri * C_max)
  have hS0_fin : Set.Finite {P : (curveB (B : ℚ)).Point | ptH P ≤ M₀} := ptH_finite hB M₀
  let S : Finset (curveB (B : ℚ)).Point := T ∪ hS0_fin.toFinset
  have hspan_all : ∀ n : ℕ, ∀ P : (curveB (B : ℚ)).Point, ptH P ≤ n →
      P ∈ Submodule.span ℤ (S : Set (curveB (B : ℚ)).Point) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hPn
      by_cases hle : ptH P ≤ M₀
      · apply Submodule.subset_span
        rw [Finset.mem_coe]
        exact Finset.mem_union_right _ (hS0_fin.mem_toFinset.mpr hle)
      · push Not at hle
        obtain ⟨Q, hQT, R, hPR⟩ := hT_rep P
        have hQ_le : C_Q Q ≤ C_max := Finset.le_sup hQT
        have hR9 : ptH R ^ 9 < ptH P ^ 9 := by
          calc ptH R ^ 9 ≤ C_tri * ptH (3 • R) := hC_tri R
            _ = C_tri * ptH (P - Q) := by rw [← hPR]
            _ ≤ C_tri * (C_Q Q * ptH P ^ 6) := Nat.mul_le_mul_left _ (hC_Q Q P)
            _ ≤ C_tri * (C_max * ptH P ^ 6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hQ_le)
            _ = (C_tri * C_max) * ptH P ^ 6 := by ring
            _ ≤ M₀ * ptH P ^ 6 := Nat.mul_le_mul_right _ (le_max_right _ _)
            _ < ptH P * ptH P ^ 6 := Nat.mul_lt_mul_of_pos_right hle (pow_pos (ptH_pos P) 6)
            _ = ptH P ^ 7 := by ring
            _ ≤ ptH P ^ 9 := Nat.pow_le_pow_right (ptH_pos P) (by norm_num)
        have hR_lt : ptH R < ptH P :=
          (Nat.pow_lt_pow_iff_left (by norm_num : 9 ≠ 0)).mp hR9
        have hR_mem : R ∈ Submodule.span ℤ (S : Set (curveB (B : ℚ)).Point) :=
          ih (ptH R) (lt_of_lt_of_le hR_lt hPn) R le_rfl
        have hQ_mem : Q ∈ Submodule.span ℤ (S : Set (curveB (B : ℚ)).Point) :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ hQT))
        have hPeq : P = Q + (3 : ℤ) • R := by
          have : (3 : ℤ) • R = 3 • R := rfl
          rw [this, ← hPR]; abel
        rw [hPeq]
        exact Submodule.add_mem _ hQ_mem (Submodule.smul_mem _ (3 : ℤ) hR_mem)
  refine Module.Finite.of_fg_top ?_
  rw [Submodule.fg_def]
  refine ⟨(S : Set (curveB (B : ℚ)).Point), S.finite_toSet, ?_⟩
  rw [eq_top_iff]
  intro P _
  exact hspan_all (ptH P) P le_rfl

/- ## Section 5: Connecting `3^rank`, `|E/3E|`, and `|im(α_B)| · |im(α_{-27B})|` -/

/-- For any finitely generated `ℤ`-module `M`, `3 ^ (finrank ℤ M) ≤ Nat.card (M ⧸ 3M)`. -/
lemma three_pow_finrank_le_card_quot_three (M : Type*) [AddCommGroup M] [Module.Finite ℤ M] :
    3 ^ Module.finrank ℤ M ≤
      Nat.card (M ⧸ (3 • AddMonoidHom.id M).range) := by
  let T : Submodule ℤ M := Submodule.torsion ℤ M
  let F := M ⧸ T
  have : Module.Finite ℤ F := inferInstance
  have : Module.IsTorsionFree ℤ F := inferInstance
  have : Module.Free ℤ F := Module.free_of_finite_type_torsion_free'
  have hfinrank_eq : Module.finrank ℤ F = Module.finrank ℤ M :=
    finrank_quotient_eq_of_le_torsion le_rfl
  let b := Module.Free.chooseBasis ℤ F
  let r := Fintype.card (Module.Free.ChooseBasisIndex ℤ F)
  have hr : r = Module.finrank ℤ M := by
    rw [← hfinrank_eq, Module.finrank_eq_card_basis b]
  -- Surjection M → F ≃ (idx → ℤ) → (idx → ZMod 3) vanishing on 3M:
  let g : M →+ (Module.Free.ChooseBasisIndex ℤ F → ZMod 3) :=
    { toFun := fun m i => (b.repr (Submodule.mkQ T m) i : ZMod 3)
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp }
  have hg_surj : Function.Surjective g := by
    intro c
    let v : F := ∑ i, ((c i).val : ℤ) • b i
    obtain ⟨m, hm⟩ := Submodule.mkQ_surjective T v
    refine ⟨m, ?_⟩
    ext i
    change (b.repr (Submodule.mkQ T m) i : ZMod 3) = c i
    rw [hm, map_sum]
    simp [b.repr_self, Finsupp.single_apply]
  have hker : (3 • AddMonoidHom.id M).range ≤ g.ker := by
    rintro _ ⟨m, rfl⟩
    rw [AddMonoidHom.mem_ker]
    ext i
    change (b.repr (Submodule.mkQ T ((3 : ℕ) • m)) i : ZMod 3) = 0
    rw [map_nsmul, map_nsmul, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, zero_mul]
  let gbar : (M ⧸ (3 • AddMonoidHom.id M).range) →+ (Module.Free.ChooseBasisIndex ℤ F → ZMod 3) :=
    QuotientAddGroup.lift (3 • AddMonoidHom.id M).range g hker
  have hgbar_surj : Function.Surjective gbar := by
    intro c; obtain ⟨m, rfl⟩ := hg_surj c; exact ⟨QuotientAddGroup.mk m, rfl⟩
  have hfin_quot : Finite (M ⧸ (3 • AddMonoidHom.id M).range) := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := M)
    let π : (s → ZMod 3) → (M ⧸ (3 • AddMonoidHom.id M).range) :=
      fun f => QuotientAddGroup.mk (∑ x : s, (f x).val • x.1)
    have hπ_surj : Function.Surjective π := by
      intro z
      obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective z
      have hm : m ∈ Submodule.span ℤ (s : Set M) := by rw [hs]; trivial
      rw [Submodule.mem_span_finset] at hm
      obtain ⟨c, -, hcm⟩ := hm
      refine ⟨fun x => (c x.1 : ZMod 3), ?_⟩
      dsimp only [π]
      rw [QuotientAddGroup.eq]
      have hmod : ∀ x : s, ∃ q : ℤ, c x.1 - ((c x.1 : ZMod 3).val : ℤ) = 3 * q := by
        intro x
        have h0 : ((c x.1 - ((c x.1 : ZMod 3).val : ℤ) : ℤ) : ZMod 3) = 0 := by simp
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
      choose q hq using hmod
      refine ⟨∑ x : s, q x • x.1, ?_⟩
      change (3 : ℕ) • ∑ x : s, q x • x.1 = -(∑ x : s, (c x.1 : ZMod 3).val • x.1) + m
      rw [← hcm, ← Finset.sum_coe_sort s (fun x => c x • x), Finset.smul_sum]
      have h1 : -(∑ x : s, ((c x.1 : ZMod 3).val : ℤ) • x.1) + ∑ x : s, c x.1 • x.1 =
          ∑ x : s, (c x.1 - ((c x.1 : ZMod 3).val : ℤ)) • x.1 := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sub_smul, add_comm, sub_eq_add_neg]
      have h2 : (∑ x : s, (3 : ℕ) • (q x • x.1)) = ∑ x : s, (3 : ℤ) • (q x • x.1) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← natCast_zsmul]; rfl
      have h3 : (∑ x : s, (c x.1 : ZMod 3).val • x.1) = ∑ x : s, ((c x.1 : ZMod 3).val : ℤ) • x.1 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← natCast_zsmul]
      rw [h2, h3, h1]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_smul, hq x]
    exact Finite.of_surjective π hπ_surj
  calc 3 ^ Module.finrank ℤ M
      = 3 ^ r := by rw [hr]
    _ = Nat.card (Module.Free.ChooseBasisIndex ℤ F → ZMod 3) := by simp [Nat.card_eq_fintype_card, r]
    _ ≤ Nat.card (M ⧸ (3 • AddMonoidHom.id M).range) := Nat.card_le_card_of_surjective gbar hgbar_surj

/-- Equality `(phiHom B).range = (phiHatHom (-27 * B)).range` via `unscaleHom`. -/
lemma range_phiHom_eq_range_phiHatHom {B : ℚ} (hB : B ≠ 0) :
    (phiHom B hB).range = (phiHatHom (-27 * B) (mul_ne_zero (by norm_num) hB)).range := by
  have h27B : -27 * B ≠ 0 := mul_ne_zero (by norm_num) hB
  have h729B : -27 * (-27 * B) ≠ 0 := mul_ne_zero (by norm_num) h27B
  have hcomp : phiHatHom (-27 * B) h27B = (phiHom B hB).comp (unscaleHom B hB) := by
    ext P
    cases P with
    | zero =>
      change phiHatHom (-27 * B) h27B 0 = phiHom B hB (unscaleHom B hB 0)
      simp
    | some X Y h =>
      by_cases hX : X = 0
      · subst hX
        rw [phiHatHom_apply_zeroX h27B h]
        change 0 = phiFun B hB (unscaleFun B hB (.some 0 Y h))
        simp [unscaleFun, phiFun]
      · rw [phiHatHom_apply_some h27B h hX]
        change _ = phiFun B hB (unscaleFun B hB (.some X Y h))
        have hX9 : X / 9 ≠ 0 := div_ne_zero hX (by norm_num)
        simp only [unscaleFun, phiFun, dif_neg hX9]
        apply point_some_eq <;> field_simp [hX] <;> ring
  have hsurj : Function.Surjective (unscaleHom B hB) := by
    intro Q
    cases Q with
    | zero => exact ⟨0, rfl⟩
    | some x y h =>
      have hns : (curveB (-27 * (-27 * B))).Nonsingular (9 * x) (27 * y) := by
        rw [curveB_nonsingular_iff h729B]
        have heq := (curveB_nonsingular_iff hB x y).mp h
        linear_combination 729 * heq
      refine ⟨.some (9 * x) (27 * y) hns, ?_⟩
      change unscaleFun B hB (.some (9 * x) (27 * y) hns) = .some x y h
      simp only [unscaleFun]
      apply point_some_eq <;> ring
  ext Q
  simp only [hcomp, AddMonoidHom.mem_range, AddMonoidHom.coe_comp, Function.comp_apply]
  constructor
  · rintro ⟨P, rfl⟩; obtain ⟨R, rfl⟩ := hsurj P; exact ⟨R, rfl⟩
  · rintro ⟨R, rfl⟩; exact ⟨unscaleHom B hB R, rfl⟩

/-- Product bound `|E_B / 3 E_B| ≤ |E_B / im(φ̂_B)| * |E_{-27B} / im(φ̂_{-27B})|`. -/
lemma card_quot_three_le_mul {B : ℚ} (hB : B ≠ 0)
    (h1 : Finite ((curveB B).Point ⧸ (phiHatHom B hB).range))
    (h2 : Finite ((curveB (-27 * B)).Point ⧸ (phiHatHom (-27 * B) (mul_ne_zero (by norm_num) hB)).range)) :
    Finite ((curveB B).Point ⧸ (3 • AddMonoidHom.id (curveB B).Point).range) ∧
      Nat.card ((curveB B).Point ⧸ (3 • AddMonoidHom.id (curveB B).Point).range) ≤
        Nat.card ((curveB B).Point ⧸ (phiHatHom B hB).range) *
        Nat.card ((curveB (-27 * B)).Point ⧸ (phiHatHom (-27 * B) (mul_ne_zero (by norm_num) hB)).range) := by
  let K3 := (3 • AddMonoidHom.id (curveB B).Point).range
  let K1 := (phiHatHom B hB).range
  let K2 := (phiHom B hB).range
  have hK2 : K2 = (phiHatHom (-27 * B) (mul_ne_zero (by norm_num) hB)).range :=
    range_phiHom_eq_range_phiHatHom hB
  have hK3_le : K3 ≤ K1 := by
    rintro _ ⟨P, rfl⟩
    exact ⟨phiHom B hB P, phiHat_comp_phi hB P⟩
  -- Surjection E_{-27B} / K2 ↠ K1 / K3 via φ̂_B:
  let f : (curveB (-27 * B)).Point →+ ((curveB B).Point ⧸ K3) :=
    (QuotientAddGroup.mk' K3).comp (phiHatHom B hB)
  have hf_ker : K2 ≤ f.ker := by
    rintro _ ⟨P, rfl⟩
    rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk (phiHatHom B hB (phiHom B hB P)) = (0 : (curveB B).Point ⧸ K3)
    rw [phiHat_comp_phi hB P]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨P, rfl⟩
  let fbar : ((curveB (-27 * B)).Point ⧸ K2) →+ ((curveB B).Point ⧸ K3) :=
    QuotientAddGroup.lift K2 f hf_ker
  -- Projection (E_B / K3) →+ (E_B / K1) has kernel = range fbar!
  let π : ((curveB B).Point ⧸ K3) →+ ((curveB B).Point ⧸ K1) :=
    QuotientAddGroup.lift K3 (QuotientAddGroup.mk' K1) (fun x hx => by
      rw [AddMonoidHom.mem_ker]; exact (QuotientAddGroup.eq_zero_iff _).mpr (hK3_le hx))
  have hπ_surj : Function.Surjective π := by
    intro z; obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨QuotientAddGroup.mk P, rfl⟩
  have hker_eq : π.ker = fbar.range := by
    ext z
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective z
    constructor
    · intro hz
      have hPK1 : P ∈ K1 := by
        rw [AddMonoidHom.mem_ker] at hz
        exact (QuotientAddGroup.eq_zero_iff _).mp hz
      obtain ⟨Q, rfl⟩ := hPK1
      exact ⟨QuotientAddGroup.mk Q, rfl⟩
    · rintro ⟨w, hw⟩
      obtain ⟨Q, rfl⟩ := QuotientAddGroup.mk_surjective w
      rw [← hw, AddMonoidHom.mem_ker]
      change QuotientAddGroup.mk (phiHatHom B hB Q) = (0 : (curveB B).Point ⧸ K1)
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨Q, rfl⟩
  have hfin_K2 : Finite ((curveB (-27 * B)).Point ⧸ K2) := by rwa [hK2]
  have hfin_ker : Finite π.ker := by
    rw [hker_eq]
    exact Finite.of_surjective (fbar.rangeRestrict) fbar.rangeRestrict_surjective
  have hquot_equiv := QuotientAddGroup.quotientKerEquivOfSurjective π hπ_surj
  have hfin_quot : Finite (((curveB B).Point ⧸ K3) ⧸ π.ker) :=
    Finite.of_equiv _ hquot_equiv.symm.toEquiv
  have hcard_mul : Nat.card ((curveB B).Point ⧸ K3) =
      Nat.card π.ker * Nat.card ((curveB B).Point ⧸ K1) := by
    have hmul := AddSubgroup.card_mul_index π.ker
    rw [AddSubgroup.index_eq_card] at hmul
    rw [← hmul, Nat.card_congr hquot_equiv.toEquiv]
  have hfin_K3 : Finite ((curveB B).Point ⧸ K3) := by
    apply Nat.finite_of_card_ne_zero
    rw [hcard_mul]
    exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  refine ⟨hfin_K3, ?_⟩
  have hker_le : Nat.card π.ker ≤ Nat.card ((curveB (-27 * B)).Point ⧸ K2) := by
    rw [hker_eq]
    exact Nat.card_le_card_of_surjective fbar.rangeRestrict fbar.rangeRestrict_surjective
  rw [hcard_mul, mul_comm, ← hK2]
  exact Nat.mul_le_mul_left _ hker_le

open Classical in
/-- Unified bound on `|E_B / im(φ̂_B)|` for any `B = d * m²` (`d` squarefree, `B ≠ 0`). -/
lemma card_quot_phiHat_le {B d : ℤ} {m : ℕ} (hB : (B : ℚ) ≠ 0) (hd_sq : Squarefree d)
    (hBm : B = d * (m : ℤ) ^ 2) :
    Finite ((curveB (B : ℚ)).Point ⧸ (phiHatHom (B : ℚ) hB).range) ∧
      Nat.card ((curveB (B : ℚ)).Point ⧸ (phiHatHom (B : ℚ) hB).range) ≤
        9 * 3 ^ (2 * (6 * B.natAbs).primeFactors.card) *
          (if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) then
            letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨h⟩
            Nat.card {x : ClassGroup (NumberField.RingOfIntegers
              (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) // x ^ 3 = 1}
          else 1) := by
  have hm0 : m ≠ 0 := by
    intro h0; subst h0; simp at hBm; exact hB (by exact_mod_cast hBm)
  -- Helper: surjection from `Set.range α` onto `E_B / im(φ̂_B)` whenever `∀ P, α P = 0 → P ∈ im(φ̂_B)`:
  have hsurj_from_range : ∀ {K : Type} [Field K] [Algebra ℚ K]
      (α : (curveB (B : ℚ)).Point →+ Additive (ModCubes K)),
      (∀ P, α P = 0 → P ∈ (phiHatHom (B : ℚ) hB).range) →
      Finite (Set.range α) →
      Finite ((curveB (B : ℚ)).Point ⧸ (phiHatHom (B : ℚ) hB).range) ∧
      Nat.card ((curveB (B : ℚ)).Point ⧸ (phiHatHom (B : ℚ) hB).range) ≤
        Nat.card (Set.range α) := by
    intro K _ _ α hαker hαfin
    let π : Set.range α → ((curveB (B : ℚ)).Point ⧸ (phiHatHom (B : ℚ) hB).range) :=
      fun x => QuotientAddGroup.mk (Set.mem_range.mp x.2).choose
    have hπ_surj : Function.Surjective π := by
      intro z
      obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective z
      let x : Set.range α := ⟨α P, ⟨P, rfl⟩⟩
      let Q : (curveB (B : ℚ)).Point := (Set.mem_range.mp x.2).choose
      have hspec : α Q = α P := (Set.mem_range.mp x.2).choose_spec
      refine ⟨x, ?_⟩
      change QuotientAddGroup.mk Q = QuotientAddGroup.mk P
      rw [QuotientAddGroup.eq]
      apply hαker
      have hadd := map_add α Q (-Q + P)
      rw [add_neg_cancel_left, hspec] at hadd
      apply Additive.toMul.injective
      have hmul : Additive.toMul (α P) * Additive.toMul (α (-Q + P)) =
          Additive.toMul (α P) := hadd.symm
      have hcancel := congrArg ((Additive.toMul (α P))⁻¹ * ·) hmul
      simpa [← mul_assoc] using hcancel
    exact ⟨Finite.of_surjective π hπ_surj, Nat.card_le_card_of_surjective π hπ_surj⟩
  by_cases hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
  · rw [dif_pos hirr]
    have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨hirr⟩
    let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
    have hBQ : (B : ℚ) = (d : ℚ) * (m : ℚ) ^ 2 := by exact_mod_cast hBm
    let δ : K := (m : K) * AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
    have hδ : δ ^ 2 = algebraMap ℚ K ((d : ℚ) * (m : ℚ) ^ 2) := by
      dsimp only [δ]
      have hroot : (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) ^ 2 =
          algebraMap ℚ K (d : ℚ) := by
        have h0 := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
        exact sub_eq_zero.mp h0
      rw [mul_pow, hroot, map_mul, map_pow]
      have hmK : (m : K) = algebraMap ℚ K (m : ℚ) := by simp
      rw [hmK]; ring
    have hB' : (d : ℚ) * (m : ℚ) ^ 2 ≠ 0 := by rwa [← hBQ]
    have hker := ker_alphaHom_quad_le_range_phiHat (d := d) (m := m) hm0 hB' hδ
    have ⟨hfin_ran, hcard_ran⟩ := card_range_alphaHom_quad_le (d := d) (m := m) hm0 hB' hδ
    have hδB : δ ^ 2 = algebraMap ℚ K (B : ℚ) := by rwa [hBQ]
    have htr_all : ∀ (B₁ : ℚ) (hB₁ : B₁ ≠ 0) (hδ₁ : δ ^ 2 = algebraMap ℚ K B₁),
        B₁ = (d : ℚ) * (m : ℚ) ^ 2 →
        (∀ P, alphaHom hB₁ δ hδ₁ P = 0 → P ∈ (phiHatHom B₁ hB₁).range) ∧
        Finite (Set.range (alphaHom hB₁ δ hδ₁)) ∧
        Nat.card (Set.range (alphaHom hB₁ δ hδ₁)) ≤
          9 * 3 ^ (2 * (6 * (d * (m : ℤ) ^ 2).natAbs).primeFactors.card) *
            Nat.card {x : ClassGroup (NumberField.RingOfIntegers K) // x ^ 3 = 1} := by
      rintro _ _ _ rfl
      exact ⟨fun P hP => hker hP, hfin_ran, hcard_ran⟩
    obtain ⟨hker', hfin_ran', hcard_ran'⟩ := htr_all (B : ℚ) hB hδB hBQ
    obtain ⟨hfin_out, hcard_out⟩ := hsurj_from_range (K := K) (alphaHom hB δ hδB) hker' hfin_ran'
    refine ⟨hfin_out, le_trans hcard_out ?_⟩
    rw [← hBm] at hcard_ran'
    exact hcard_ran'
  · rw [dif_neg hirr, mul_one]
    -- X^2 - d is reducible over ℚ with Squarefree d => d = 1 => B = m^2!
    have hd1 : d = 1 := by
      -- Since X^2 - d is monic of deg 2 and reducible over ℚ, it has a rational root r with r^2 = d!
      have hdeg2 : (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)).natDegree = 2 := by compute_degree!
      have hnotu : ¬IsUnit (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) := by
        intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
      rw [irreducible_iff] at hirr
      push Not at hirr
      obtain ⟨p, q, hpq, hpu, hqu⟩ := hirr hnotu
      have hp0 : p ≠ 0 := by intro h0; rw [h0, zero_mul] at hpq; exact (Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 2) (d : ℚ)) hpq
      have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hpq; exact (Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 2) (d : ℚ)) hpq
      have hsum : p.natDegree + q.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg2]
      have hp_pos : 0 < p.natDegree := by
        by_contra h0; push Not at h0
        have hdeg0 : p.natDegree = 0 := by omega
        exact hpu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hp0, hdeg0]; rfl))
      have hq_pos : 0 < q.natDegree := by
        by_contra h0; push Not at h0
        have hdeg0 : q.natDegree = 0 := by omega
        exact hqu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hq0, hdeg0]; rfl))
      have hp1 : p.natDegree = 1 := by omega
      obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree hp0, hp1]; rfl)
      have hroot : r ^ 2 = (d : ℚ) := by
        have h0 : Polynomial.eval r (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) = 0 := by
          rw [hpq, Polynomial.eval_mul, hr, zero_mul]
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h0
        linarith
      -- r^2 = d (integer) => r is an integer => d = k^2 => since Squarefree d, d = 1!
      have hrden1 : r.den = 1 := by
        have h1 : (r.num : ℚ) ^ 2 = (d : ℚ) * (r.den : ℚ) ^ 2 := by
          have := hroot; rw [← Rat.num_div_den r, div_pow] at this
          have hd0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
          field_simp [hd0] at this; linarith
        have h1Z : r.num ^ 2 = d * (r.den : ℤ) ^ 2 := by exact_mod_cast h1
        have hcop : Nat.Coprime (r.num.natAbs ^ 2) (r.den ^ 2) := (r.reduced.pow_left 2).pow_right 2
        have hdvd : r.den ^ 2 ∣ r.num.natAbs ^ 2 := by
          have hZ : ((r.den ^ 2 : ℕ) : ℤ) ∣ r.num ^ 2 := ⟨d, by push_cast; linarith⟩
          rw [← Int.natAbs_sq r.num] at hZ
          exact Int.natCast_dvd_natCast.mp hZ
        have hd1' : r.den ^ 2 = 1 := Nat.dvd_one.mp (hcop.symm.dvd_of_dvd_mul_left (by simpa using hdvd))
        nlinarith
      have hd_sq_k : r.num ^ 2 = d := by
        have hr_eq : (r.num : ℚ) = r := by rw [← Rat.num_div_den r, hrden1]; norm_num
        have hq : (r.num : ℚ) ^ 2 = (d : ℚ) := by rw [hr_eq]; exact hroot
        exact_mod_cast hq
      have hu : IsUnit r.num := hd_sq r.num ⟨1, by rw [← hd_sq_k]; ring⟩
      rcases Int.isUnit_iff.mp hu with h1 | h1 <;> rw [← hd_sq_k, h1] <;> norm_num
    have hBm2 : ((m : ℤ) : ℚ) ^ 2 = (B : ℚ) := by
      have : (m : ℤ) ^ 2 = B := by rw [hBm, hd1, one_mul]
      exact_mod_cast this
    have hker := ker_alphaHom_rat_le_range_phiHat hB hBm2
    have ⟨hfin_ran, hcard_ran⟩ := card_range_alphaHom_rat_le hB hBm2
    obtain ⟨hfin_out, hcard_out⟩ := hsurj_from_range (K := ℚ) (alphaHom hB ((m : ℤ) : ℚ) hBm2) (fun P hP => hker hP) hfin_ran
    refine ⟨hfin_out, ?_⟩
    calc Nat.card ((curveB (B : ℚ)).Point ⧸ (phiHatHom (B : ℚ) hB).range)
        ≤ Nat.card (Set.range (alphaHom hB ((m : ℤ) : ℚ) hBm2)) := hcard_out
      _ ≤ 3 ^ (6 * B.natAbs).primeFactors.card := hcard_ran
      _ ≤ 9 * 3 ^ (2 * (6 * B.natAbs).primeFactors.card) := by
          have hpow : 3 ^ (6 * B.natAbs).primeFactors.card ≤ 3 ^ (2 * (6 * B.natAbs).primeFactors.card) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega

/- ## Section 6: Final Assembly for `OMA.solution` -/

lemma primeFactors_six_mul_twentyseven (B : ℤ) :
    (6 * (-27 * B).natAbs).primeFactors = (6 * B.natAbs).primeFactors := by
  by_cases hB0 : B = 0
  · subst hB0; simp
  · ext p
    simp only [Nat.mem_primeFactors, ne_eq, Int.natAbs_mul]
    have h27 : (-27 : ℤ).natAbs = 27 := rfl
    rw [h27]
    constructor
    · rintro ⟨hp, hdvd, hne⟩
      refine ⟨hp, ?_, mul_ne_zero (by norm_num) (Int.natAbs_ne_zero.mpr hB0)⟩
      have hdvd' : p ∣ 6 * 27 * B.natAbs := by rwa [mul_assoc]
      rcases hp.dvd_mul.mp hdvd' with h1 | h2
      · rcases hp.dvd_mul.mp h1 with h6 | h27'
        · exact dvd_mul_of_dvd_left h6 _
        · have hp3 : p ∣ 3 := hp.dvd_of_dvd_pow (show p ∣ 3 ^ 3 by exact h27')
          exact dvd_mul_of_dvd_left (dvd_trans hp3 (by decide : 3 ∣ 6)) _
      · exact dvd_mul_of_dvd_right h2 _
    · rintro ⟨hp, hdvd, hne⟩
      refine ⟨hp, ?_, mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (Int.natAbs_ne_zero.mpr hB0))⟩
      have : 6 * (27 * B.natAbs) = 27 * (6 * B.natAbs) := by ring
      rw [this]; exact dvd_mul_of_dvd_right hdvd 27

end OMA.P_EllipticCurveRank_H2

open Classical in
theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1.H2 := by
  open OMA.P_EllipticCurveRank_H2 in
  refine ⟨81, 4, fun E hA => ?_⟩
  have hB_int : E.B ≠ 0 := by
    have hΔ := E.Δ_ne_zero
    rw [hA] at hΔ
    intro h0; rw [h0] at hΔ; norm_num at hΔ
  have hB : (E.B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB_int
  have h27B : ((-27 * E.B : ℤ) : ℚ) ≠ 0 := by push_cast; exact mul_ne_zero (by norm_num) hB
  have hcurve : E.toWeierstrass = curveB (E.B : ℚ) := by
    unfold EllipticCurveRank.RatEllipticCurve.toWeierstrass curveB
    rw [hA]; simp
  have htransport : ∀ {B₁ B₂ : ℚ} (h1 : B₁ ≠ 0) (h2 : B₂ ≠ 0), B₁ = B₂ →
      (Finite ((curveB B₁).Point ⧸ (phiHatHom B₁ h1).range) ↔
       Finite ((curveB B₂).Point ⧸ (phiHatHom B₂ h2).range)) ∧
      Nat.card ((curveB B₁).Point ⧸ (phiHatHom B₁ h1).range) =
      Nat.card ((curveB B₂).Point ⧸ (phiHatHom B₂ h2).range) := by
    rintro B₁ _ h1 h2 rfl; exact ⟨Iff.rfl, rfl⟩
  have h27_eq : ((-27 * E.B : ℤ) : ℚ) = -27 * (E.B : ℚ) := by push_cast; rfl
  -- First obtain a squarefree decomposition of E.B and -27 * E.B to prove Module.Finite ℤ E.Point unconditionally:
  have hsqfree_decomp : ∀ n : ℤ, n ≠ 0 → ∃ (d : ℤ) (m : ℕ), Squarefree d ∧ n = d * (m : ℤ) ^ 2 := by
    intro n hn
    let d_nat : ℕ := ∏ p ∈ n.natAbs.primeFactors, p ^ (n.natAbs.factorization p % 2)
    let m_nat : ℕ := ∏ p ∈ n.natAbs.primeFactors, p ^ (n.natAbs.factorization p / 2)
    have hprod : d_nat * m_nat ^ 2 = n.natAbs := by
      dsimp only [d_nat, m_nat]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr hn)]
      rw [Finsupp.prod, Nat.support_factorization]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_mul, ← pow_add, Nat.mod_add_div']
    have hd_sq_nat : Squarefree d_nat := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have hfac_le : d_nat.factorization p ≤ 1 := by
        dsimp only [d_nat]
        have hne0 : ∀ q ∈ n.natAbs.primeFactors, q ^ (n.natAbs.factorization q % 2) ≠ 0 :=
          fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
        rw [Nat.factorization_prod hne0, Finsupp.finsetSum_apply]
        by_cases hp_in : p ∈ n.natAbs.primeFactors
        · rw [Finset.sum_eq_single p]
          · rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]
            omega
          · intro q hq hqp
            have hndvd : ¬p ∣ q := fun hd => hqp ((Nat.prime_of_mem_primeFactors hq).dvd_iff_eq hp.ne_one |>.mp hd)
            rw [Nat.factorization_pow, Finsupp.smul_apply,
              Nat.factorization_eq_zero_of_not_dvd hndvd, smul_zero]
          · intro hp'; exact absurd hp_in hp'
        · rw [Finset.sum_eq_zero]
          · omega
          · intro q hq
            have hqp : q ≠ p := fun h => hp_in (h ▸ hq)
            have hndvd : ¬p ∣ q := fun hd => hqp ((Nat.prime_of_mem_primeFactors hq).dvd_iff_eq hp.ne_one |>.mp hd)
            rw [Nat.factorization_pow, Finsupp.smul_apply,
              Nat.factorization_eq_zero_of_not_dvd hndvd, smul_zero]
      have hd0 : d_nat ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; exact Int.natAbs_ne_zero.mpr hn hprod.symm
      have h2le : 2 ≤ d_nat.factorization p := by
        have hpp' : p ^ 2 ∣ d_nat := by simpa [sq] using hpp
        exact (hp.pow_dvd_iff_le_factorization hd0).mp hpp'
      omega
    rcases Int.natAbs_eq n with hpos | hneg
    · refine ⟨(d_nat : ℤ), m_nat, Int.squarefree_natCast.mpr hd_sq_nat, ?_⟩
      rw [hpos, ← hprod]; push_cast; ring
    · refine ⟨-(d_nat : ℤ), m_nat, fun x hx =>
        (Int.squarefree_natCast.mpr hd_sq_nat) x (by obtain ⟨k, hk⟩ := hx; exact ⟨-k, by linear_combination -hk⟩), ?_⟩
      rw [hneg, ← hprod]; push_cast; ring
  have hfin_E : Module.Finite ℤ (curveB (E.B : ℚ)).Point := by
    obtain ⟨d1, m1, hd1, hB1⟩ := hsqfree_decomp E.B hB_int
    obtain ⟨d2, m2, hd2, hB2⟩ := hsqfree_decomp (-27 * E.B) (mul_ne_zero (by norm_num) hB_int)
    have h1 := (card_quot_phiHat_le hB hd1 hB1).1
    have h2 := (card_quot_phiHat_le h27B hd2 hB2).1
    have h2' : Finite ((curveB (-27 * (E.B : ℚ))).Point ⧸
        (phiHatHom (-27 * (E.B : ℚ)) (mul_ne_zero (by norm_num) hB)).range) :=
      (htransport h27B (mul_ne_zero (by norm_num) hB) h27_eq).1.mp h2
    have hfin3 := (card_quot_three_le_mul hB h1 h2').1
    exact mordell_weil_of_finite_quot_three hB hfin3
  refine ⟨by rwa [hcurve], fun d₁ d₂ m₁ m₂ hd₁ hd₂ hB₁ hB₂ => ?_⟩
  have hB₂' : -27 * E.B = d₂ * ((3 * m₂ : ℕ) : ℤ) ^ 2 := by
    push_cast; linear_combination 9 * hB₂
  have ⟨hfin1, hcard1⟩ := card_quot_phiHat_le hB hd₁ hB₁
  have ⟨hfin2, hcard2⟩ := card_quot_phiHat_le h27B hd₂ hB₂'
  have htr := htransport h27B (mul_ne_zero (by norm_num) hB) h27_eq
  have hfin2' : Finite ((curveB (-27 * (E.B : ℚ))).Point ⧸
      (phiHatHom (-27 * (E.B : ℚ)) (mul_ne_zero (by norm_num) hB)).range) :=
    htr.1.mp hfin2
  have hcard2' : Nat.card ((curveB (-27 * (E.B : ℚ))).Point ⧸
      (phiHatHom (-27 * (E.B : ℚ)) (mul_ne_zero (by norm_num) hB)).range) ≤
      9 * 3 ^ (2 * (6 * (-27 * E.B).natAbs).primeFactors.card) *
        (if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ)) then
          letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ))) := ⟨h⟩
          Nat.card {x : ClassGroup (NumberField.RingOfIntegers
            (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ)))) // x ^ 3 = 1}
        else 1) := by
    rw [← htr.2]; exact hcard2
  rw [primeFactors_six_mul_twentyseven E.B] at hcard2'
  have hcard3 := (card_quot_three_le_mul hB hfin1 hfin2').2
  have hrank_le : 3 ^ E.rank ≤
      Nat.card ((curveB (E.B : ℚ)).Point ⧸ (3 • AddMonoidHom.id (curveB (E.B : ℚ)).Point).range) := by
    have hr : E.rank = Module.finrank ℤ (curveB (E.B : ℚ)).Point := by
      unfold EllipticCurveRank.RatEllipticCurve.rank; rw [hcurve]
    rw [hr]
    exact three_pow_finrank_le_card_quot_three (curveB (E.B : ℚ)).Point
  have hnat_bound : 3 ^ E.rank ≤
      81 * 3 ^ (4 * (6 * E.B.natAbs).primeFactors.card) *
        (if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ)) then
          letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ))) := ⟨h⟩
          Nat.card {x : ClassGroup (NumberField.RingOfIntegers
            (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ)))) // x ^ 3 = 1}
        else 1) *
        (if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ)) then
          letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ))) := ⟨h⟩
          Nat.card {x : ClassGroup (NumberField.RingOfIntegers
            (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ)))) // x ^ 3 = 1}
        else 1) := by
    calc 3 ^ E.rank
        ≤ Nat.card ((curveB (E.B : ℚ)).Point ⧸ (3 • AddMonoidHom.id (curveB (E.B : ℚ)).Point).range) := hrank_le
      _ ≤ Nat.card ((curveB (E.B : ℚ)).Point ⧸ (phiHatHom (E.B : ℚ) hB).range) *
          Nat.card ((curveB (-27 * (E.B : ℚ))).Point ⧸ (phiHatHom (-27 * (E.B : ℚ)) (mul_ne_zero (by norm_num) hB)).range) :=
            hcard3
      _ ≤ (9 * 3 ^ (2 * (6 * E.B.natAbs).primeFactors.card) *
            (if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ)) then
              letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ))) := ⟨h⟩
              Nat.card {x : ClassGroup (NumberField.RingOfIntegers
                (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ)))) // x ^ 3 = 1}
            else 1)) *
          (9 * 3 ^ (2 * (6 * E.B.natAbs).primeFactors.card) *
            (if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ)) then
              letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ))) := ⟨h⟩
              Nat.card {x : ClassGroup (NumberField.RingOfIntegers
                (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ)))) // x ^ 3 = 1}
            else 1)) := Nat.mul_le_mul hcard1 hcard2'
      _ = 81 * 3 ^ (4 * (6 * E.B.natAbs).primeFactors.card) *
          (if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ)) then
            letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ))) := ⟨h⟩
            Nat.card {x : ClassGroup (NumberField.RingOfIntegers
              (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ)))) // x ^ 3 = 1}
          else 1) *
          (if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ)) then
            letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ))) := ⟨h⟩
            Nat.card {x : ClassGroup (NumberField.RingOfIntegers
              (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ)))) // x ^ 3 = 1}
          else 1) := by
            set k := (6 * E.B.natAbs).primeFactors.card
            set h₁ := (if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ)) then
              letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ))) := ⟨h⟩
              Nat.card {x : ClassGroup (NumberField.RingOfIntegers
                (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ)))) // x ^ 3 = 1}
            else 1)
            set h₂ := (if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ)) then
              letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ))) := ⟨h⟩
              Nat.card {x : ClassGroup (NumberField.RingOfIntegers
                (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ)))) // x ^ 3 = 1}
            else 1)
            have hpow : 3 ^ (2 * k) * 3 ^ (2 * k) = 3 ^ (4 * k) := by
              rw [← pow_add]; congr 1; ring
            calc (9 * 3 ^ (2 * k) * h₁) * (9 * 3 ^ (2 * k) * h₂)
                = 81 * (3 ^ (2 * k) * 3 ^ (2 * k)) * h₁ * h₂ := by ring
              _ = 81 * 3 ^ (4 * k) * h₁ * h₂ := by rw [hpow]
  exact_mod_cast hnat_bound
