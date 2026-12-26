import Mathlib

/-!
# Extending mapping classes of a trivially embedded surface over the 4-sphere

Source: https://mathoverflow.net/questions/71184
Credit: @Kay0k1

The post asks why the conjugated Dehn twist C4 C3 C4^(-1), for two basic curves c3, c4 meeting once
on a trivially embedded surface in S^4, extends to a self-diffeomorphism of S^4.  The curves c3, c4
fill a one-holed torus, and this file treats the torus model of the question.

R5 = C x C x R, rho is the squared distance to 0, and the 4-sphere is the level set rho = 2.  The
trivially embedded torus is |u| = |w| = 1, t = 0; it lies in the equatorial 3-sphere t = 0 and bounds
the solid torus |u| >= 1 there.  An integer matrix A acts on the torus by the linear map of angles.
Extends A says that this torus map is the restriction of a smooth diffeomorphism of R5, with smooth
inverse, which preserves every sphere centred at 0 (so it restricts to a diffeomorphism of S^4).

T3 and T4 are the Dehn twists about the two basic curves.  The theorem says
1. T4 * T3 * T4^(-1) extends;
2. more generally every A of determinant 1 or -1 which preserves the Rokhlin quadratic form
   q(x, y) = x * y modulo 2 extends;
3. neither T3 nor T4 preserves q, whereas T4 * T3 * T4^(-1) does.
Scope: genus one, linear representatives of the mapping classes.
-/

namespace OMA.S_mo_71184

/-- Real 5-space. -/
abbrev R5 : Type := ℂ × ℂ × ℝ

/-- Squared Euclidean distance to the origin; the 4-sphere is the set where it equals 2. -/
noncomputable def rho (p : R5) : ℝ :=
  Complex.normSq p.1 + Complex.normSq p.2.1 + p.2.2 ^ 2

/-- The trivially embedded torus, parametrised by two angles. -/
noncomputable def torus (x y : ℝ) : R5 :=
  (Complex.exp (x * Complex.I), Complex.exp (y * Complex.I), 0)

/-- The linear torus map given by A is the restriction of a diffeomorphism of 5-space which
preserves all spheres centred at the origin. -/
def Extends (A : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ F G : R5 → R5,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧
    Function.LeftInverse G F ∧ Function.RightInverse G F ∧
    (∀ p, rho (F p) = rho p) ∧
    ∀ x y : ℝ, F (torus x y) =
      torus ((A 0 0 : ℝ) * x + (A 0 1 : ℝ) * y) ((A 1 0 : ℝ) * x + (A 1 1 : ℝ) * y)

/-- A preserves the quadratic form q(x, y) = x * y modulo 2. -/
def PreservesQ (A : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, (A 0 0 * x + A 0 1 * y) * (A 1 0 * x + A 1 1 * y) ≡ x * y [ZMOD 2]

/-- Dehn twist about the first basic curve. -/
def T3 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

/-- Dehn twist about the second basic curve. -/
def T4 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -1, 1]

theorem main :
    (∀ x y : ℝ, rho (torus x y) = 2) ∧
    Extends (T4 * T3 * T4⁻¹) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℤ, (A.det = 1 ∨ A.det = -1) → PreservesQ A → Extends A) ∧
    PreservesQ (T4 * T3 * T4⁻¹) ∧ ¬ PreservesQ T3 ∧ ¬ PreservesQ T4 := by
  sorry

end OMA.S_mo_71184
