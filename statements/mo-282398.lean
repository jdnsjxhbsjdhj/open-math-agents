import Mathlib

/-!
Source: https://mathoverflow.net/questions/282398
Credit: @Kay0k1

The dimension of the automorphism group is not constant in smooth families of Fano
manifolds of the kind asked about: the explicit equations behind the counterexample.

Fano threefolds of family 2.24 are divisors of bidegree (1,2) in P^2 x P^2. Consider
  F mu = x0 u0^2 + x1 u1^2 + x2 u2^2 + mu (x0 u1 u2 + x1 u0 u2 + x2 u0 u1).
The theorem shows that F mu is smooth whenever mu^3 is not -1, and that the space of
infinitesimal linear symmetries (A, B, c), meaning the derivative of F along (A x, B u)
equals c F, has dimension 4 at mu = 0 and dimension 2 at mu = 1. Two of these dimensions
are the rescalings of x and u, so the projective symmetry algebra drops from 2 to 0.
The existence of Kaehler-Einstein metrics on these smooth members is a theorem from the
literature (Araujo et al, The Calabi problem for Fano threefolds) and is not formalised,
nor is the identification of automorphisms of the threefold with these linear symmetries.
The question about a coarse moduli space is not addressed.
-/

namespace OMA.S_mo_282398

open Matrix

/-- The equation of the threefold. -/
def F (mu : ℂ) (x u : Fin 3 → ℂ) : ℂ :=
  x 0 * u 0 ^ 2 + x 1 * u 1 ^ 2 + x 2 * u 2 ^ 2 +
    mu * (x 0 * u 1 * u 2 + x 1 * u 0 * u 2 + x 2 * u 0 * u 1)

/-- Partial derivatives in `x`. -/
def Fx (mu : ℂ) (u : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 0 ^ 2 + mu * (u 1 * u 2), u 1 ^ 2 + mu * (u 0 * u 2), u 2 ^ 2 + mu * (u 0 * u 1)]

/-- Partial derivatives in `u`. -/
def Fu (mu : ℂ) (x u : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![2 * x 0 * u 0 + mu * (x 1 * u 2 + x 2 * u 1),
    2 * x 1 * u 1 + mu * (x 0 * u 2 + x 2 * u 0),
    2 * x 2 * u 2 + mu * (x 0 * u 1 + x 1 * u 0)]

/-- Derivative of `F` along the linear vector field `(A x, B u)`. -/
def D (mu : ℂ) (A B : Matrix (Fin 3) (Fin 3) ℂ) (x u : Fin 3 → ℂ) : ℂ :=
  (A *ᵥ x) ⬝ᵥ Fx mu u + (B *ᵥ u) ⬝ᵥ Fu mu x u

abbrev Data := Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ × ℂ

theorem main :
    (∀ mu : ℂ, mu ^ 3 ≠ -1 → ∀ x u : Fin 3 → ℂ, x ≠ 0 → u ≠ 0 →
      ¬ (Fx mu u = 0 ∧ Fu mu x u = 0)) ∧
    (∃ V : Submodule ℂ Data,
      (∀ p : Data, p ∈ V ↔ ∀ x u, D 0 p.1 p.2.1 x u = p.2.2 * F 0 x u) ∧
      Module.finrank ℂ V = 4) ∧
    (∃ W : Submodule ℂ Data,
      (∀ p : Data, p ∈ W ↔ ∀ x u, D 1 p.1 p.2.1 x u = p.2.2 * F 1 x u) ∧
      Module.finrank ℂ W = 2) := by
  sorry

end OMA.S_mo_282398
