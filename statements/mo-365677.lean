import Mathlib

/-!
# The Symplectic Group `Sp(2g, R)`: Subgroup Structure, Determinant, and `Sp(2) = SL(2)`

Source: https://mathoverflow.net/questions/365677 (question body defining the
period domain `D = ∐ Hom(ℂ*, G_ℝ) / G_ℤ` with `G = {M ∈ GL(V) | Mᵀ ψ M = ψ}`
and noting the Siegel component `ℍ^g / Sp(2g, ℤ)`).

For any commutative ring `R` and `g : ℕ`, define the standard symplectic
form `J g := Matrix.fromBlocks (0 : Matrix (Fin g) (Fin g) R) 1 (-1) 0` and
symplectic matrices `Sp g R := {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R | Mᵀ * J g * M = J g}`.
This statement formalizes:
1. **Properties of `J g`:** `(J g)ᵀ = -J g`, `J g * J g = -1`, and
   `(J g).det = 1` (for all `g : ℕ`).
2. **Monoid closure and determinant `±1`:** `1 ∈ Sp g R`, `M₁, M₂ ∈ Sp g R → M₁ * M₂ ∈ Sp g R`,
   and over an integral domain `R`, every `M ∈ Sp g R` satisfies
   `M.det ^ 2 = 1` (hence `M.det = 1 ∨ M.det = -1` and `IsUnit M.det`).
3. **Low-genus identification `Sp(2, R) = SL(2, R)`:** for `g = 1`, a
   `2 × 2` matrix `M : Matrix (Fin 2) (Fin 2) R` satisfies
   `Mᵀ * !![0, 1; -1, 0] * M = !![0, 1; -1, 0]` if and only if `M.det = 1`!

What is not formalized: Nagata compactifications, limiting mixed Hodge
structures, or period domains `D_M` of mixed Hodge structures.

Credit: @yhay81
-/

namespace OMA.S_mo_365677

theorem main : ∀ (R : Type) [CommRing R], (∀ g : ℕ, let J : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R := Matrix.fromBlocks 0 1 (-1) 0; J.transpose = -J ∧ J * J = -1 ∧ (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R).transpose * J * 1 = J ∧ (∀ M₁ M₂, M₁.transpose * J * M₁ = J → M₂.transpose * J * M₂ = J → (M₁ * M₂).transpose * J * (M₁ * M₂) = J)) ∧ (∀ (g : ℕ) (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R), let J : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R := Matrix.fromBlocks 0 1 (-1) 0; J.det = 1 ∧ (M.transpose * J * M = J → M.det ^ 2 = 1)) ∧ (∀ M : Matrix (Fin 2) (Fin 2) R, M.transpose * !![0, 1; -1, 0] * M = !![0, 1; -1, 0] ↔ M.det = 1) := by sorry

end OMA.S_mo_365677
