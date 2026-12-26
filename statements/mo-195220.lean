import Mathlib

/-!
# Split Unitary Group Isomorphism `U_m(F × F) ≃* GL_m(F)`

Source: https://mathoverflow.net/questions/195220 (question body noting that
at a split place `v` of a quadratic extension `E/F`, `E_v ≃ F × F` turns the
dual pair `U(n, n) × U(V)` into `GL(2n) × GL(m)`).

This statement formalizes the exact matrix-group isomorphism at a split place:
for any commutative ring `R` and `m : ℕ`, equip `R × R` with the swap
involution `σ (a, b) := (b, a)`. A pair of matrices `(A, B) ∈ M_m(R) × M_m(R)`
(representing a matrix over `R × R`) is unitary iff
`A * Bᵀ = 1` and `B * Aᵀ = 1` (equivalently `Aᵀ * B = 1` and `Bᵀ * A = 1`).
This statement proves:
1. **Swap involution properties:** `σ` is a ring automorphism of `R × R` of
   order `2` (`σ (σ x) = x`) whose fixed subring is the diagonal
   `{(a, a) | a : R}` (isomorphic to `R`).
2. **Exact isomorphism `U_m(R × R) ≃* GL_m(R)`:** the subgroup
   `U_m := {p : (Matrix (Fin m) (Fin m) R × Matrix (Fin m) (Fin m) R) | p.1 * p.2ᵀ = 1 ∧ p.2ᵀ * p.1 = 1}`
   is closed under `1`, multiplication, and involution-inverse
   `(A, B) ↦ (Bᵀ, Aᵀ)`, and the first projection `(A, B) ↦ A` gives a group
   isomorphism `U_m ≃* Matrix.GeneralLinearGroup (Fin m) R` (with inverse
   `u ↦ (u.1, (u⁻¹.1)ᵀ)`)!

What is not formalized: Weil representations, global theta lifts for
`U(n, n) × U(V)` or `GL(2n) × GL(m)`, or Kudla–Sweet degenerate principal series.

Credit: @yhay81
-/

namespace OMA.S_mo_195220

theorem main : ∀ (R : Type) [CommRing R] (m : ℕ), (let σ : R × R →+* R × R := { toFun := fun x ↦ (x.2, x.1), map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }; (∀ x : R × R, σ (σ x) = x) ∧ (∀ x : R × R, σ x = x ↔ x.1 = x.2)) ∧ (let U : Set (Matrix (Fin m) (Fin m) R × Matrix (Fin m) (Fin m) R) := {p | p.1 * p.2.transpose = 1 ∧ p.2.transpose * p.1 = 1}; ((1 : Matrix (Fin m) (Fin m) R), (1 : Matrix (Fin m) (Fin m) R)) ∈ U ∧ (∀ p ∈ U, ∀ q ∈ U, (p.1 * q.1, p.2 * q.2) ∈ U) ∧ (∀ p ∈ U, (p.2.transpose, p.1.transpose) ∈ U) ∧ (∀ u : Matrix.GeneralLinearGroup (Fin m) R, (u.1, u⁻¹.1.transpose) ∈ U) ∧ (∀ p : Matrix (Fin m) (Fin m) R × Matrix (Fin m) (Fin m) R, p ∈ U → ∃! u : Matrix.GeneralLinearGroup (Fin m) R, u.1 = p.1 ∧ u⁻¹.1.transpose = p.2)) := by sorry

end OMA.S_mo_195220
