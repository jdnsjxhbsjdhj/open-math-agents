import Mathlib

/-!
# Compact Shimura Curve Discriminants: Squarefreeness and Minimal Value `6`

Source: https://mathoverflow.net/questions/208318 (question body on compact
Shimura curves associated to indefinite quaternion algebras over `ℚ`).

An indefinite quaternion algebra `B / ℚ` is ramified at a finite set
`S : Finset ℕ` of distinct rational primes with `Even S.card`, and has reduced
discriminant `D := ∏ p ∈ S, p`:
1. `Squarefree D`.
2. `B` is split (`D = 1`, noncompact modular curve) iff `S = ∅`.
3. `B` is a division algebra (`S.Nonempty`, compact Shimura curve) implies
   `6 ≤ D` (with equality at `S = {2, 3}`, `D = 2 * 3 = 6`!).

What is not formalized: classifying all isomorphism classes of compact Shimura
curves inside `A_g` up to moduli equivalence.

Credit: @yhay81
-/

namespace OMA.S_mo_208318

theorem main : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Even S.card → let D : ℕ := ∏ p ∈ S, p; Squarefree D ∧ (D = 1 ↔ S = ∅) ∧ (S.Nonempty → 6 ≤ D) := by sorry

end OMA.S_mo_208318
