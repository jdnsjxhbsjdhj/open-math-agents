import Mathlib

/-!
# First-order deformation of a conserved quantity in a Lie (Poisson) algebra

Source: https://mathoverflow.net/questions/106741
Credit: @Kay0k1

Hamiltonian form of Noether: Q is an invariant of H when [Q, H] = 0. Deform H to H + t H1 and
ask for a deformed invariant Q + t Q1. In any Lie algebra over a field K of characteristic
not 2: (1) Q + t Q1 is an invariant of H + t H1 for every t if and only if [Q,H] = 0,
[Q,H1] + [Q1,H] = 0 and [Q1,H1] = 0; so the first-order problem is to solve
[H, Q1] = [Q, H1], i.e. the obstruction [Q, H1] must lie in the image of ad H.
(2) The obstruction is an ad H cocycle relative to the deformation: if [Q,H] = 0 then
[H,[Q,H1]] = [Q,[H,H1]]. (3) The correction Q1 is unique exactly up to invariants of H.
(4) Invariants of H are closed under the bracket (Poisson theorem).
Scope: one-parameter linear deformations in an abstract Lie algebra; variational calculus,
Lagrangian Noether theorem and L-infinity deformations are not formalized. Weak fit: the
post is a reference request.
-/

namespace OMA.S_mo_106741

theorem main :
    ∀ (K L : Type) [Field K] [LieRing L] [LieAlgebra K L], (2 : K) ≠ 0 →
      (∀ H H1 Q Q1 : L,
        (∀ t : K, ⁅Q + t • Q1, H + t • H1⁆ = 0) ↔
          (⁅Q, H⁆ = 0 ∧ ⁅Q, H1⁆ + ⁅Q1, H⁆ = 0 ∧ ⁅Q1, H1⁆ = 0)) ∧
      (∀ H H1 Q : L, ⁅Q, H⁆ = 0 → ⁅H, ⁅Q, H1⁆⁆ = ⁅Q, ⁅H, H1⁆⁆) ∧
      (∀ H H1 Q Q1 Q1' : L, ⁅Q, H1⁆ + ⁅Q1, H⁆ = 0 →
        (⁅Q, H1⁆ + ⁅Q1', H⁆ = 0 ↔ ⁅Q1' - Q1, H⁆ = 0)) ∧
      (∀ H P Q : L, ⁅P, H⁆ = 0 → ⁅Q, H⁆ = 0 → ⁅⁅P, Q⁆, H⁆ = 0) := by
  sorry

end OMA.S_mo_106741
