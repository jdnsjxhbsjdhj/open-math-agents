import Mathlib

/-!
# Minimal model versus canonical model of a surface of general type

Source: https://mathoverflow.net/questions/371075

The canonical model is obtained from the minimal model Y by contracting the curves C with K·C = 0.
The statement proves which curves these are, from the intersection theory of Y.

N is the lattice of divisors up to numerical equivalence with its intersection form, H an ample
class (positive square, and negative definite orthogonal complement by the Hodge index theorem),
K the canonical class, with K² > 0 as for a minimal surface of general type, and C a family of
distinct irreducible curves with K·C = 0: distinct curves meet nonnegatively, H·C > 0, and the
adjunction formula gives C² + K·C = 2p - 2 with arithmetic genus p ≥ 0. Then every C is a
(-2)-curve of genus zero, two of them meet at most once, their classes together with K are linearly
independent, so there are at most rank N - 1 of them, and the form is negative definite on their
span.
-/

namespace OMA.S_mo_371075

theorem main : ∀ (N : Type) [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (B : N →ₗ[ℤ] N →ₗ[ℤ] ℤ) (hsymm : ∀ x y, B x y = B y x)
    (H K : N) (hH : 0 < B H H) (hodge : ∀ D, B H D = 0 → D ≠ 0 → B D D < 0)
    (hK : 0 < B K K)
    (ι : Type) (C : ι → N) (meet : ∀ i j, i ≠ j → 0 ≤ B (C i) (C j))
    (ample : ∀ i, 0 < B H (C i)) (hKC : ∀ i, B K (C i) = 0)
    (p : ι → ℕ) (adj : ∀ i, B (C i) (C i) + B K (C i) = 2 * (p i : ℤ) - 2),
    (∀ i, B (C i) (C i) = -2 ∧ p i = 0) ∧
    (∀ i j, i ≠ j → B (C i) (C j) = 0 ∨ B (C i) (C j) = 1) ∧
    LinearIndependent ℤ C ∧
    (Finite ι ∧ Nat.card ι + 1 ≤ Module.finrank ℤ N) ∧
    (∀ D ∈ Submodule.span ℤ (Set.range C), D ≠ 0 → B D D < 0) := by
  sorry

end OMA.S_mo_371075
