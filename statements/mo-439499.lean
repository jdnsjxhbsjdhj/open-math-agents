import Mathlib

/-!
Source: https://mathoverflow.net/questions/439499
Credit: @Kay0k1

Is the Cartan-Remmert reduction of a holomorphically convex algebraic variety V algebraic?

For a surface V whose reduction is bimeromorphic, the reduction contracts compact curves of V. The
obstruction to algebraicity is that there might be infinitely many of them, accumulating at the
boundary. This statement excludes that with an explicit bound by the Picard number.

N is the real Néron-Severi space of a smooth projective compactification X, with intersection
form B, h is an ample class, and C i are the classes of distinct irreducible compact curves in V.
Part 1: if the contracted curves have negative definite intersection form (Grauert, Mumford), then
their classes are linearly independent and their number is at most ρ(X) - 1.
Part 2: negative definiteness is automatic for all compact curves of V if some class H of positive
square is orthogonal to them, for example a divisor supported on the boundary.
-/

namespace OMA.S_mo_439499

theorem main :
    ∀ (N : Type) [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
      (B : N →ₗ[ℝ] N →ₗ[ℝ] ℝ), (∀ x y, B x y = B y x) →
      ∀ h : N, 0 < B h h →
      ∀ (ι : Type) (C : ι → N),
      ((∀ a : ι →₀ ℝ, a ≠ 0 →
          B (Finsupp.linearCombination ℝ C a) (Finsupp.linearCombination ℝ C a) < 0) →
        LinearIndependent ℝ C ∧ Finite ι ∧ Nat.card ι + 1 ≤ Module.finrank ℝ N) ∧
      (∀ H : N, 0 < B H H →
        (∀ x, B H x = 0 → x ≠ 0 → B x x < 0) →
        (∀ i, B H (C i) = 0) →
        (∀ i j, i ≠ j → 0 ≤ B (C i) (C j)) →
        (∀ i, 0 < B h (C i)) →
        (∀ a : ι →₀ ℝ, a ≠ 0 →
          B (Finsupp.linearCombination ℝ C a) (Finsupp.linearCombination ℝ C a) < 0) ∧
        Finite ι ∧ Nat.card ι + 1 ≤ Module.finrank ℝ N) := by
  sorry

end OMA.S_mo_439499
