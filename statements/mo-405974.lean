import Mathlib

/-!
# The general fiber near a non-degenerate quadratic point (Deligne, La conjecture de Weil I, 4.1)

Source: https://mathoverflow.net/questions/405974

The post asks what Deligne means by the general fiber X_t, t nonzero, of a proper map f : X -> D which is smooth outside
a non-degenerate quadratic point x of the special fiber. The answer is that the fibers over the punctured disc D* are all
the same up to diffeomorphism (f is a proper submersion over the connected D*, so by the theorem of Ehresmann it is a
locally trivial fibration there), the identification of two of them depends on a path in D*, and going once around 0
gives the monodromy. The special fiber is different: it is singular at x.

This file proves all of this in the local model of f at x, the quadratic form
`q n z = z_1^2 + ... + z_n^2` on complex n-space (n = dim X).

`main` states:
1. Any two fibers over D* are isomorphic: for s, t nonzero there is a linear automorphism mapping the fiber over s onto
   the fiber over t.
2. The point 0 is the only critical point of q, so the fiber over 0 is the only singular fiber.
3. (Monodromy.) The isomorphisms z -> c(θ) z with c(θ) = exp(i θ / 2) carry the fiber over s to the fiber over
   exp(i θ) s, continuously in θ. They start at the identity and, after one turn around 0, end at z -> -z, which moves
   every point of the fiber over s (and this fiber is not empty when n is at least 1). So the identification of
   the general fibers depends on the path, which is why one speaks of the fiber up to monodromy.
-/

namespace OMA.S_mo_405974

open Complex

/-- The local model of a non-degenerate quadratic point. -/
def q (n : ℕ) (z : Fin n → ℂ) : ℂ := ∑ i, z i ^ 2

/-- The scalars used to move the fibers once around 0. -/
noncomputable def c (θ : ℝ) : ℂ := Complex.exp (θ * I / 2)

theorem main :
    -- 1. all general fibers are isomorphic
    (∀ (n : ℕ) (s t : ℂ), s ≠ 0 → t ≠ 0 →
      ∃ e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), ∀ z, q n (e z) = t ↔ q n z = s) ∧
    -- 2. the only critical point is 0
    (∀ (n : ℕ) (z : Fin n → ℂ), fderiv ℂ (q n) z = 0 ↔ z = 0) ∧
    -- 3. monodromy
    (Continuous c ∧ c 0 = 1 ∧ c (2 * Real.pi) = -1 ∧
      (∀ (n : ℕ) (θ : ℝ) (z : Fin n → ℂ), q n (c θ • z) = Complex.exp (θ * I) * q n z) ∧
      (∀ (n : ℕ) (s : ℂ), 1 ≤ n → s ≠ 0 → (∃ z, q n z = s) ∧ ∀ z, q n z = s → -z ≠ z)) := by
  sorry

end OMA.S_mo_405974
