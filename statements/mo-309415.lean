import Mathlib

/-!
# Non-Archimedean vs. Archimedean Absolute Values Dichotomy

Source: https://mathoverflow.net/questions/309415 (question body asking what
happens when Archimedean valuations are included alongside non-Archimedean
valuations in `Spa` of adic spaces).

For any commutative ring `K` and real absolute value `v : AbsoluteValue K ℝ`:
`v` satisfies the **ultrametric (non-Archimedean) inequality**
`∀ x y : K, v (x + y) ≤ max (v x) (v y)` **if and only if** `v` is bounded by
`1` on the prime ring `ℕ`: `∀ n : ℕ, v (n : K) ≤ 1`.
(Hence `v` is Archimedean iff `∃ n : ℕ, 1 < v (n : K)`!)

What is not formalized: defining an Arakelov-type cousin of Huber's adic
spaces combining Archimedean and non-Archimedean valuations.

Credit: @yhay81
-/

namespace OMA.S_mo_309415

theorem main : ∀ (K : Type) [CommRing K] (v : AbsoluteValue K ℝ), (∀ x y : K, v (x + y) ≤ max (v x) (v y)) ↔ (∀ n : ℕ, v (n : K) ≤ 1) := by sorry

end OMA.S_mo_309415
