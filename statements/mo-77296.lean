import Mathlib

/-!
# Kulikov Degeneration Types (`N = 0`, `N² = 0`, `N³ = 0`) for `H²` of a K3 Surface

Source: https://mathoverflow.net/questions/77296 (question body on semistable
reduction and the Kulikov classification of degenerations of K3 surfaces in
positive characteristic via the monodromy operator `N`).

For a weight-`2` monodromy operator `N : V →ₗ[K] V` on a finite-dimensional
`K`-vector space `V` (modeling `H²` of a K3 surface) satisfying `N ^ 3 = 0`
(the three Kulikov types: Type I `N = 0`, Type II `N ≠ 0 ∧ N ^ 2 = 0`,
Type III `N ^ 2 ≠ 0 ∧ N ^ 3 = 0`), this statement formalizes:
1. **Unipotent monodromy formula:** in a ring with `(2 : K) ≠ 0`, defining
   `T := 1 + N + (1 / 2 : K) • N ^ 2` (the finite exponential `exp(N)`),
   we have `(T - 1) ^ 3 = 0` and `(1 - N + (1 / 2 : K) • N ^ 2) * T = 1`
   (so `exp(N)` is unipotent with inverse `exp(-N)`!).
2. **Kernel-image nesting chain:**
   `LinearMap.range (N ^ 2) ≤ LinearMap.ker N ≤ LinearMap.ker (N ^ 2)` and
   `LinearMap.range (N ^ 2) ≤ LinearMap.range N ≤ LinearMap.ker (N ^ 2)`.
3. **Rank monotonicity and Type III bound:** for finite-dimensional `V`,
   `Module.finrank K (LinearMap.range (N ^ 2)) ≤ Module.finrank K (LinearMap.range N)`
   and `3 * Module.finrank K (LinearMap.range (N ^ 2)) ≤ Module.finrank K V`
   (and for `N ^ 2 ≠ 0` there is a Jordan block of size `3`, so `3 ≤ finrank V`!).

What is not formalized: semistable reduction of K3 surfaces in characteristic
`p > 0`, Kuga–Satake families, or the geometric Kulikov list.

Credit: @yhay81
-/

namespace OMA.S_mo_77296

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] (N : Module.End K V), N ^ 3 = 0 → ((2 : K) ≠ 0 → let T := 1 + N + (1 / 2 : K) • N ^ 2; (T - 1) ^ 3 = 0 ∧ (1 - N + (1 / 2 : K) • N ^ 2) * T = 1) ∧ (LinearMap.range (N ^ 2) ≤ LinearMap.ker N ∧ LinearMap.ker N ≤ LinearMap.ker (N ^ 2) ∧ LinearMap.range (N ^ 2) ≤ LinearMap.range N ∧ LinearMap.range N ≤ LinearMap.ker (N ^ 2)) ∧ (Module.finrank K (LinearMap.range (N ^ 2)) ≤ Module.finrank K (LinearMap.range N) ∧ 3 * Module.finrank K (LinearMap.range (N ^ 2)) ≤ Module.finrank K V) := by sorry

end OMA.S_mo_77296
