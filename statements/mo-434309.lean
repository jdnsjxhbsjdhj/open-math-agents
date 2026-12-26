import Mathlib

/-!
# Siegel Variety Middle Degree, Projective Limits, and `p`-Primary Torsion

Source: https://mathoverflow.net/questions/434309 (question body and Edit 1 on
generalizing Sharifi's conjecture from `H¹(Y₁(pⁿ), ℤ_p)` to
`H^{g(g+1)/2}(Y₁(pⁿ), ℤ_p)` and `lim Cl(ℚ(μ_{pⁿ}))[p^∞]`).

1. Siegel variety middle cohomology degree `d(g) := g * (g + 1) / 2`:
   `2 ∣ g * (g + 1)` for all `g : ℕ`, with `d(1) = 1` (modular curves),
   `d(2) = 3` (genus-`2` Siegel threefolds), and `d(3) = 6`.
2. Projective limit submodule: for any commutative ring `R`, sequence of
   `R`-modules `M : ℕ → Type`, and transition maps `t n : M (n + 1) →ₗ[R] M n`,
   the inverse limit `{x : ∀ n, M n | ∀ n, t n (x (n + 1)) = x n}` forms an
   `R`-submodule of `∀ n, M n`.
3. `p`-primary torsion subgroup: for any additive abelian group `A` and
   `p : ℕ`, `{a : A | ∃ k : ℕ, p ^ k • a = 0}` forms an `AddSubgroup A`.

What is not formalized: Sharifi's conjecture or its generalization to Siegel
modular varieties `Y₁(pⁿ)` of genus `g ≥ 2`.

Credit: @yhay81
-/

namespace OMA.S_mo_434309

theorem main : (∀ g : ℕ, 2 ∣ g * (g + 1)) ∧ (1 * (1 + 1) / 2 = 1 ∧ 2 * (2 + 1) / 2 = 3 ∧ 3 * (3 + 1) / 2 = 6) ∧ (∀ (R : Type) [CommRing R] (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)] (t : ∀ n, M (n + 1) →ₗ[R] M n), ∃ L : Submodule R (∀ n, M n), ∀ x : ∀ n, M n, x ∈ L ↔ ∀ n : ℕ, t n (x (n + 1)) = x n) ∧ (∀ (A : Type) [AddCommGroup A] (p : ℕ), ∃ T : AddSubgroup A, ∀ a : A, a ∈ T ↔ ∃ k : ℕ, p ^ k • a = 0) := by sorry

end OMA.S_mo_434309
