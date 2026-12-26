import Mathlib

/-!
# Rank-One Relative Picard Group Stability under Specialization

Source: https://mathoverflow.net/questions/495784 (question body on relative
Picard number `ρ(X_s̄ / Z_s̄) = 1` under reduction mod `p` of a divisorial or
flipping contraction).

For finitely generated free `ℤ`-modules `A` and `B` (modeling relative Picard
groups `Pic(X/Z)` and `Pic(X_s̄/Z_s̄)`) with an injective specialization map
`f : A →ₗ[ℤ] B`:
1. `Module.finrank ℤ A ≤ Module.finrank ℤ B`.
2. If `Module.finrank ℤ B = 1` and `A` contains a nonzero element, then
   `Module.finrank ℤ A = 1`, the quotient `B ⧸ LinearMap.range f` is entirely
   torsion (for every `q`, there exists `n : ℕ` with `0 < n` and `n • q = 0`),
   and any two elements `x, y : B` are `ℤ`-linearly dependent.

What is not formalized: klt pairs, spreading out of contractions over a
finitely generated `ℤ`-algebra, or proving `ρ(X_s̄ / Z_s̄) = 1` in [GOST15].

Credit: @yhay81
-/

namespace OMA.S_mo_495784

theorem main : ∀ (A B : Type) [AddCommGroup A] [Module.Finite ℤ A] [Module.Free ℤ A] [AddCommGroup B] [Module.Finite ℤ B] [Module.Free ℤ B] (f : A →ₗ[ℤ] B), Function.Injective f → Module.finrank ℤ A ≤ Module.finrank ℤ B ∧ (Module.finrank ℤ B = 1 → (∃ a : A, a ≠ 0) → Module.finrank ℤ A = 1 ∧ (∀ q : B ⧸ LinearMap.range f, ∃ n : ℕ, 0 < n ∧ n • q = 0) ∧ (∀ x y : B, ∃ c d : ℤ, (c ≠ 0 ∨ d ≠ 0) ∧ c • x + d • y = 0)) := by sorry

end OMA.S_mo_495784
