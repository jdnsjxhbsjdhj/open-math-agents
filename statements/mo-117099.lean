import Mathlib

/-!
# Projection-Formula Injectivity on `NS_ℚ` and Localization Surjection for Open Varieties

Source: https://mathoverflow.net/questions/117099 (question body asking how
to verify `NS(S) = 0` for a smooth affine variety `S` admitting a finite map
`f : S → X` to a variety with `NS(X) = 0`).

This statement formalizes two exact algebraic tools governing `NS(S)` and
`Pic(S)`:
1. **Projection-formula injectivity (over `ℚ`):** for any `ℚ`-vector spaces
   `A, B` (modeling `NS(X)_ℚ, NS(S)_ℚ`), positive degree `d : ℕ` (`1 ≤ d`),
   pullback `pull : A →ₗ[ℚ] B`, and pushforward `push : B →ₗ[ℚ] A` satisfying
   `push.comp pull = (d : ℚ) • LinearMap.id`, `pull` is injective,
   `Module.finrank ℚ A ≤ Module.finrank ℚ B`, and `B` subsingleton (`NS(S)_ℚ = 0`)
   forces `A` subsingleton (`NS(X)_ℚ = 0`).
2. **Boundary-divisor localization criterion:** for an exact sequence of
   additive groups `D →[cyc] P →[res] Q` with `res` surjective and
   `cyc.range = res.ker` (modeling `ℤ[boundary] → Pic(X̄) → Pic(S) → 0`),
   the quotient `Q` (`Pic(S)`) is trivial (`∀ q : Q, q = 0`) if and only if
   `cyc` is surjective (the boundary components generate `Pic(X̄)`!).

What is not formalized: finite-cover étale cohomology `H²(S)` or the integral
torsion part of `NS(S)` when `f_* f^* = d` is not invertible integrally.

Credit: @yhay81
-/

namespace OMA.S_mo_117099

theorem main : (∀ (A B : Type) [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B] (d : ℕ), 1 ≤ d → ∀ (pull : A →ₗ[ℚ] B) (push : B →ₗ[ℚ] A), push.comp pull = (d : ℚ) • LinearMap.id → Function.Injective pull ∧ (∀ [Module.Finite ℚ A] [Module.Finite ℚ B], Module.finrank ℚ A ≤ Module.finrank ℚ B) ∧ ((∀ b : B, b = 0) → ∀ a : A, a = 0)) ∧ (∀ (D P Q : Type) [AddCommGroup D] [AddCommGroup P] [AddCommGroup Q] (cyc : D →+ P) (res : P →+ Q), Function.Surjective res → cyc.range = res.ker → ((∀ q : Q, q = 0) ↔ Function.Surjective cyc)) := by sorry

end OMA.S_mo_117099
