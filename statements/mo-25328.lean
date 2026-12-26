import Mathlib

/-!
# Unit Groups, Prime Splitting, and Small-Norm Bounds for Imaginary Quadratic Orders

Source: https://mathoverflow.net/questions/25328 (question body on the
reduction map from `j`-invariants of elliptic curves with CM by `𝒪_K` to
characteristic `p` when `p ∉ {2, 3}` splits completely in `K`).

This statement formalizes three exact arithmetic facts for imaginary quadratic
norms `N_D(x, y) = x ^ 2 + D * y ^ 2` (`D ≥ 1`):
1. **Units of `ℤ[√(-D)]`:** for `D = 1`, `x ^ 2 + y ^ 2 = 1` has precisely the
   `4` integer solutions `(1, 0), (-1, 0), (0, 1), (0, -1)`; for every `D ≥ 2`,
   `x ^ 2 + D * y ^ 2 = 1` has precisely the `2` integer solutions `(1, 0), (-1, 0)`.
2. **Small-norm elements lie in `ℤ`:** for any `D ≥ 1` and `x y : ℤ`, if
   `x ^ 2 + D * y ^ 2 < D`, then `y = 0` (the basic degree bound restricting
   low-degree endomorphisms/isogenies of CM elliptic curves).
3. **Splitting gives distinct conjugate roots modulo `p`:** for any odd prime
   `p` and any `D : ℤ` with `¬ (p : ℤ) ∣ D`, if `r : ZMod p` satisfies
   `r ^ 2 + (D : ZMod p) = 0`, then `(-r) ^ 2 + (D : ZMod p) = 0` and `r ≠ -r`.

What is not formalized: Hilbert class fields, Deuring's lifting theorem, or
injectivity of the CM `j`-invariant reduction map modulo `𝔓`.

Credit: @yhay81
-/

namespace OMA.S_mo_25328

theorem main : ((∀ x y : ℤ, x ^ 2 + y ^ 2 = 1 ↔ (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1)) ∧ (∀ D x y : ℤ, 2 ≤ D → (x ^ 2 + D * y ^ 2 = 1 ↔ (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0)))) ∧ (∀ D x y : ℤ, 1 ≤ D → x ^ 2 + D * y ^ 2 < D → y = 0) ∧ (∀ (p : ℕ) (D : ℤ) (r : ZMod p), Nat.Prime p → p ≠ 2 → ¬ (p : ℤ) ∣ D → r ^ 2 + (D : ZMod p) = 0 → (-r) ^ 2 + (D : ZMod p) = 0 ∧ r ≠ -r) := by sorry

end OMA.S_mo_25328
