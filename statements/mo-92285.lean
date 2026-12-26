import Mathlib

/-!
# Rauch Variational Formula: Symmetry, Period Normalization, and Double-Pole Kernel

Source: https://mathoverflow.net/questions/92285 (question body recalling the
Rauch variational formula `d/dλ_k W(P, Q) = (1/2) W(P_k, Q) W(P, P_k)` for the
symmetric fundamental bidifferential `W(P, Q)` with double pole `1 / (x - y)²`
and vanishing `a`-periods `∫_{a_j} W(P, Q) = 0`).

This statement formalizes three exact analytic/algebraic facts:
1. **Local double-pole kernel:** for all `x, y : ℂ` with `x ≠ y`, the Cauchy
   kernel `K(x, y) := 1 / (x - y) ^ 2` is symmetric (`K x y = K y x`) and is
   the exact derivative of the simple pole `y ↦ (x - y)⁻¹`
   (`HasDerivAt (fun z ↦ (x - z)⁻¹) (K x y) y`).
2. **Rauch variation preserves symmetry and `a`-period normalization:** for
   any symmetric kernel `W : S → S → ℂ` (`∀ p q, W p q = W q p`), branch point
   `P_k : S`, and linear period functionals `per : ι → (S → ℂ) →ₗ[ℂ] ℂ`, the
   Rauch variation `dW p q := (1 / 2 : ℂ) * W P_k q * W p P_k` is symmetric
   (`dW p q = dW q p`), and whenever `∀ j, per j (fun p ↦ W p P_k) = 0`, it
   preserves vanishing `a`-periods (`∀ j q, per j (fun p ↦ dW p q) = 0`).
3. **Branch-point pole derivative:** for all `x, lam : ℂ` with `x - lam ≠ 0`,
   `HasDerivAt (fun t ↦ (1 / 2 : ℂ) * (t - lam)⁻¹) (-(1 / 2 : ℂ) / (x - lam) ^ 2) x`.

What is not formalized: Riemann surfaces, Hurwitz spaces `H_g^d`, or the
rigorous proof of Rauch's variational formula for `g ≥ 1`.

Credit: @yhay81
-/

namespace OMA.S_mo_92285

theorem main : (∀ x y : ℂ, x ≠ y → 1 / (x - y) ^ 2 = 1 / (y - x) ^ 2 ∧ HasDerivAt (fun z : ℂ ↦ (x - z)⁻¹) (1 / (x - y) ^ 2) y) ∧ (∀ (S ι : Type) (W : S → S → ℂ) (Pk : S) (per : ι → (S → ℂ) →ₗ[ℂ] ℂ), (∀ p q : S, W p q = W q p) → let dW : S → S → ℂ := fun p q ↦ (1 / 2 : ℂ) * W Pk q * W p Pk; (∀ p q : S, dW p q = dW q p) ∧ ((∀ j : ι, per j (fun p ↦ W p Pk) = 0) → ∀ (j : ι) (q : S), per j (fun p ↦ dW p q) = 0)) ∧ (∀ (x : ℂ) (lam : ℂ), x - lam ≠ 0 → HasDerivAt (fun t : ℂ ↦ (1 / 2 : ℂ) * (t - lam)⁻¹) (-(1 / 2 : ℂ) / (x - lam) ^ 2) x) := by sorry

end OMA.S_mo_92285
