import Mathlib

/-!
# Weyl Symmetry and Finite `q`-Pochhammer Identities for the `SU(2)` Lens-Space Index

Source: https://mathoverflow.net/questions/284115 (question body introducing
the shorthand `f(z^{±2}) = f(z²) f(z⁻²)` and the `q`-Pochhammer symbols in the
`SU(2)` lens-space superconformal index `ℐ_{SU(2)}(q, t)`).

Over any commutative ring `R`:
1. For any unit `z : Rˣ` and function `f : Rˣ → R`, the Weyl-symmetrized
   product `g z := f (z ^ 2) * f (z⁻¹ ^ 2)` is invariant under `z ↦ z⁻¹` and
   under `z ↦ -z`.
2. For the integrand numerator `(1 - z^2 * q^m) * (1 - z⁻¹^2 * q^m)`:
   it is invariant under `z ↦ z⁻¹` and `z ↦ -z`, equals `1` when `q = 0` and
   `m ≥ 1`, and equals `2 - (z^2 + z⁻¹^2)` when `q = 0` and `m = 0`.
3. For the finite `q`-Pochhammer symbol `qPoch a q N := ∏ k ∈ Finset.range N, (1 - a * q ^ k)`:
   `qPoch a q 0 = 1`, `qPoch a q (N + 1) = qPoch a q N * (1 - a * q ^ N)`,
   `qPoch 1 q N = 0` for `N ≥ 1`, and `qPoch a 0 N = 1 - a` for `N ≥ 1`.

What is not formalized: modularity of the infinite contour-integral `q`-series
`ℐ_{SU(2)}(q, t)` or Chern–Simons invariants of lens spaces `L(p, 1)`.

Credit: @yhay81
-/

namespace OMA.S_mo_284115

theorem main : ∀ (R : Type) [CommRing R], let qPoch := fun (a q : R) (N : ℕ) ↦ ∏ k ∈ Finset.range N, (1 - a * q ^ k); (∀ (f : Rˣ → R) (z : Rˣ), f (z⁻¹ ^ 2) * f ((z⁻¹)⁻¹ ^ 2) = f (z ^ 2) * f (z⁻¹ ^ 2) ∧ f ((-z) ^ 2) * f ((-z)⁻¹ ^ 2) = f (z ^ 2) * f (z⁻¹ ^ 2)) ∧ (∀ (z : Rˣ) (q : R) (m : ℕ), let F := fun (w : Rˣ) (r : R) ↦ (1 - (w ^ 2 : Rˣ).val * r ^ m) * (1 - (w⁻¹ ^ 2 : Rˣ).val * r ^ m); F z⁻¹ q = F z q ∧ F (-z) q = F z q ∧ (1 ≤ m → F z 0 = 1) ∧ (m = 0 → F z 0 = 2 - ((z ^ 2 : Rˣ).val + (z⁻¹ ^ 2 : Rˣ).val))) ∧ (∀ (a q : R) (N : ℕ), qPoch a q 0 = 1 ∧ qPoch a q (N + 1) = qPoch a q N * (1 - a * q ^ N) ∧ (1 ≤ N → qPoch 1 q N = 0) ∧ (1 ≤ N → qPoch a 0 N = 1 - a)) := by sorry

end OMA.S_mo_284115
