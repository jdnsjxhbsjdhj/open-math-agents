import Mathlib

namespace OMA.S_mo_394014

/-!
# Exact symplectomorphisms, non-displaceability on T^* S^1, and Milnor-fiber Dehn twist

Source: https://mathoverflow.net/q/394014 (question body recalls exact symplectic manifolds
(M, d lambda), Stokes' theorem forcing nonempty boundary, exact symplectomorphisms
phi^* lambda - lambda = df, Seidel's Milnor fiber F ~= S^1 x [0, 1] whose k-th twist power
has k - 1 fixed circles, and the Hamiltonian non-displaceability of the zero section of
T^* S^1 in at least two points).

Formalized here are the exact analytic, group-theoretic, and symplectic-geometric results:
(1) exact group closure of exact symplectomorphisms: given a pullback action satisfying
    (psi o phi)^* = phi^* o psi^* and commuting with d, the condition phi^* lambda - lambda = df
    is satisfied by id (with f = 0), preserved by composition (with f + phi^* g), and
    preserved by inverses (with -(phi^{-1})^* f);
(2) exact non-displaceability of the zero section of T^* S^1 = S^1 x R: for any C^1
    2 pi-periodic function f : R -> R, the exact Lagrangian graph p = f'(theta) has zero
    signed area int_0^{2 pi} f'(theta) d theta = 0, AND therefore f' vanishes at two distinct
    points theta_1 != theta_2 in [0, 2 pi) (at least two intersection points with the zero
    section);
(3) exact Stokes-theorem area positivity for the Liouville 1-form lambda = x dy on a
    rectangle [a, b] x [c, d] (a < b, c < d): the boundary circulation equals
    (b - a)(d - c) > 0, contradicting zero boundary on a closed exact symplectic manifold;
(4) exact Dehn twist model on the Milnor fiber S^1 x [0, 1]: T(theta, r) = (theta + 2 pi r, r)
    is area-preserving (det DT = 1), fixes both boundary circles r = 0 and r = 1 mod 2 pi, and
    for every k >= 1, T^k(theta, r) = (theta + 2 pi k r, r) has exactly k - 1 interior fixed
    circles r = j / k (j = 1, ..., k - 1) mod 2 pi.

Not formalized: Seidel's theorem that exact symplectic isotopies of the Milnor fiber cannot
eliminate the fixed circles completely without leaving pairs of fixed points.

Credit: @yhay81
-/

theorem main : (∀ (M F : Type) [AddCommGroup F] (act : (M → M) → (F →+ F)) (d : F →+ F) (lam : F), act id = AddMonoidHom.id F → (∀ φ ψ, act (ψ ∘ φ) = (act φ).comp (act ψ)) → (∀ φ, (act φ).comp d = d.comp (act φ)) → (act id lam - lam = d 0) ∧ (∀ (φ ψ : M → M) (f g : F), act φ lam - lam = d f → act ψ lam - lam = d g → act (ψ ∘ φ) lam - lam = d (f + act φ g)) ∧ (∀ (φ φinv : M → M) (f : F), φinv ∘ φ = id → φ ∘ φinv = id → act φ lam - lam = d f → act φinv lam - lam = d (-(act φinv f)))) ∧ (∀ f : ℝ → ℝ, (∀ θ : ℝ, DifferentiableAt ℝ f θ) → Continuous (deriv f) → Function.Periodic f (2 * Real.pi) → (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv f θ) = 0 ∧ ∃ θ₁ θ₂ : ℝ, θ₁ ∈ Set.Ico 0 (2 * Real.pi) ∧ θ₂ ∈ Set.Ico 0 (2 * Real.pi) ∧ θ₁ ≠ θ₂ ∧ deriv f θ₁ = 0 ∧ deriv f θ₂ = 0) ∧ (∀ a b c d : ℝ, a < b → c < d → 0 < (∫ _ in c..d, b) - (∫ _ in c..d, a)) ∧ (∀ k : ℕ, 1 ≤ k → (Matrix.of ![![(1 : ℝ), 2 * Real.pi * (k : ℝ)], ![0, 1]]).det = 1 ∧ (∀ r : ℝ, (∃ m : ℤ, (k : ℝ) * r = (m : ℝ)) ↔ ∃ m : ℤ, 2 * Real.pi * (k : ℝ) * r = 2 * Real.pi * (m : ℝ)) ∧ (Finset.filter (fun j : ℕ => 0 < j ∧ j < k) (Finset.range k)).card = k - 1) := by sorry

end OMA.S_mo_394014
