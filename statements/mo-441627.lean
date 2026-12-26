import Mathlib

namespace OMA.S_mo_441627

/-!
# Nearly incompressible vector fields: weighted transport energy uniqueness and characteristic failure

Source: https://mathoverflow.net/q/441627 (question body recalls the Bressan conjecture:
for a nearly incompressible vector field X with alpha >= 1 and div(alpha X) = 0, weak L^infty
solutions of X u = 0 with u|_Sigma = 0 on a non-characteristic hypersurface Sigma vanish near
Sigma).

Formalized here are the exact smooth/1D transport energy identities and the sharp
non-characteristic contrast:
(1) exact weighted energy conservation for smooth solutions: whenever div(alpha X) = 0 and
    X u = 0, the weighted energy flux satisfies div(alpha u^2 X) = 0 identically;
(2) exact 1D uniqueness for nearly incompressible transport: on [a, b], if alpha >= 1,
    (alpha X)' = 0, X u' = 0, X(a) != 0, and u(a) = 0, then u(x) = 0 identically on [a, b];
(3) exact non-characteristic boundary coercivity: if alpha >= 1 and X . nu >= c0 > 0, then
    alpha * (X . nu) >= c0 > 0 (and if alpha <= M and |X| <= L then alpha * |X| <= M * L);
(4) exact failure of uniqueness on a characteristic hypersurface: the divergence-free 2D
    vector field X(x, y) = (x, -y) (alpha = 1, div X = 0) is tangent to Sigma = {x = 0}, and
    u(x, y) = x y satisfies X u = 0 and u|_{x = 0} = 0 while u(1, 1) = 1 != 0.

Not formalized: weak L^infty uniqueness for BV vector fields (the Bressan conjecture itself).

Credit: @yhay81
-/

theorem main : (∀ (α X u divAX Xu : ℝ), divAX = 0 → Xu = 0 → u ^ 2 * divAX + 2 * α * u * Xu = 0) ∧ (∀ (a b : ℝ) (α X u : ℝ → ℝ), a ≤ b → (∀ x ∈ Set.Icc a b, 1 ≤ α x) → (∀ x ∈ Set.Icc a b, X x ≠ 0) → (∀ x ∈ Set.Icc a b, HasDerivAt (fun s => α s * X s) 0 x) → (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ u x ∧ X x * deriv u x = 0) → u a = 0 → ∀ x ∈ Set.Icc a b, u x = 0) ∧ (∀ (α Xnu c0 M L : ℝ), 1 ≤ α → 0 ≤ c0 → c0 ≤ Xnu → α ≤ M → |Xnu| ≤ L → c0 ≤ α * Xnu ∧ α * |Xnu| ≤ M * L) ∧ (let X1 : ℝ → ℝ → ℝ := fun x _ => x; let X2 : ℝ → ℝ → ℝ := fun _ y => -y; let u : ℝ → ℝ → ℝ := fun x y => x * y; ∀ x y : ℝ, deriv (fun s => X1 s y) x + deriv (fun t => X2 x t) y = 0 ∧ X1 x y * deriv (fun s => u s y) x + X2 x y * deriv (fun t => u x t) y = 0 ∧ X1 0 y = 0 ∧ u 0 y = 0 ∧ u 1 1 = 1) := by sorry

end OMA.S_mo_441627
