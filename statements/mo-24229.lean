import Mathlib

namespace OMA.S_mo_24229

/-!
# Loop space energy functional: Cauchy-Schwarz, first variation, and bounded differentiability

Source: https://mathoverflow.net/q/24229 (question body defines the energy functional
E(gamma) = int_{S^1} ||gamma'(t)||^2 dt on piecewise smooth loops, the supremum norm
||d gamma||_infty = sup ||d gamma(t)||, and bounded differentiable maps F : Lambda M -> Lambda N
with E(F(gamma)) <= C_F E(gamma) and ||F_*(d gamma)||_infty <= C_F ||d gamma||_infty).

Formalized here are the exact analytic and functorial properties of E(gamma) and bounded
differentiability on loops [0, 1] -> R^n:
(1) exact energy-length Cauchy-Schwarz inequality: (int_0^1 sqrt(sum_i v_i(t)^2) dt)^2 <=
    int_0^1 (sum_i v_i(t)^2) dt for continuous velocity curves v : R -> Fin n -> R;
(2) exact first variation formula for E(gamma + s V) at s = 0:
    d/ds|_{s=0} int_0^1 (sum_i (g_i(t) + s w_i(t))^2) dt = 2 * int_0^1 (g(t) . w(t)) dt;
(3) exact integration by parts for closed C^2 loops (gamma'(0) = gamma'(1), V(0) = V(1)):
    2 * int_0^1 (gamma'(t) . V'(t)) dt = -2 * int_0^1 (gamma''(t) . V(t)) dt (so critical loops
    of E satisfy the closed geodesic equation gamma'' = 0);
(4) exact pointwise energy monotonicity for C-Lipschitz maps: if ||w(t)||^2 <= C^2 ||v(t)||^2
    for all t in [0, 1], then E(w) <= C^2 E(v);
(5) exact submultiplicativity of bounded differentiability constants under composition: if F has
    constant C_F >= 0 and G has constant C_G >= 0 on energy and sup-norm, then G o F has constant
    C_G * C_F.

Not formalized: Frechet / Hilbert manifold structure on H^1(S^1, M) or piecewise-smooth
finite-dimensional broken-geodesic approximations of general closed Riemannian manifolds.

Credit: @yhay81
-/

universe u v w

theorem main : (∀ (n : ℕ) (v : ℝ → Fin n → ℝ), ContinuousOn v (Set.Icc 0 1) → (∫ t in (0 : ℝ)..1, Real.sqrt (v t ⬝ᵥ v t)) ^ 2 ≤ ∫ t in (0 : ℝ)..1, v t ⬝ᵥ v t) ∧ (∀ (n : ℕ) (g w : ℝ → Fin n → ℝ), ContinuousOn g (Set.Icc 0 1) → ContinuousOn w (Set.Icc 0 1) → HasDerivAt (fun s : ℝ => ∫ t in (0 : ℝ)..1, (g t + s • w t) ⬝ᵥ (g t + s • w t)) (2 * ∫ t in (0 : ℝ)..1, g t ⬝ᵥ w t) 0) ∧ (∀ (n : ℕ) (γ' γ'' V V' : ℝ → Fin n → ℝ), (∀ i, γ' 0 i = γ' 1 i ∧ V 0 i = V 1 i) → (∀ i t, t ∈ Set.Icc (0 : ℝ) 1 → HasDerivAt (fun s => γ' s i) (γ'' t i) t ∧ HasDerivAt (fun s => V s i) (V' t i) t) → ContinuousOn γ' (Set.Icc 0 1) → ContinuousOn γ'' (Set.Icc 0 1) → ContinuousOn V (Set.Icc 0 1) → ContinuousOn V' (Set.Icc 0 1) → 2 * ∫ t in (0 : ℝ)..1, γ' t ⬝ᵥ V' t = -2 * ∫ t in (0 : ℝ)..1, γ'' t ⬝ᵥ V t) ∧ (∀ (n : ℕ) (C : ℝ) (v w : ℝ → Fin n → ℝ), ContinuousOn v (Set.Icc 0 1) → ContinuousOn w (Set.Icc 0 1) → (∀ t ∈ Set.Icc (0 : ℝ) 1, w t ⬝ᵥ w t ≤ C ^ 2 * (v t ⬝ᵥ v t)) → ∫ t in (0 : ℝ)..1, w t ⬝ᵥ w t ≤ C ^ 2 * ∫ t in (0 : ℝ)..1, v t ⬝ᵥ v t) ∧ (∀ (X : Type u) (Y : Type v) (Z : Type w) (EX : X → ℝ) (EY : Y → ℝ) (EZ : Z → ℝ) (F : X → Y) (G : Y → Z) (CF CG : ℝ), 0 ≤ CG → (∀ x, 0 ≤ EX x) → (∀ y, 0 ≤ EY y) → (∀ x, EY (F x) ≤ CF * EX x) → (∀ y, EZ (G y) ≤ CG * EY y) → ∀ x, EZ (G (F x)) ≤ (CG * CF) * EX x) := by sorry

end OMA.S_mo_24229
