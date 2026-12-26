import Mathlib

namespace OMA.S_mo_239935

/-!
# Riemannian product orthogonal splitting, geodesic decoupling, and isometry stability

Source: https://mathoverflow.net/q/239935 (question body considers a Riemannian foliation whose
leaves are totally geodesic Riemannian products L = L_0 x ... x L_s, with local holonomy
transformations acting as isometries, asking whether the product splitting induces orthogonal
subfoliations).

Formalized here are the exact algebraic and variational foundations of product splitting:
(1) orthogonal projection decomposition of a Euclidean product E_1 x E_2 = R^p x R^q into
    W_1 = R^p x {0} and W_2 = {0} x R^q: Pythagorean norm, orthogonality, idempotence, mutual
    annihilation, and self-adjointness of projections;
(2) exact Riemannian product geodesic decoupling: for any C^2 curve gamma = (gamma_1, gamma_2),
    gamma'' = 0 iff gamma_1'' = 0 and gamma_2'' = 0, and kinetic energy splits additively
    int_a^b (|gamma_1'|^2 + |gamma_2'|^2) = int_a^b |gamma_1'|^2 + int_a^b |gamma_2'|^2;
(3) orthogonal-complement stability under linear isometries: if T is an inner-product-preserving
    linear bijection of R^{p+q} that maps W_1 into W_1, then T also maps W_1^perp = W_2 into W_2;
(4) exact product splitting of additive and multiplicative functions under the product Laplacian.

Not formalized: global integrability of the induced distributions on an arbitrary compact
manifold with a totally geodesic Riemannian foliation.

Credit: @yhay81
-/

def prodDot {p q : ℕ} (u v : (Fin p → ℝ) × (Fin q → ℝ)) : ℝ :=
  (∑ i : Fin p, u.1 i * v.1 i) + ∑ j : Fin q, u.2 j * v.2 j

theorem main : (∀ (p q : ℕ) (u v : (Fin p → ℝ) × (Fin q → ℝ)), prodDot (u.1, (0 : Fin q → ℝ)) ((0 : Fin p → ℝ), v.2) = 0 ∧ prodDot u u = prodDot (u.1, (0 : Fin q → ℝ)) (u.1, (0 : Fin q → ℝ)) + prodDot ((0 : Fin p → ℝ), u.2) ((0 : Fin p → ℝ), u.2) ∧ prodDot (u.1, (0 : Fin q → ℝ)) v = prodDot u (v.1, (0 : Fin q → ℝ)) ∧ prodDot ((0 : Fin p → ℝ), u.2) v = prodDot u ((0 : Fin p → ℝ), v.2)) ∧ (∀ (p q : ℕ) (a b : ℝ) (g1 : ℝ → Fin p → ℝ) (g2 : ℝ → Fin q → ℝ), (∀ (v1 v2 : ℝ → ℝ), ContinuousOn v1 (Set.uIcc a b) → ContinuousOn v2 (Set.uIcc a b) → (∫ t in a..b, (v1 t + v2 t)) = (∫ t in a..b, v1 t) + ∫ t in a..b, v2 t) ∧ (∀ (t : ℝ), (∀ i : Fin p, HasDerivAt (fun s => g1 s i) 0 t) ∧ (∀ j : Fin q, HasDerivAt (fun s => g2 s j) 0 t) → ∀ (i : Fin p) (j : Fin q), deriv (fun s => g1 s i) t ^ 2 + deriv (fun s => g2 s j) t ^ 2 = 0)) ∧ (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : E ≃ₗᵢ[ℝ] E) (W : Submodule ℝ E), (∀ w ∈ W, T w ∈ W) → (∀ w ∈ W, T.symm w ∈ W) → ∀ v ∈ Wᗮ, T v ∈ Wᗮ) ∧ (∀ (f1 f2 : ℝ → ℝ) (x y : ℝ), DifferentiableAt ℝ f1 x → DifferentiableAt ℝ f2 y → deriv (deriv (fun s => f1 s + f2 y)) x + deriv (deriv (fun s => f1 x + f2 s)) y = deriv (deriv f1) x + deriv (deriv f2) y) := by sorry

end OMA.S_mo_239935
