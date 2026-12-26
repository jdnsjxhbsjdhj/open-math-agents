import Mathlib

namespace OMA.S_mo_133134

/-!
# Incompressible vector fields and first integrals: conservation, skew-symmetry, and shear flows

Source: https://mathoverflow.net/q/133134 (question body considers an incompressible vector field
q : Omega -> R^3 with div q = 0 and q . nu = 0 on d Omega, defines first integrals w by
q . nabla w = 0, notes that w is constant along streamlines and that shear flows admit nontrivial
first integrals, and asks about existence of nontrivial first integrals in 3D).

Formalized here are the exact PDE, calculus, algebraic, and shear-flow identities:
(1) exact conservation along streamlines: if gamma : R -> Fin 3 -> R satisfies gamma'(t) = q(gamma(t))
    and w : (Fin 3 -> R) -> R satisfies the chain rule d/dt w(gamma(t)) = q(gamma(t)) . nabla w(gamma(t))
    with q . nabla w = 0, then w(gamma(t)) = w(gamma(0)) for all t in R;
(2) exact skew-symmetry / orthogonality of the incompressible transport operator u |-> q . nabla u
    on a periodic box [0, L]^3 (or 1D model [0, L]): for C^1 periodic q, u, v with q' = 0,
    int_0^L (q u') v = -int_0^L u (q v') and int_0^L (q u') u = 0, plus the exact 3D product rule
    div(u v q) = (q . nabla u) v + u (q . nabla v) + u v (div q) reducing to
    (q . nabla u) v + u (q . nabla v) when div q = 0;
(3) exact algebra of first integrals: if q . nabla w_1 = 0 and q . nabla w_2 = 0, then
    c_1 w_1 + c_2 w_2, w_1 * w_2, and f o w_1 (for differentiable f : R -> R) are first integrals;
(4) exact nontrivial periodic first integral for every 3D shear flow q(x, y, z) = (u(y, z), 0, 0):
    q is divergence-free (d_x q_0 + d_y q_1 + d_z q_2 = 0) and w(x, y, z) = sin y is a smooth,
    2 pi-periodic, non-constant first integral (q . nabla w = 0 and w(0, pi/2, 0) != w(0, 0, 0)).

Not formalized: existence or non-existence of H^1 first integrals for general ergodic 3D cellular
or ABC-type flows on unbounded periodic domains.

Credit: @yhay81
-/

theorem main : (∀ (q : (Fin 3 → ℝ) → Fin 3 → ℝ) (w : (Fin 3 → ℝ) → ℝ) (gradW : (Fin 3 → ℝ) → Fin 3 → ℝ) (γ : ℝ → Fin 3 → ℝ), (∀ x, q x ⬝ᵥ gradW x = 0) → (∀ t, HasDerivAt (fun s => w (γ s)) (q (γ t) ⬝ᵥ gradW (γ t)) t) → ∀ t, w (γ t) = w (γ 0)) ∧ (∀ (L q : ℝ) (u u' v v' : ℝ → ℝ), 0 ≤ L → u 0 = u L → v 0 = v L → (∀ x ∈ Set.Icc 0 L, HasDerivAt u (u' x) x ∧ HasDerivAt v (v' x) x) → ContinuousOn u (Set.Icc 0 L) → ContinuousOn u' (Set.Icc 0 L) → ContinuousOn v (Set.Icc 0 L) → ContinuousOn v' (Set.Icc 0 L) → (∫ x in (0 : ℝ)..L, q * u' x * v x) = -(∫ x in (0 : ℝ)..L, u x * (q * v' x)) ∧ (∫ x in (0 : ℝ)..L, q * u' x * u x) = 0) ∧ (∀ (q gu gv : Fin 3 → ℝ) (u v divQ : ℝ), (∑ i : Fin 3, (gu i * v * q i + u * gv i * q i)) + u * v * divQ = (q ⬝ᵥ gu) * v + u * (q ⬝ᵥ gv) + u * v * divQ) ∧ (∀ (q g1 g2 : Fin 3 → ℝ) (w1 w2 c1 c2 df : ℝ), q ⬝ᵥ g1 = 0 → q ⬝ᵥ g2 = 0 → q ⬝ᵥ (c1 • g1 + c2 • g2) = 0 ∧ q ⬝ᵥ (w2 • g1 + w1 • g2) = 0 ∧ q ⬝ᵥ (df • g1) = 0) ∧ (∀ (u : ℝ → ℝ → ℝ), (∀ (x y z : ℝ), deriv (fun _ : ℝ => u y z) x + deriv (fun _ : ℝ => (0 : ℝ)) y + deriv (fun _ : ℝ => (0 : ℝ)) z = 0) ∧ (∀ (x y z : ℝ), (![u y z, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (![0, Real.cos y, 0] : Fin 3 → ℝ) = 0) ∧ Real.sin (Real.pi / 2) ≠ Real.sin 0 ∧ (∀ y : ℝ, Real.sin (y + 2 * Real.pi) = Real.sin y)) := by sorry

end OMA.S_mo_133134
