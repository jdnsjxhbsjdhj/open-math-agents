import Mathlib

namespace OMA.S_mo_214488

/-!
# Hyperbolic plane Möbius action, loxodromic axis invariance, and incompressibility criterion

Source: https://mathoverflow.net/q/214488 (question body considers a hyperbolic 3-manifold
M = Gamma_0 \ H^3 and an immersed negatively curved surface Sigma = Gamma \ Sigma_tilde with
Gamma <= Gamma_0 <= PSL(2, C); comment [C0] states that the lift Sigma_tilde -> H^3 is an
embedding iff Sigma is incompressible in M).

Formalized here are the exact algebraic and hyperbolic-geometry foundations of this setting:
(1) SL(2, R) Möbius action preserves the upper half-plane H^2 = {z in C : Im z > 0} with the exact
    transformation law Im((a z + b) / (c z + d)) = Im(z) / |c z + d|^2 > 0 (and preserves the
    Poincaré metric element |dw| / Im(w) = |dz| / Im(z));
(2) hyperbolic dilations z |-> lam^2 z (lam > 0) preserve the vertical geodesic axis i R_{>0} and
    preserve its exact hyperbolic distance d_H(i a, i b) = |log(b / a)|; moreover, every nontrivial
    dilation (lam != 1) generates a free cyclic action on i R_{>0} (lam^(2 n) z = z iff n = 0);
(3) algebraic incompressibility / deck-lift injectivity equivalence: for any group homomorphism
    phi : G ->* H (representing pi_1(Sigma) -> pi_1(M)), phi is injective iff ker(phi) = {1}, and
    when phi is injective, any quotient map Sigma_tilde -> Sigma_tilde / G lifts to a G-equivariant
    embedding on orbits (if phi(g1) x0 = phi(g2) x0 under a free action of H, then g1 = g2).

Not formalized: topological equivalence between pi_1-injectivity and embeddedness of universal
covers of immersed negatively curved surfaces in H^3 (comment [C0]).

Credit: @yhay81
-/

noncomputable def mobiusR (a b c d : ℝ) (z : ℂ) : ℂ := ((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))

theorem main : (∀ (a b c d : ℝ) (z : ℂ), a * d - b * c = 1 → 0 < z.im → (c : ℂ) * z + (d : ℂ) ≠ 0 ∧ (mobiusR a b c d z).im = z.im / Complex.normSq ((c : ℂ) * z + (d : ℂ)) ∧ 0 < (mobiusR a b c d z).im ∧ HasDerivAt (mobiusR a b c d) (((c : ℂ) * z + (d : ℂ)) ^ 2)⁻¹ z ∧ ‖(((c : ℂ) * z + (d : ℂ)) ^ 2)⁻¹‖ / (mobiusR a b c d z).im = 1 / z.im) ∧ (∀ (lam a b : ℝ), 0 < lam → 0 < a → 0 < b → |Real.log ((lam ^ 2 * b) / (lam ^ 2 * a))| = |Real.log (b / a)| ∧ (lam ≠ 1 → ∀ (n : ℤ) (y : ℝ), 0 < y → ((lam ^ 2) ^ n * y = y ↔ n = 0))) ∧ (∀ (G H X : Type) [Group G] [Group H] [MulAction H X] (φ : G →* H) (x0 : X), (Function.Injective φ ↔ ∀ g : G, φ g = 1 → g = 1) ∧ ((∀ h : H, h • x0 = x0 → h = 1) → Function.Injective φ → Function.Injective (fun g : G => φ g • x0))) := by sorry

end OMA.S_mo_214488
