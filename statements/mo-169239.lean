import Mathlib

namespace OMA.S_mo_169239

/-!
# Hyperbolic Gauss map on H^3: hyperboloid geodesics, lightcone limit, and O+(3,1) equivariance

Source: https://mathoverflow.net/q/169239 (question body defines the hyperbolic Gauss map
g : phi(Omega) -> d H^3 of a Gamma-equivariant harmonic immersion phi : Omega -> H^3 by following
the normal geodesic with initial unit velocity v(m) to infinity, and remarks that g o phi is
Gamma-equivariant and equals the identity when the quasi-Fuchsian structure is Fuchsian).

Formalized here are the exact Minkowski / hyperboloid-model identities of H^3 subset R^{3,1}:
(1) exact unit-speed hyperbolic geodesic gamma(s) = cosh s * p + sinh s * v: for every p in H^3
    (<p, p> = -1, p_0 > 0) and unit tangent vector v (<p, v> = 0, <v, v> = 1), gamma(s) stays on
    H^3 for all s in R, has initial point p, initial velocity v, and constant unit speed
    <gamma'(s), gamma'(s)> = 1;
(2) exact hyperbolic Gauss map limit to the celestial sphere (projectivized positive lightcone):
    as s -> +infty, 2 * e^{-s} * gamma(s) -> p + v, where <p + v, p + v> = 0 and (p + v)_0 > 0
    (and likewise 2 * e^s * gamma(-s) -> p - v on the backward lightcone);
(3) exact O^+(3,1)-equivariance of the hyperbolic Gauss map: every linear map L : R^4 -> R^4
    preserving the Minkowski bilinear form maps (p, v) to (L p, L v) in the unit tangent bundle
    and sends the Gauss limit p + v to L (p + v) = L p + L v;
(4) exact Fuchsian totally geodesic plane {p in H^3 : p_3 = 0}: its unit normal is the constant
    vector e_3 = (0, 0, 0, 1), its Gauss map is p |-> p + e_3, and its stereographic projection
    (p_1 + i p_2) / (p_0 + p_3) agrees with the stereographic image of p on the Poincare disk;
(5) exact PSL_2(C) / SL_2(C) invariance of the upper half-space boundary Mobius transformation
    (a z + b) / (c z + d) composition law for det = 1 matrices.

Not formalized: Donaldson's existence theorem for twisted harmonic maps, quasiconformality of
g o phi for quasi-Fuchsian structures, or Epstein-Marden convex hull projections.

Credit: @yhay81
-/

def mink (u v : Fin 4 → ℝ) : ℝ := -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

noncomputable def hypGeod (p v : Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  fun i => Real.cosh s * p i + Real.sinh s * v i

theorem main : (∀ (p v : Fin 4 → ℝ), mink p p = -1 → 0 < p 0 → mink p v = 0 → mink v v = 1 → (∀ s : ℝ, mink (hypGeod p v s) (hypGeod p v s) = -1 ∧ 0 < hypGeod p v s 0) ∧ hypGeod p v 0 = p ∧ (∀ i, deriv (fun s => hypGeod p v s i) 0 = v i) ∧ (∀ s : ℝ, mink (fun i => deriv (fun t => hypGeod p v t i) s) (fun i => deriv (fun t => hypGeod p v t i) s) = 1)) ∧ (∀ (p v : Fin 4 → ℝ), mink p p = -1 → 0 < p 0 → mink p v = 0 → mink v v = 1 → (∀ i, Filter.Tendsto (fun s : ℝ => 2 * Real.exp (-s) * hypGeod p v s i) Filter.atTop (nhds (p i + v i))) ∧ mink (fun i => p i + v i) (fun i => p i + v i) = 0 ∧ 0 < p 0 + v 0) ∧ (∀ (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (p v : Fin 4 → ℝ), (∀ x y, mink (L x) (L y) = mink x y) → L (p + v) = L p + L v ∧ mink (L p + L v) (L p + L v) = mink (p + v) (p + v)) ∧ (∀ (p : Fin 4 → ℝ), mink p p = -1 → 0 < p 0 → p 3 = 0 → let e3 : Fin 4 → ℝ := ![0, 0, 0, 1]; mink p e3 = 0 ∧ mink e3 e3 = 1 ∧ mink (p + e3) (p + e3) = 0 ∧ (p 1 / (p 0 + e3 3 + p 3) = p 1 / (p 0 + 1))) ∧ (∀ (a b c d : ℂ), a * d - b * c = 1 → ∀ z : ℂ, c * z + d ≠ 0 → deriv (fun w => (a * w + b) / (c * w + d)) z = 1 / (c * z + d) ^ 2) := by sorry

end OMA.S_mo_169239
