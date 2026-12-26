import Mathlib

namespace OMA.S_mo_445375

/-!
# Jet-bundle symmetry prolongation, symmetry subgroup closure, and nonholonomic contact obstruction

Source: https://mathoverflow.net/q/445375 (question body discusses internal symmetries of a
k-th order partial differential relation R subset J^k E subject to nonholonomic constraints,
following Anderson-Kamran-Olver).

Formalized here are the exact algebraic and differential-geometric foundations:
(1) internal symmetry stabilizer subgroup: for any group G acting on a jet space J and any
    solution locus S subset J, the set {g in G | forall s in S, g . s in S and g^{-1} . s in S}
    is a subgroup of G;
(2) exact 2nd-order prolongation of affine scaling symmetries u_tilde(x) = c u((x - b) / a)
    (a != 0): u_tilde'(x) = (c / a) u'((x - b) / a), u_tilde''(x) = (c / a^2) u''((x - b) / a),
    and invariance of the differential invariant u u'' / (u')^2 (and of u'' + lam u = 0 when a^2 = 1);
(3) exact nonholonomic contact constraint dz - y dx = 0 preservation: horizontal curves
    z'(t) = y(t) x'(t) are preserved by Heisenberg left translations
    (x, y, z) |-> (x + a, y + b, z + c + b x) and anisotropic dilations
    (x, y, z) |-> (lam x, lam y, lam^2 z);
(4) Frobenius non-integrability obstruction for the contact plane field
    X = d_x + y d_z, Y = d_y on R^3: [X, Y] = (0, 0, -1), and det [X, Y, [X, Y]] = -1 != 0.

Not formalized: general Cartan-Kuranishi theory of nonholonomic jet bundles J^k_nh E or the
classification of internal symmetries of arbitrary PDE relations.

Credit: @yhay81
-/

def heisX (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![1, 0, p 1]
def heisY (_p : Fin 3 → ℝ) : Fin 3 → ℝ := ![0, 1, 0]

theorem main : (∀ (G J : Type) [Group G] [MulAction G J] (S : Set J), ∃ H : Subgroup G, ∀ g : G, g ∈ H ↔ (∀ s ∈ S, g • s ∈ S) ∧ (∀ s ∈ S, g⁻¹ • s ∈ S)) ∧ (∀ (u : ℝ → ℝ) (a b c x : ℝ), a ≠ 0 → (∀ᶠ t in nhds ((x - b) / a), DifferentiableAt ℝ u t) → DifferentiableAt ℝ (deriv u) ((x - b) / a) → let ut := fun s : ℝ => c * u ((s - b) / a); deriv ut x = (c / a) * deriv u ((x - b) / a) ∧ deriv (deriv ut) x = (c / a ^ 2) * deriv (deriv u) ((x - b) / a) ∧ (c ≠ 0 → deriv u ((x - b) / a) ≠ 0 → ut x * deriv (deriv ut) x / (deriv ut x) ^ 2 = u ((x - b) / a) * deriv (deriv u) ((x - b) / a) / (deriv u ((x - b) / a)) ^ 2)) ∧ (∀ (x y z : ℝ → ℝ) (t a b c lam : ℝ), DifferentiableAt ℝ x t → DifferentiableAt ℝ y t → DifferentiableAt ℝ z t → deriv z t = y t * deriv x t → deriv (fun s => z s + c + b * x s) t = (y t + b) * deriv (fun s => x s + a) t ∧ deriv (fun s => lam ^ 2 * z s) t = (lam * y t) * deriv (fun s => lam * x s) t) ∧ (∀ (p : Fin 3 → ℝ), (fun j : Fin 3 => deriv (fun s : ℝ => heisY (p + s • heisX p) j) 0 - deriv (fun s : ℝ => heisX (p + s • heisY p) j) 0) = ![0, 0, -1] ∧ (Matrix.of ![heisX p, heisY p, ![0, 0, -1]]).det = -1) := by sorry

end OMA.S_mo_445375
