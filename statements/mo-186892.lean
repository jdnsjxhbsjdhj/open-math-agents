import Mathlib

namespace OMA.S_mo_186892

/-!
# Quasi-homogeneous singularities: weighted Euler identity and Hodge filtration weights

Source: https://mathoverflow.net/q/186892 (question body recalls the mixed Hodge structure on the
vanishing cohomology of an isolated hypersurface singularity f : (C^n, 0) -> (C, 0), specializing
to quasi-homogeneous polynomials f(t^{d_1} z_1, ..., t^{d_n} z_n) = t^D f(z_1, ..., z_n) with
normalized weights nu_i = d_i / D and geometric sections [z_1^{k_1} ... z_n^{k_n} dz / df]|_{V_t}).

Formalized here are the exact analytic and algebraic identities:
(1) weighted Euler identity for ANY differentiable function f : (Fin n -> R) -> R satisfying
    f(t^{d_1} z_1, ..., t^{d_n} z_n) = t^D f(z_1, ..., z_n) for all t > 0:
    sum_{i=0}^{n-1} d_i * z_i * (fderiv R f z (Pi.single i 1)) = D * f z;
(2) exact scaling weight of the residue form z^k dz_1 ^ ... ^ dz_n / df:
    w(k) = sum_i nu_i * (k_i + 1) = (sum_i d_i * (k_i + 1)) / D, positive when d_i > 0, D > 0,
    with exact monomial-multiplication additivity w(k + m) = w(k) + sum_i nu_i * m_i and exact
    homogeneity of the residue scaling exponent sum_i d_i * (k_i + 1) - D = D * (w(k) - 1);
(3) Brieskorn-Pham specialization d_i = L / a_i, D = L (a_i | L, a_i > 0, L > 0):
    nu_i = 1 / a_i and w(k) = sum_i (k_i + 1) / a_i, plus exact A_m example
    f(z_0, z_1) = z_0^{m+1} + z_1^2 with d_0 = 2, d_1 = m + 1, D = 2 * (m + 1)!

Not formalized: Steenbrink's mixed Hodge structure theorem placing the geometric section in F^p.

Credit: @yhay81
-/

noncomputable def resWeight {n : ℕ} (d : Fin n → ℕ) (D : ℕ) (k : Fin n → ℕ) : ℝ :=
  ∑ i : Fin n, ((d i : ℝ) / (D : ℝ)) * ((k i : ℝ) + 1)

theorem main : (∀ (n : ℕ) (d : Fin n → ℕ) (D : ℕ) (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ), DifferentiableAt ℝ f z → (∀ t : ℝ, 0 < t → f (fun i => t ^ d i * z i) = t ^ D * f z) → ∑ i : Fin n, (d i : ℝ) * z i * (fderiv ℝ f z (Pi.single i 1)) = (D : ℝ) * f z) ∧ (∀ (n : ℕ) (d : Fin n → ℕ) (D : ℕ) (k m : Fin n → ℕ), 0 < D → resWeight d D k = (∑ i : Fin n, (d i : ℝ) * ((k i : ℝ) + 1)) / (D : ℝ) ∧ resWeight d D (k + m) = resWeight d D k + ∑ i : Fin n, ((d i : ℝ) / (D : ℝ)) * (m i : ℝ) ∧ (∑ i : Fin n, (d i : ℝ) * ((k i : ℝ) + 1)) - (D : ℝ) = (D : ℝ) * (resWeight d D k - 1) ∧ ((∀ i, 0 < d i) → 0 < n → 0 < resWeight d D k)) ∧ (∀ (n : ℕ) (a : Fin n → ℕ) (L : ℕ) (k : Fin n → ℕ), 0 < L → (∀ i, 0 < a i ∧ a i ∣ L) → resWeight (fun i => L / a i) L k = ∑ i : Fin n, ((k i : ℝ) + 1) / (a i : ℝ)) ∧ (∀ (m : ℕ) (t z0 z1 : ℝ), (t ^ 2 * z0) ^ (m + 1) + (t ^ (m + 1) * z1) ^ 2 = t ^ (2 * (m + 1)) * (z0 ^ (m + 1) + z1 ^ 2)) := by sorry

end OMA.S_mo_186892
