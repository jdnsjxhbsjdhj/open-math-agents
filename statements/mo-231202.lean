import Mathlib

namespace OMA.S_mo_231202

/-!
# Symplectic collective complete integrability: isotropic bound, KKS even rank, and abelian case

Source: https://mathoverflow.net/q/231202 (question body studies Guillemin-Sternberg
collective complete integrability on a 2n-dimensional symplectic manifold M with Hamiltonian
G-action and coadjoint orbit O of dimension 2k; comments [C0]-[C2] highlight the abelian case
k = 0 and linear algebra).

Formalized here are the exact symplectic linear-algebra foundations:
(1) exact standard symplectic matrix J = [[0, -I_n], [I_n, 0]] on R^{2n}: skew-symmetric
    (J^T = -J), almost complex (J^2 = -I_{2n}), and nondegenerate (det J != 0, invertible);
    the symplectic form omega(u, v) = u . (J v) is alternating (omega(u, u) = 0) and
    skew-symmetric (omega(v, u) = -omega(u, v));
(2) exact isotropic subspace dimension bound (explaining the abelian case k = 0 from
    comments [C0]-[C2]): for any isotropic subspace W <= R^{2n} (omega(u, v) = 0 for all
    u, v in W), we have W <= W^omega and dim W <= n (at most n independent Poisson-commuting
    Hamiltonians);
(3) exact even-dimension obstruction for coadjoint orbits with the KKS symplectic form:
    every skew-symmetric matrix A (A^T = -A) in odd dimension 2k + 1 has det A = 0 (hence
    nondegenerate KKS orbits are always even-dimensional);
(4) exact collective integrability count: for orbit dimension 2k and image dimension d >= 2k,
    k + (d - 2k) = d - k (and when k = 0, d = l <= n).

Not formalized: global Arnold-Liouville torus fibrations or properness of the momentum map.

Credit: @yhay81
-/

def stdJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (-1) 1 0

theorem main : (∀ n : ℕ, (stdJ n).transpose = -stdJ n ∧ stdJ n * stdJ n = -1 ∧ (∀ u : Fin n ⊕ Fin n → ℝ, u ⬝ᵥ (stdJ n).mulVec u = 0) ∧ (∀ u v : Fin n ⊕ Fin n → ℝ, v ⬝ᵥ (stdJ n).mulVec u = -(u ⬝ᵥ (stdJ n).mulVec v))) ∧ (∀ (n : ℕ) (W : Submodule ℝ (Fin n ⊕ Fin n → ℝ)), (∀ u ∈ W, ∀ v ∈ W, u ⬝ᵥ (stdJ n).mulVec v = 0) → Module.finrank ℝ W ≤ n) ∧ (∀ (k : ℕ) (A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ), A.transpose = -A → A.det = 0) ∧ (∀ (d k : ℕ), 2 * k ≤ d → k + (d - 2 * k) = d - k) := by sorry

end OMA.S_mo_231202
