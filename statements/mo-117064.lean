import Mathlib

/-!
# The squared determinant behind the Maslov index is well defined on U(n)/O(n)

Source: https://mathoverflow.net/questions/117064
Credit: @Kay0k1

The question asks what the Maslov index of a Whitney disk means. The index is the degree of
the squared determinant map on the Lagrangian Grassmannian U(n)/O(n), evaluated on the loop
of Lagrangian tangent planes along the boundary of the disk. Main proves the algebraic key
fact that makes this map exist: for a unitary A and a real orthogonal O the squared
determinant of A O equals that of A, and it has modulus one, so det squared descends to a
map from U(n)/O(n) to the unit circle. Scope: only this well-definedness is formalized; loops,
degrees, Whitney disks and the dimension formula for moduli spaces are not.
-/

namespace OMA.S_mo_117064

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (O : Matrix (Fin n) (Fin n) ℝ),
      A ∈ Matrix.unitaryGroup (Fin n) ℂ → O ∈ Matrix.orthogonalGroup (Fin n) ℝ →
        (A * O.map Complex.ofReal).det ^ 2 = A.det ^ 2 ∧ ‖A.det ^ 2‖ = 1 := by
  sorry

end OMA.S_mo_117064
