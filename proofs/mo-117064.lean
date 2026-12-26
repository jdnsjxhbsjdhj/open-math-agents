import OMAStatements.S_mo_117064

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

open OMA.S_mo_117064

theorem OMA.solution : type_of% @OMA.S_mo_117064.main := by
  intro n A O hA hO
  have hO2 : O.det ^ 2 = 1 := by
    have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp hO)
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, star_trivial,
      Matrix.det_one] at h
    rw [sq]
    exact h
  have hmap : (O.map Complex.ofReal).det = ((O.det : ℝ) : ℂ) := by
    have h := RingHom.map_det Complex.ofRealHom O
    rw [RingHom.mapMatrix_apply] at h
    exact h.symm
  have hA1 : A.det * star A.det = 1 := by
    have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp hA)
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      Matrix.det_one] at h
    exact h
  constructor
  · rw [Matrix.det_mul, hmap, mul_pow, ← Complex.ofReal_pow, hO2]
    simp
  · have h1 : ((Complex.normSq A.det : ℝ) : ℂ) = 1 := by
      rw [← Complex.mul_conj]
      exact hA1
    have h2 : Complex.normSq A.det = 1 := by exact_mod_cast h1
    rw [norm_pow, Complex.sq_norm, h2]
