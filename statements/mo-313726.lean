import Mathlib

/-!
# A p-adic analogue of analytic torsion for the determinant line of a two-term complex

Source: https://mathoverflow.net/questions/313726
Credit: @Kay0k1

The post asks for a non-archimedean analogue of the Quillen metric on determinant line bundles and
suggests that a good non-archimedean map should be contracting. What is stated here is the model
case of a complex of two lattices of the same rank with an injective map A, where the metric on the
determinant line is the lattice metric times a torsion factor. At a real place the factor is the
square root of the determinant of the Laplacian of A. At a prime p it is the number of elements of
the cokernel of A over the p-adic integers. Main computes the p-adic factor, shows that A is
contracting and is an isometry exactly if the factor is 1, shows that the factor is locally constant
in A, and proves the product formula between all primes and the real place.
-/

namespace OMA.S_mo_313726

open Matrix

/-- The torsion factor at `p`: the number of elements of the cokernel of `A`
(by convention 0 if the cokernel is infinite). -/
noncomputable def padicTorsion (p : ℕ) [Fact p.Prime] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ_[p]) :
    ℕ :=
  Nat.card ((Fin n → ℤ_[p]) ⧸ LinearMap.range A.mulVecLin)

open Classical in
/-- The torsion factor at `p` of an integer matrix, and 1 if `p` is not prime. -/
noncomputable def torsionAt (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  if h : p.Prime then
    haveI : Fact p.Prime := ⟨h⟩
    padicTorsion p (A.map (Int.cast : ℤ → ℤ_[p]))
  else 1

/-- The torsion factor at the real place: the square root of the determinant of the Laplacian. -/
noncomputable def realTorsion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℝ :=
  Real.sqrt (((A.map (Int.cast : ℤ → ℝ))ᵀ * A.map (Int.cast : ℤ → ℝ)).det)

theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ_[p]),
      -- integral maps are contracting for the lattice norm
      (∀ x : Fin n → ℤ_[p], ‖A *ᵥ x‖ ≤ ‖x‖) ∧
      (A.det ≠ 0 →
        -- the torsion factor is finite and equal to the inverse norm of the determinant
        Finite ((Fin n → ℤ_[p]) ⧸ LinearMap.range A.mulVecLin) ∧
        (padicTorsion p A : ℝ) = ‖A.det‖⁻¹ ∧
        -- it is 1 exactly if the map is an isometry
        (padicTorsion p A = 1 ↔ ∀ x : Fin n → ℤ_[p], ‖A *ᵥ x‖ = ‖x‖) ∧
        -- it is locally constant
        ∀ᶠ B in nhds A, B.det ≠ 0 ∧ padicTorsion p B = padicTorsion p A)) ∧
    -- the product formula
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.det ≠ 0 →
      (Function.mulSupport fun p : ℕ => (torsionAt p A : ℝ)).Finite ∧
        ∏ᶠ p : ℕ, (torsionAt p A : ℝ) = realTorsion A) := by
  sorry

end OMA.S_mo_313726
