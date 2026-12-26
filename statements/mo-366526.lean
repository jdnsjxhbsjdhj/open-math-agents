import Mathlib

/-!
# Cartan matrix of a highest weight block from BGG reciprocity

Source: https://mathoverflow.net/questions/366526
Credit: @Kay0k1

The post asks about software and literature for quivers and relations of blocks of category O.
Main proves only the numerical shadow of such a quiver algebra: if D is the unitriangular
decomposition matrix of Verma modules, the Cartan matrix C = D^T D given by BGG reciprocity is
symmetric, has determinant 1 and is positive definite over the integers.
Scope: pure integer linear algebra; no category O, no quiver, no relations, and none of the three
questions (implementation, coefficients 0 and plus-minus 1, types B3 and C3) is answered.
Weak fit, flagged for coordinator hold.
-/

namespace OMA.S_mo_366526

open Matrix

theorem main :
    ∀ (n : ℕ) (D : Matrix (Fin n) (Fin n) ℤ),
      (∀ i j, j < i → D i j = 0) → (∀ i, D i i = 1) →
      (Dᵀ * D)ᵀ = Dᵀ * D ∧ (Dᵀ * D).det = 1 ∧
      ∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ ((Dᵀ * D) *ᵥ v) := by
  sorry

end OMA.S_mo_366526
