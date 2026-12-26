import Mathlib

namespace OMA.S_mo_189082

/- Field independence of the principal three dimensional subalgebra, in the smallest case beyond rank one: over every field of characteristic zero the explicit matrices E, F, H in 3 by 3 matrices satisfy the sl2 commutation relations and E is a regular nilpotent (its square is nonzero, its cube vanishes), so the irreducible embedding of sl2 into sl3 exists uniformly, with no use of the complex numbers. Uniqueness up to conjugacy, general simple groups, and the Higgs bundle side of the question are not treated. -/

def E (K : Type) [Field K] : Matrix (Fin 3) (Fin 3) K := !![0, 2, 0; 0, 0, 2; 0, 0, 0]

def F (K : Type) [Field K] : Matrix (Fin 3) (Fin 3) K := !![0, 0, 0; 1, 0, 0; 0, 1, 0]

def H (K : Type) [Field K] : Matrix (Fin 3) (Fin 3) K := !![2, 0, 0; 0, 0, 0; 0, 0, -2]

theorem main : ∀ (K : Type) [Field K] [CharZero K],
    H K * E K - E K * H K = (2 : K) • E K ∧
    H K * F K - F K * H K = -((2 : K) • F K) ∧
    E K * F K - F K * E K = H K ∧
    E K * E K ≠ 0 ∧ E K * E K * E K = 0 := by sorry

end OMA.S_mo_189082
