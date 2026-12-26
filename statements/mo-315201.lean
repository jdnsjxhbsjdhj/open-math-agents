import Mathlib

namespace OMA.S_mo_315201

/- Vectors of the lattice Z^4 of norm n: coefficients of theta_3^4 and, with signs, theta_4^4. -/
def V (n : ℕ) : Set (Fin 4 → ℤ) := {x | ∑ i, x i ^ 2 = n}

/- Vectors with all coordinates odd and norm 4n: the coefficient of q^n in theta_2^4. -/
def W (n : ℕ) : Set (Fin 4 → ℤ) := {y | (∀ i, Odd (y i)) ∧ ∑ i, y i ^ 2 = 4 * n}

theorem main :
    (∀ n : ℕ, (V n).Finite ∧ (W n).Finite) ∧
    (∀ n : ℕ, Odd n → (W n).ncard = 2 * (V n).ncard) ∧
    (∀ n : ℕ, Even n → W n = ∅) ∧
    (∀ n : ℕ, ((V n).ncard : ℤ) - ∑ᶠ x ∈ V n, (-1 : ℤ) ^ (∑ i, x i).natAbs = (W n).ncard) := by
  sorry

end OMA.S_mo_315201
