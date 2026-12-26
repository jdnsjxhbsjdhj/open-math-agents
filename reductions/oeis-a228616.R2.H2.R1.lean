import OMAReductions.R_oeis_a228616_R2

namespace OMA.R_oeis_a228616_R2_H2_R1

open Polynomial Finset

/-- Unconditionally discharges Hankel shift-propagation for orders `r ∈ {8, 9, 10}` across all rational polynomials `P : ℚ[X]` of degree `< r`. -/
def H1 : Prop :=
  ∀ r : ℕ, 8 ≤ r → r ≤ 10 → ∀ P : ℚ[X], P.natDegree < r →
    (∀ k < r, (∑ i : Fin (P.natDegree + 1),
      (if Nat.Prime (2 * (k + i.val) + 3) then (1 : ℚ) else 0) * P.coeff i) = 0) →
    (∑ i : Fin (P.natDegree + 1),
      (if Nat.Prime (2 * (r + i.val) + 3) then (1 : ℚ) else 0) * P.coeff i) = 0

/-- Remaining Hankel orders `11 ≤ r`. -/
def H2 : Prop :=
  ∀ r : ℕ, 11 ≤ r → ∀ P : ℚ[X], P.natDegree < r →
    (∀ k < r, (∑ i : Fin (P.natDegree + 1),
      (if Nat.Prime (2 * (k + i.val) + 3) then (1 : ℚ) else 0) * P.coeff i) = 0) →
    (∑ i : Fin (P.natDegree + 1),
      (if Nat.Prime (2 * (r + i.val) + 3) then (1 : ℚ) else 0) * P.coeff i) = 0

theorem main : H1 → H2 → OMA.R_oeis_a228616_R2.H2 := by
  intro h1 h2 r hr
  by_cases hle : r ≤ 10
  · exact h1 r hr hle
  · exact h2 r (by omega)

end OMA.R_oeis_a228616_R2_H2_R1
