import OMAReductions.R_oeis_a001043_R1_H2_R2

/-!
Split tail 3 < m at m = 303.
-/

namespace OMA.R_oeis_a001043_R1_H2_R2_H2_R1

open Finset OMA.S_oeis_a001043

def H1 : Prop :=
  ∀ m : ℕ, 3 < m → m ≤ 303 → Odd m → ∀ q : ℚ, 0 < q → q ≤ 1 → Odd q.den →
    HasPrimeBlockExpansion m q

def H2 : Prop :=
  ∀ m : ℕ, 303 < m → Odd m → ∀ q : ℚ, 0 < q → q ≤ 1 → Odd q.den →
    HasPrimeBlockExpansion m q

theorem main : H1 → H2 → OMA.R_oeis_a001043_R1_H2_R2.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 303
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a001043_R1_H2_R2_H2_R1
