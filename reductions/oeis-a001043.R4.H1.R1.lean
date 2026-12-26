import OMAReductions.R_oeis_a001043_R4

/-!
Split H1 interval 0 < m at m = 300.
-/

namespace OMA.R_oeis_a001043_R4_H1_R1

open OMA.S_oeis_a001043

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → Even m → ∀ q : ℚ, 0 < q → q ≤ 1 → HasPrimeBlockExpansion m q

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Even m → ∀ q : ℚ, 0 < q → q ≤ 1 → HasPrimeBlockExpansion m q

theorem main : H1 → H2 → OMA.R_oeis_a001043_R4.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a001043_R4_H1_R1
