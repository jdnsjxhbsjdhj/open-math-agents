import OMAReductions.R_oeis_a239546_R2

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a239546_R2_H1_R1

open ArithmeticFunction Finset OMA.S_oeis_a239546
open scoped sigma

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → m.Perfect → Odd m → 10 ≤ m.primeFactors.card

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → m.Perfect → Odd m → 10 ≤ m.primeFactors.card

theorem main : H1 → H2 → OMA.R_oeis_a239546_R2.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a239546_R2_H1_R1
