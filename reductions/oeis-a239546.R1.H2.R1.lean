import OMAReductions.R_oeis_a239546_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a239546_R1_H2_R1

open OMA.S_oeis_a239546

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → IsPerfect m → Odd m →
    ∃ p : ℕ, IsMersennePrime p ∧ m.primeFactors.sum id = p + 2

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → IsPerfect m → Odd m →
    ∃ p : ℕ, IsMersennePrime p ∧ m.primeFactors.sum id = p + 2

theorem main : H1 → H2 → OMA.R_oeis_a239546_R1.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a239546_R1_H2_R1
