import OMAReductions.R_SternPrime_stern_primes_finite_R1_H1_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_SternPrime_stern_primes_finite_R1_H1_R1_H1_R1

open SternPrime

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → IsSternPrime q → q ∈ ({2, 3, 17, 137, 227, 977, 1187, 1493} : Set ℕ)

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → IsSternPrime q → q ∈ ({2, 3, 17, 137, 227, 977, 1187, 1493} : Set ℕ)

theorem main : H1 → H2 → OMA.R_SternPrime_stern_primes_finite_R1_H1_R1.H1 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_SternPrime_stern_primes_finite_R1_H1_R1_H1_R1
