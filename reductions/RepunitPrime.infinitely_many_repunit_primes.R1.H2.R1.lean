import OMAReductions.R_RepunitPrime_infinitely_many_repunit_primes_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_RepunitPrime_infinitely_many_repunit_primes_R1_H2_R1

open Filter Asymptotics RepunitPrime

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → ∃ N : ℕ, m ≤ (({n : ℕ | (repunit10 n).Prime}) ∩ Set.Iio N).ncard

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ∃ N : ℕ, m ≤ (({n : ℕ | (repunit10 n).Prime}) ∩ Set.Iio N).ncard

theorem main : H1 → H2 → OMA.R_RepunitPrime_infinitely_many_repunit_primes_R1.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_RepunitPrime_infinitely_many_repunit_primes_R1_H2_R1
