import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1

/-!
Split H2 at N = 300.
-/

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ ((∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) - 1).Prime

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ ((∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) - 1).Prime

theorem main : H1 → H2 → OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1.H2 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1_H2_R1
