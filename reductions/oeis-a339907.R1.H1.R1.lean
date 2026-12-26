import OMAReductions.R_oeis_a339907_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a339907_R1_H1_R1

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → Odd n → Squarefree n → 3 ≤ n.primeFactors.card → n.primeFactors.card ≤ 14 →
    2 ≤ k → (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) → k * Nat.totient n ≠ n - 1

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → Odd n → Squarefree n → 3 ≤ n.primeFactors.card → n.primeFactors.card ≤ 14 →
    2 ≤ k → (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) → k * Nat.totient n ≠ n - 1

theorem main : H1 → H2 → OMA.R_oeis_a339907_R1.H1 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_oeis_a339907_R1_H1_R1
