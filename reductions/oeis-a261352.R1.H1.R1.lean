import OMAReductions.R_oeis_a261352_R1

/-!
Split H1 at K = 300.
-/

namespace OMA.R_oeis_a261352_R1_H1_R1

open OMA.S_oeis_a261352 (prime)

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 300 → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    4 * (Nat.sqrt (X + 1) + K) ≤
      {P : ℕ | P < X ∧ P.Prime ∧ (Nat.primeCounting P).Prime ∧ 11 ≤ (P + 2).minFac ∧
        ∀ l ∈ (P + 2).primeFactors, (Nat.primeCounting l).Prime}.ncard

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    4 * (Nat.sqrt (X + 1) + K) ≤
      {P : ℕ | P < X ∧ P.Prime ∧ (Nat.primeCounting P).Prime ∧ 11 ≤ (P + 2).minFac ∧
        ∀ l ∈ (P + 2).primeFactors, (Nat.primeCounting l).Prime}.ncard

theorem main : H1 → H2 → OMA.R_oeis_a261352_R1.H1 := by
  intro h1 h2 K
  by_cases hle : K ≤ 300
  · exact h1 K hle
  · exact h2 K (by omega)

end OMA.R_oeis_a261352_R1_H1_R1
