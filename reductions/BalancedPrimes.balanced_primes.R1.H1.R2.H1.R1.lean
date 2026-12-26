import OMAReductions.R_BalancedPrimes_balanced_primes_R1_H1_R2

/-!
Split H1 at B = 300.
-/

namespace OMA.R_BalancedPrimes_balanced_primes_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ B K : ℕ, B ≤ 300 → 1 ≤ B → B ≤ K → ∃ k ≥ max K 3, B * 2 ^ k ≤ k ^ 4 *
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun p => (p % 5 = 1 ∨ p % 5 = 2) ∧ (p % 6 = 1 ∨ p % 6 = 5) ∧
        Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12))).card

def H2 : Prop :=
  ∀ B K : ℕ, 300 < B → 1 ≤ B → B ≤ K → ∃ k ≥ max K 3, B * 2 ^ k ≤ k ^ 4 *
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun p => (p % 5 = 1 ∨ p % 5 = 2) ∧ (p % 6 = 1 ∨ p % 6 = 5) ∧
        Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12))).card

theorem main : H1 → H2 → OMA.R_BalancedPrimes_balanced_primes_R1_H1_R2.H1 := by
  intro h1 h2 B K
  by_cases hle : B ≤ 300
  · exact h1 B K hle
  · exact h2 B K (by omega)

end OMA.R_BalancedPrimes_balanced_primes_R1_H1_R2_H1_R1
