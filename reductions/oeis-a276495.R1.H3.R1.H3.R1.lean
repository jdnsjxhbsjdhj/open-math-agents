import OMAReductions.R_oeis_a276495_R1_H3_R1

/-!
Split H3 interval 31951 ≤ n at n = 15349044.
-/

namespace OMA.R_oeis_a276495_R1_H3_R1_H3_R1

open OMA.S_oeis_a276495 (IsDePolignac)

def H1 : Prop :=
  ∀ n : ℕ, 31951 ≤ n → n ≤ 15349044 → n < 30666137 → IsDePolignac n →
    ∀ k : ℕ, 49 ≤ k → k ≤ 983 →
    (∀ i : ℕ, 1 ≤ i → i < k → ∃ d : ℕ, 2 ≤ d ∧ d ≤ 65535 ∧ d ∣ n + 2^i ∧ d ≠ n + 2^i) →
    ∀ a b c : ℕ, 65537 ≤ a → a ≤ b → b ≤ c → a.Prime → b.Prime →
      (∀ p : ℕ, p.Prime → p ∣ c → b ≤ p) → n + 2^k = a*b*c →
      ∃ j : ℕ, k < j ∧ (n + 2^j).Prime

def H2 : Prop :=
  ∀ n : ℕ, 15349044 < n → n < 30666137 → IsDePolignac n →
    ∀ k : ℕ, 49 ≤ k → k ≤ 983 →
    (∀ i : ℕ, 1 ≤ i → i < k → ∃ d : ℕ, 2 ≤ d ∧ d ≤ 65535 ∧ d ∣ n + 2^i ∧ d ≠ n + 2^i) →
    ∀ a b c : ℕ, 65537 ≤ a → a ≤ b → b ≤ c → a.Prime → b.Prime →
      (∀ p : ℕ, p.Prime → p ∣ c → b ≤ p) → n + 2^k = a*b*c →
      ∃ j : ℕ, k < j ∧ (n + 2^j).Prime

theorem main : H1 → H2 → OMA.R_oeis_a276495_R1_H3_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 15349044
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a276495_R1_H3_R1_H3_R1
