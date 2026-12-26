import OMAReductions.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p e q : ℕ, p ≤ 300 → 2 ^ 64 ≤ p → p.Prime → 0 < e → q.Prime → Odd (e * q) →
    e * q ∣ (p - 1) / 2 → (p % 8 = 1 ∨ p % 8 = 7) → 128 ≤ e * (q - 1) →
    ¬ p ∣ 2 ^ e - 1 → ¬ p ^ 2 ∣ (∑ i ∈ Finset.range q, (2 : ℕ) ^ (e * i))

def H2 : Prop :=
  ∀ p e q : ℕ, 300 < p → 2 ^ 64 ≤ p → p.Prime → 0 < e → q.Prime → Odd (e * q) →
    e * q ∣ (p - 1) / 2 → (p % 8 = 1 ∨ p % 8 = 7) → 128 ≤ e * (q - 1) →
    ¬ p ∣ 2 ^ e - 1 → ¬ p ^ 2 ∣ (∑ i ∈ Finset.range q, (2 : ℕ) ^ (e * i))

theorem main : H1 → H2 → OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p e q
  by_cases h : p ≤ 300
  · exact h1 p e q h
  · exact h2 p e q (Nat.lt_of_not_ge h)

end OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H1_R1_H2_R1
