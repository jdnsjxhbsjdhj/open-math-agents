import OMAReductions.R_oeis_a085044_R1_H1_R1_H3_R1_H2_R1

/-!
Split H2 at s = 300.
-/

namespace OMA.R_oeis_a085044_R1_H1_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ s : ℕ, s ≤ 300 → Odd s → 3 ∣ s → 13 ∣ s → 37 ∣ s →
    256 ≤ (s.primeFactors.filter fun p => 25000 < p).card →
    25000^256 ≤ s →
    (∀ p q : ℕ, p.Prime → q.Prime → p+1 = 2*q → q ≠ 2 → q ∣ s ∨ p ∣ s) →
    (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → q ≠ r →
      p+2 = q*r → p ∣ s ∨ q ∣ s ∨ r ∣ s) →
    (∀ c : ℕ, 0 < c → (c+2).divisors.card = c.divisors.card+2 →
      ¬ (c*(c+2)).Coprime s) →
    ∃ k : ℕ, 1 ≤ k ∧ (2*s^2).divisors.card + k.divisors.card = (2*s^2+k).divisors.card

def H2 : Prop :=
  ∀ s : ℕ, 300 < s → Odd s → 3 ∣ s → 13 ∣ s → 37 ∣ s →
    256 ≤ (s.primeFactors.filter fun p => 25000 < p).card →
    25000^256 ≤ s →
    (∀ p q : ℕ, p.Prime → q.Prime → p+1 = 2*q → q ≠ 2 → q ∣ s ∨ p ∣ s) →
    (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → q ≠ r →
      p+2 = q*r → p ∣ s ∨ q ∣ s ∨ r ∣ s) →
    (∀ c : ℕ, 0 < c → (c+2).divisors.card = c.divisors.card+2 →
      ¬ (c*(c+2)).Coprime s) →
    ∃ k : ℕ, 1 ≤ k ∧ (2*s^2).divisors.card + k.divisors.card = (2*s^2+k).divisors.card

theorem main : H1 → H2 → OMA.R_oeis_a085044_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 s
  by_cases hle : s ≤ 300
  · exact h1 s hle
  · exact h2 s (by omega)

end OMA.R_oeis_a085044_R1_H1_R1_H3_R1_H2_R1_H2_R1
