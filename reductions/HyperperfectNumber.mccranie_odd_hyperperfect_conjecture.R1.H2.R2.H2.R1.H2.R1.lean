import OMAReductions.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H2_R2_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H2_R2_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ m k p : ℕ, m ≤ 300 → 10000 ≤ m → 3 ≤ m.primeFactors.card →
    Odd k → 1 < k → k < m.minFac → k < p → p.Prime → p % 4 = 1 → m.Coprime p →
    ∀ s d w c : ℕ, s = k * sigma 1 (m ^ 2) →
      d = (k + 1) * m ^ 2 - s → w = s - (p - 1) * d → c = s + (k - 1) * (p - 1) →
      0 < d → 0 < w → w ∣ c → ¬ ∃ a : ℕ, 1 ≤ a ∧ c / w = p ^ (4 * a + 5)

def H2 : Prop :=
  ∀ m k p : ℕ, 300 < m → 10000 ≤ m → 3 ≤ m.primeFactors.card →
    Odd k → 1 < k → k < m.minFac → k < p → p.Prime → p % 4 = 1 → m.Coprime p →
    ∀ s d w c : ℕ, s = k * sigma 1 (m ^ 2) →
      d = (k + 1) * m ^ 2 - s → w = s - (p - 1) * d → c = s + (k - 1) * (p - 1) →
      0 < d → 0 < w → w ∣ c → ¬ ∃ a : ℕ, 1 ≤ a ∧ c / w = p ^ (4 * a + 5)

theorem main : H1 → H2 → OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 m k p
  by_cases h : m ≤ 300
  · exact h1 m k p h
  · exact h2 m k p (Nat.lt_of_not_ge h)

end OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H2_R2_H2_R1_H2_R1
