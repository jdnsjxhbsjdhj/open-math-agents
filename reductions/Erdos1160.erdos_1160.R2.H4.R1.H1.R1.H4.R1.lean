import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R1_H1_R1

/-!
Split H4 at a = 300.
-/

namespace OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ a u m : ℕ, a ≤ 300 → 1 ≤ a → 1 < u → Odd u → ¬ u.Prime → 3 ≤ m →
    ¬ (a = 1 ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ u = p ^ 2) →
    ¬ (a = 1 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p < q ∧ u = p * q) →
    ¬ (62 ≤ m ∧ ∃ p b : ℕ, p.Prime ∧ Odd p ∧ 2 ≤ b ∧ u = p ^ b ∧ 2 ^ a ≤ (p ^ b) ^ 2) →
    2 ^ (m - 1) < 2 ^ a * u → 2 ^ a * u < 2 ^ m →
    Erdos1160.g (2 ^ a * u) ≤ Erdos1160.g (2 ^ m)

def H2 : Prop :=
  ∀ a u m : ℕ, 300 < a → 1 ≤ a → 1 < u → Odd u → ¬ u.Prime → 3 ≤ m →
    ¬ (a = 1 ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ u = p ^ 2) →
    ¬ (a = 1 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p < q ∧ u = p * q) →
    ¬ (62 ≤ m ∧ ∃ p b : ℕ, p.Prime ∧ Odd p ∧ 2 ≤ b ∧ u = p ^ b ∧ 2 ^ a ≤ (p ^ b) ^ 2) →
    2 ^ (m - 1) < 2 ^ a * u → 2 ^ a * u < 2 ^ m →
    Erdos1160.g (2 ^ a * u) ≤ Erdos1160.g (2 ^ m)

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H1_R1.H4 := by
  intro h1 h2 a u m
  by_cases h : a ≤ 300
  · exact h1 a u m h
  · exact h2 a u m (Nat.lt_of_not_ge h)

end OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H1_R1_H4_R1
