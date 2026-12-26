import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R2_H2_R1

/-!
Split H1 at B = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ C : ℕ, ∀ (a : ℕ) (s : Finset ℕ) (e : ℕ → ℕ),
    Even a → 50 ≤ a → 6 ≤ s.card → Even s.card →
    (∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 0 < e p ∧ 7 ≤ p ^ e p ∧ p ^ e p % 6 = 1 ∧
      (p % 3 = 2 → Even (e p) ∧ 2 ≤ e p ∧ (1 + p ^ e p).factorization 2 = 1)) →
    (1 + 2 ^ a) * (∏ p ∈ s, (1 + p ^ e p)) = 2 ^ (a + 1) * (∏ p ∈ s, p ^ e p) →
    (∑ p ∈ s, (1 + p ^ e p).factorization 2) = a + 1 →
    (s.filter fun p => e p = 1).card ≤ B →
    (s.filter fun p => 2 ≤ e p ∧ p % 4 ≠ 3).card ≤ C

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ C : ℕ, ∀ (a : ℕ) (s : Finset ℕ) (e : ℕ → ℕ),
    Even a → 50 ≤ a → 6 ≤ s.card → Even s.card →
    (∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 0 < e p ∧ 7 ≤ p ^ e p ∧ p ^ e p % 6 = 1 ∧
      (p % 3 = 2 → Even (e p) ∧ 2 ≤ e p ∧ (1 + p ^ e p).factorization 2 = 1)) →
    (1 + 2 ^ a) * (∏ p ∈ s, (1 + p ^ e p)) = 2 ^ (a + 1) * (∏ p ∈ s, p ^ e p) →
    (∑ p ∈ s, (1 + p ^ e p).factorization 2) = a + 1 →
    (s.filter fun p => e p = 1).card ≤ B →
    (s.filter fun p => 2 ≤ e p ∧ p % 4 ≠ 3).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R2_H2_R1.H1 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R2_H2_R1_H1_R1
