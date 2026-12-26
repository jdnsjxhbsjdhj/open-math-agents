import OMAReductions.R_Erdos456_erdos_456_parts_iii_R1_H2_R1_H2_R1

/-!
Split H2 at X = 300.
-/

namespace OMA.R_Erdos456_erdos_456_parts_iii_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ X : ℕ, X ≤ 300 → ∃ B : ℕ, X ≤ B ∧
    ∀ n : ℕ, (∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ (n * (2 * n + 1) * (8 * n + 1))) →
      (∀ k : ℕ, (∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ (k * (2 * k + 1) * (8 * k + 1))) → n ≤ k) →
      8 * n + 1 ≤ B ^ 2

def H2 : Prop :=
  ∀ X : ℕ, 300 < X → ∃ B : ℕ, X ≤ B ∧
    ∀ n : ℕ, (∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ (n * (2 * n + 1) * (8 * n + 1))) →
      (∀ k : ℕ, (∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ (k * (2 * k + 1) * (8 * k + 1))) → n ≤ k) →
      8 * n + 1 ≤ B ^ 2

theorem main : H1 → H2 → OMA.R_Erdos456_erdos_456_parts_iii_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 X
  by_cases hle : X ≤ 300
  · exact h1 X hle
  · exact h2 X (by omega)

end OMA.R_Erdos456_erdos_456_parts_iii_R1_H2_R1_H2_R1_H2_R1
