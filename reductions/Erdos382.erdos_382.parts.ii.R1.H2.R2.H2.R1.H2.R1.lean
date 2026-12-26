import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R2_H2_R1

/-!
Split tail 18 ≤ k at k = 318.
-/

namespace OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 18 ≤ k → k ≤ 318 → ∃ p : ℕ, p.Prime ∧ k < p ∧
    (k + 1).factorial ∣ p - 1 ∧
    ∀ i : ℕ, i ≤ k → (¬ ∃ t : ℕ, i = t ^ 2) →
      ∃ a b : ℕ, a ≤ p ∧ b ≤ p ∧ p ≤ a * b ∧ a * b ∣ p ^ 2 - i

def H2 : Prop :=
  ∀ k : ℕ, 318 < k → ∃ p : ℕ, p.Prime ∧ k < p ∧
    (k + 1).factorial ∣ p - 1 ∧
    ∀ i : ℕ, i ≤ k → (¬ ∃ t : ℕ, i = t ^ 2) →
      ∃ a b : ℕ, a ≤ p ∧ b ≤ p ∧ p ≤ a * b ∧ a * b ∣ p ^ 2 - i

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 318
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2_H2_R1_H2_R1
