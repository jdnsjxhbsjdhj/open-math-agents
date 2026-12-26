import OMAReductions.R_Erdos828_erdos_828_R2_H1_R1

/-!
Split H1 at B = 300.
-/

namespace OMA.R_Erdos828_erdos_828_R2_H1_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ s : Finset ℕ,
    (∀ p ∈ s, Nat.Prime p ∧ Odd p) ∧
    (∃ p ∈ s, B < p) ∧
    (∏ p ∈ s, (p - 1)) ∣ (∏ p ∈ s, p) + 1

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ s : Finset ℕ,
    (∀ p ∈ s, Nat.Prime p ∧ Odd p) ∧
    (∃ p ∈ s, B < p) ∧
    (∏ p ∈ s, (p - 1)) ∣ (∏ p ∈ s, p) + 1

theorem main : H1 → H2 → OMA.R_Erdos828_erdos_828_R2_H1_R1.H1 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_Erdos828_erdos_828_R2_H1_R1_H1_R1
