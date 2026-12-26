import OMAReductions.R_Erdos773_erdos_773_R1_H2_R1

/-!
Split tail 2 ≤ m at m = 302.
-/

namespace OMA.R_Erdos773_erdos_773_R1_H2_R1_H2_R1

open Filter
open scoped Classical

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 302 → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ k) ∧
      (2 ^ k) ^ (m - 1) ≤ A.card ^ m ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def H2 : Prop :=
  ∀ m : ℕ, 302 < m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ k) ∧
      (2 ^ k) ^ (m - 1) ≤ A.card ^ m ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem main : H1 → H2 → OMA.R_Erdos773_erdos_773_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 302
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_Erdos773_erdos_773_R1_H2_R1_H2_R1
