import OMAReductions.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1

/-!
Split H1 at B = 300.
-/

namespace OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ n a b : ℕ,
    B ≤ n ∧ Squarefree (n.choose 2) ∧
    (∀ p : ℕ, p.Prime → p ∣ n.choose 2 → a ≤ p ∧ p ≤ b) ∧
    (∏ p ∈ (Icc a b).filter Nat.Prime, p) < a * n.choose 2

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ n a b : ℕ,
    B ≤ n ∧ Squarefree (n.choose 2) ∧
    (∀ p : ℕ, p.Prime → p ∣ n.choose 2 → a ≤ p ∧ p ≤ b) ∧
    (∏ p ∈ (Icc a b).filter Nat.Prime, p) < a * n.choose 2

theorem main : H1 → H2 → OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1_H1_R1
