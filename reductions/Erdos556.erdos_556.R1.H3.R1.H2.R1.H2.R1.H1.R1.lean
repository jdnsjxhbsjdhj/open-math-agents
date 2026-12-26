import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H2_R1

/-!
Split H1 interval 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∀ G : SimpleGraph (Fin (3 * k + 1)),
      ∃ L : ℕ, 2 * k + 1 ≤ L ∧ (cycleGraph L ⊑ G ∨ cycleGraph L ⊑ Gᶜ)

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∀ G : SimpleGraph (Fin (3 * k + 1)),
      ∃ L : ℕ, 2 * k + 1 ≤ L ∧ (cycleGraph L ⊑ G ∨ cycleGraph L ⊑ Gᶜ)

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H2_R1_H1_R1
