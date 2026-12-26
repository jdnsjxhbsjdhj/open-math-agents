import OMAReductions.R_Erdos579_erdos_579_R1

/-!
Split tail 1 ≤ d at d = 301.
-/

namespace OMA.R_Erdos579_erdos_579_R1_H2_R1

open Filter SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ 301 → ∃ k N : ℕ, 1 ≤ k ∧ ∀ n : ℕ, N ≤ n →
    ∀ G : SimpleGraph (Fin n),
      (∀ a₁ a₂ b₁ b₂ c₁ c₂ : Fin n, a₁ ≠ a₂ → b₁ ≠ b₂ → c₁ ≠ c₂ →
        ¬ (G.Adj a₁ b₁ ∧ G.Adj a₁ b₂ ∧ G.Adj a₂ b₁ ∧ G.Adj a₂ b₂ ∧
           G.Adj a₁ c₁ ∧ G.Adj a₁ c₂ ∧ G.Adj a₂ c₁ ∧ G.Adj a₂ c₂ ∧
           G.Adj b₁ c₁ ∧ G.Adj b₁ c₂ ∧ G.Adj b₂ c₁ ∧ G.Adj b₂ c₂)) →
      2 * n ^ 2 ≤ d * (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card →
      ∃ S : Finset (Fin n), n ≤ k * S.card ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

def H2 : Prop :=
  ∀ d : ℕ, 301 < d → ∃ k N : ℕ, 1 ≤ k ∧ ∀ n : ℕ, N ≤ n →
    ∀ G : SimpleGraph (Fin n),
      (∀ a₁ a₂ b₁ b₂ c₁ c₂ : Fin n, a₁ ≠ a₂ → b₁ ≠ b₂ → c₁ ≠ c₂ →
        ¬ (G.Adj a₁ b₁ ∧ G.Adj a₁ b₂ ∧ G.Adj a₂ b₁ ∧ G.Adj a₂ b₂ ∧
           G.Adj a₁ c₁ ∧ G.Adj a₁ c₂ ∧ G.Adj a₂ c₁ ∧ G.Adj a₂ c₂ ∧
           G.Adj b₁ c₁ ∧ G.Adj b₁ c₂ ∧ G.Adj b₂ c₁ ∧ G.Adj b₂ c₂)) →
      2 * n ^ 2 ≤ d * (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card →
      ∃ S : Finset (Fin n), n ≤ k * S.card ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

theorem main : H1 → H2 → OMA.R_Erdos579_erdos_579_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 301
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_Erdos579_erdos_579_R1_H2_R1
