import OMAReductions.R_Erdos82_erdos_82_R1_H2_R1

/-!
Split H1 interval 1 ≤ M at M = 301.
-/

namespace OMA.R_Erdos82_erdos_82_R1_H2_R1_H1_R1

open SimpleGraph Finset Filter
open scoped Classical

def H1 : Prop :=
  ∀ M : ℕ, 1 ≤ M → M ≤ 301 → ∀ᶠ k : ℕ in atTop,
    ∀ G : SimpleGraph (Fin (2 ^ k)),
      G.indepNum < M * k → G.cliqueNum < M * k →
      4 * G.edgeFinset.card ≤ 2 ^ k * (2 ^ k - 1) →
      (¬ ∃ d : ℕ, ∀ u : Fin (2 ^ k), (Finset.univ.filter fun v => G.Adj u v).card = d) →
      (∃ a b c d : Fin (2 ^ k), G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d) →
      ¬ G.Connected →
      ∃ S : Finset (Fin (2 ^ k)),
        M * k ≤ S.card ∧
        ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = d

def H2 : Prop :=
  ∀ M : ℕ, 301 < M → ∀ᶠ k : ℕ in atTop,
    ∀ G : SimpleGraph (Fin (2 ^ k)),
      G.indepNum < M * k → G.cliqueNum < M * k →
      4 * G.edgeFinset.card ≤ 2 ^ k * (2 ^ k - 1) →
      (¬ ∃ d : ℕ, ∀ u : Fin (2 ^ k), (Finset.univ.filter fun v => G.Adj u v).card = d) →
      (∃ a b c d : Fin (2 ^ k), G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d) →
      ¬ G.Connected →
      ∃ S : Finset (Fin (2 ^ k)),
        M * k ≤ S.card ∧
        ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = d

theorem main : H1 → H2 → OMA.R_Erdos82_erdos_82_R1_H2_R1.H1 := by
  intro h1 h2 M hlo
  by_cases hle : M ≤ 301
  · exact h1 M hlo hle
  · exact h2 M (by omega)

end OMA.R_Erdos82_erdos_82_R1_H2_R1_H1_R1
