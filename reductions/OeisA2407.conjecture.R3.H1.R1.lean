import OMAReductions.R_OeisA2407_conjecture_R3

/-!
Split H1 at N = 300.
-/

namespace OMA.R_OeisA2407_conjecture_R3_H1_R1

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → ∃ B ≥ N, ∃ k ∈ Finset.Ico B (2 * B),
    3 * k * (k + 1) + 1 < (3 * k * (k + 1) + 1).minFac ^ 3

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → ∃ B ≥ N, ∃ k ∈ Finset.Ico B (2 * B),
    3 * k * (k + 1) + 1 < (3 * k * (k + 1) + 1).minFac ^ 3

theorem main : H1 → H2 → OMA.R_OeisA2407_conjecture_R3.H1 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_OeisA2407_conjecture_R3_H1_R1
