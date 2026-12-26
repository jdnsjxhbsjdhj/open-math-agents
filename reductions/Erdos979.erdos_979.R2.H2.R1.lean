import OMAReductions.R_Erdos979_erdos_979_R2

/-!
Split H2 (k ≥ 2) at k = 302.
-/

namespace OMA.R_Erdos979_erdos_979_R2_H2_R1

open Filter Asymptotics

def H1 : Prop :=
  ∀ k : ℕ, k ≥ 2 → k ≤ 302 → ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ S : Finset (Multiset ℕ), S.card = M ∧
      ∀ P ∈ S, P ∈ Erdos979.solutionSet n k

def H2 : Prop :=
  ∀ k : ℕ, 302 < k → ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ S : Finset (Multiset ℕ), S.card = M ∧
      ∀ P ∈ S, P ∈ Erdos979.solutionSet n k

theorem main : H1 → H2 → OMA.R_Erdos979_erdos_979_R2.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 302
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos979_erdos_979_R2_H2_R1
