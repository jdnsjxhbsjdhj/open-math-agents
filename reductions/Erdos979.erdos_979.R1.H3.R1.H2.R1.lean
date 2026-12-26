import OMAReductions.R_Erdos979_erdos_979_R1_H3_R1

/-!
Split tail 4 ≤ k at k = 10.
-/

namespace OMA.R_Erdos979_erdos_979_R1_H3_R1_H2_R1

open Erdos979

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 10 → ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ T : Finset (Multiset ℕ), M ≤ T.card ∧ ∀ P ∈ T, P.card = k ∧ (∀ p ∈ P, p.Prime) ∧ n = (P.map (· ^ k)).sum

def H2 : Prop :=
  ∀ k : ℕ, 10 < k → ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ T : Finset (Multiset ℕ), M ≤ T.card ∧ ∀ P ∈ T, P.card = k ∧ (∀ p ∈ P, p.Prime) ∧ n = (P.map (· ^ k)).sum

theorem main : H1 → H2 → OMA.R_Erdos979_erdos_979_R1_H3_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 10
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_Erdos979_erdos_979_R1_H3_R1_H2_R1
