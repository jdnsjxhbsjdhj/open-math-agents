import OMAReductions.R_Erdos979_erdos_979_R1_H2_R1

/-!
Split H2 at M = 300.
-/

namespace OMA.R_Erdos979_erdos_979_R1_H2_R1_H2_R1

open Erdos979

def H1 : Prop :=
  ∀ M N : ℕ, M ≤ 300 → ∃ n : ℕ, N ≤ n ∧
    ∃ T : Finset (Multiset ℕ), M ≤ T.card ∧
      ∀ P ∈ T, P.card = 3 ∧ (∀ p ∈ P, p.Prime) ∧ n = (P.map (· ^ 3)).sum

def H2 : Prop :=
  ∀ M N : ℕ, 300 < M → ∃ n : ℕ, N ≤ n ∧
    ∃ T : Finset (Multiset ℕ), M ≤ T.card ∧
      ∀ P ∈ T, P.card = 3 ∧ (∀ p ∈ P, p.Prime) ∧ n = (P.map (· ^ 3)).sum

theorem main : H1 → H2 → OMA.R_Erdos979_erdos_979_R1_H2_R1.H2 := by
  intro h1 h2 M N
  by_cases hle : M ≤ 300
  · exact h1 M N hle
  · exact h2 M N (by omega)

end OMA.R_Erdos979_erdos_979_R1_H2_R1_H2_R1
