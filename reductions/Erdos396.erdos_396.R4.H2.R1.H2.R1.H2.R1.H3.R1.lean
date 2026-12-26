import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1

/-!
Split H3 interval 0 < k at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H3_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 300 → ∃ T : ℕ, ∀ M : ℕ, ∃ a t : ℕ, M ≤ t ∧
    ∃ E : Finset ℕ, E.card ≤ t ∧ ∀ p q : ℕ, p.Prime → T < p → T < q →
      ∀ m ∈ Set.Ioc a (a + k * t), m = p ^ (q.centralBinom.factorization p + 1) * q →
        m ∈ E

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ T : ℕ, ∀ M : ℕ, ∃ a t : ℕ, M ≤ t ∧
    ∃ E : Finset ℕ, E.card ≤ t ∧ ∀ p q : ℕ, p.Prime → T < p → T < q →
      ∀ m ∈ Set.Ioc a (a + k * t), m = p ^ (q.centralBinom.factorization p + 1) * q →
        m ∈ E

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H3_R1
