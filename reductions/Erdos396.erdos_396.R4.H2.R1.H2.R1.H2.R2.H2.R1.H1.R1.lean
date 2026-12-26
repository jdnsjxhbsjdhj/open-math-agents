import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R2_H2_R1

/-!
Split H1 at L = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ L : ℕ, L ≤ 300 → ∃ k ≥ L, ∃ D : ℕ, 0 < D ∧
    ∀ B M : ℕ, ∃ N ≥ M, ∃ S : Finset ℕ, S ⊆ Finset.range N ∧ N < D * S.card ∧
      ∀ a ∈ S, ∀ p q : ℕ, p.Prime → k < p →
        p ^ (q.centralBinom.factorization p + 1) * q ∈
          Set.Ioc a (a + k + (k + 2).factorial ^ (2 * k + 2)) →
        B < p ∧ 0 < q.centralBinom.factorization p

def H2 : Prop :=
  ∀ L : ℕ, 300 < L → ∃ k ≥ L, ∃ D : ℕ, 0 < D ∧
    ∀ B M : ℕ, ∃ N ≥ M, ∃ S : Finset ℕ, S ⊆ Finset.range N ∧ N < D * S.card ∧
      ∀ a ∈ S, ∀ p q : ℕ, p.Prime → k < p →
        p ^ (q.centralBinom.factorization p + 1) * q ∈
          Set.Ioc a (a + k + (k + 2).factorial ^ (2 * k + 2)) →
        B < p ∧ 0 < q.centralBinom.factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 L
  by_cases hle : L ≤ 300
  · exact h1 L hle
  · exact h2 L (by omega)

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1
