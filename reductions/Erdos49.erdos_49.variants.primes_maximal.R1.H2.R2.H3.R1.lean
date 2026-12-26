import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R2

/-!
Split H3 at p = 300.
-/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R2_H3_R1

def H1 : Prop :=
  ∀ p N : ℕ, p ≤ 300 → 2 < p → p.Prime → p ≤ N → p^2 ≤ (N-p)^3 →
    ∀ A : Finset ℕ, A ⊆ Finset.Ioc p N →
    (∀ n ∈ A, ¬n.Prime ∧ p ≤ n.totient) →
    StrictMonoOn Nat.totient (A : Set ℕ) → p.primeCounting + A.card ≤ N.primeCounting

def H2 : Prop :=
  ∀ p N : ℕ, 300 < p → 2 < p → p.Prime → p ≤ N → p^2 ≤ (N-p)^3 →
    ∀ A : Finset ℕ, A ⊆ Finset.Ioc p N →
    (∀ n ∈ A, ¬n.Prime ∧ p ≤ n.totient) →
    StrictMonoOn Nat.totient (A : Set ℕ) → p.primeCounting + A.card ≤ N.primeCounting

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R2.H3 := by
  intro h1 h2 p N
  by_cases hle : p ≤ 300
  · exact h1 p N hle
  · exact h2 p N (by omega)

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R2_H3_R1
