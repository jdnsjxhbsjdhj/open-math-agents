import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p e : ℕ, p ≤ 300 → p.Prime → Odd p → 3 ≤ e →
    ∃ q : ℕ, q.Prime ∧ q ≤ p ^ e ∧ (p ^ e - q) ^ 3 < (p ^ e) ^ 2

def H2 : Prop :=
  ∀ p e : ℕ, 300 < p → p.Prime → Odd p → 3 ≤ e →
    ∃ q : ℕ, q.Prime ∧ q ≤ p ^ e ∧ (p ^ e - q) ^ 3 < (p ^ e) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p e
  by_cases hle : p ≤ 300
  · exact h1 p e hle
  · exact h2 p e (by omega)

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H1_R1_H2_R1
