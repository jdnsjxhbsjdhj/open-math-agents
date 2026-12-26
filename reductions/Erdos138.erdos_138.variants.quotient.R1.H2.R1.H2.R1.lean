import OMAReductions.R_Erdos138_erdos_138_variants_quotient_R1_H2_R1

/-!
Split tail 2 ≤ r at r = 302.
-/

namespace OMA.R_Erdos138_erdos_138_variants_quotient_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → r ≤ 302 → ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    (∃ c : Finset.Icc 1 (Erdos138.W k - 1) → Fin 2, ¬ ContainsMonoAPofLength c k) →
    ∃ c' : Finset.Icc 1 (2 ^ r * Erdos138.W k) → Fin 2, ¬ ContainsMonoAPofLength c' (k + 1)

def H2 : Prop :=
  ∀ r : ℕ, 302 < r → ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    (∃ c : Finset.Icc 1 (Erdos138.W k - 1) → Fin 2, ¬ ContainsMonoAPofLength c k) →
    ∃ c' : Finset.Icc 1 (2 ^ r * Erdos138.W k) → Fin 2, ¬ ContainsMonoAPofLength c' (k + 1)

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_quotient_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 302
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_Erdos138_erdos_138_variants_quotient_R1_H2_R1_H2_R1
