import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R2_H2_R1

/-!
Split H1 at K = 300.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R2_H2_R1_H1_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 300 → ∃ k : ℕ, K ≤ k ∧ 4 ≤ k ∧ ∃ A : ℝ, 1 ≤ A ∧
    ∀ q : ℕ, 0 < q → ∀ c : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ Finset.Icc 1 ⌈exp (A * (2 + log (q : ℝ)) ^ A)⌉₊ ∧
        c (a + i * d) = c a

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → ∃ k : ℕ, K ≤ k ∧ 4 ≤ k ∧ ∃ A : ℝ, 1 ≤ A ∧
    ∀ q : ℕ, 0 < q → ∀ c : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ Finset.Icc 1 ⌈exp (A * (2 + log (q : ℝ)) ^ A)⌉₊ ∧
        c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R2_H2_R1.H1 := by
  intro h1 h2 K
  by_cases hle : K ≤ 300
  · exact h1 K hle
  · exact h2 K (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R2_H2_R1_H1_R1
