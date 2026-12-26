import OMAReductions.R_Erdos889_erdos_889_variants_general_R1_H1_R1

/-!
Split H1 at M = 300.
-/

namespace OMA.R_Erdos889_erdos_889_variants_general_R1_H1_R1_H1_R1

open Filter
open scoped BigOperators ENat

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 300 → ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℕ,
    K * (M + 1) < ((n + K).choose K).primeFactors.card

def H2 : Prop :=
  ∀ M : ℕ, 300 < M → ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℕ,
    K * (M + 1) < ((n + K).choose K).primeFactors.card

theorem main : H1 → H2 → OMA.R_Erdos889_erdos_889_variants_general_R1_H1_R1.H1 := by
  intro h1 h2 M
  by_cases hle : M ≤ 300
  · exact h1 M hle
  · exact h2 M (by omega)

end OMA.R_Erdos889_erdos_889_variants_general_R1_H1_R1_H1_R1
