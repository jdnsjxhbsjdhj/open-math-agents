import OMAReductions.R_opg_erdos_szekeres_conjecture_R1_H2_R1

/-!
Split H4 interval 7 ≤ n at n = 307.
-/

namespace OMA.R_opg_erdos_szekeres_conjecture_R1_H2_R1_H4_R1

open OMA.S_opg_erdos_szekeres_conjecture

def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 307 → ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    IsGeneralPosition S → S.card = 2 ^ (n - 2) + 1 →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a 0 ≠ b 0) →
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ S ∧ T.card = n ∧ InConvexPosition T

def H2 : Prop :=
  ∀ n : ℕ, 307 < n → ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    IsGeneralPosition S → S.card = 2 ^ (n - 2) + 1 →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a 0 ≠ b 0) →
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ S ∧ T.card = n ∧ InConvexPosition T

theorem main : H1 → H2 → OMA.R_opg_erdos_szekeres_conjecture_R1_H2_R1.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 307
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_opg_erdos_szekeres_conjecture_R1_H2_R1_H4_R1
