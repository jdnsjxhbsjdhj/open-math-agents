import OMAReductions.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R2

/-!
Split H2 at m = 300.
-/

namespace OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R2_H2_R1

open GyarfasSumnerConjecture

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → 7 ≤ m → ∀ (T : SimpleGraph (Fin m)) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : Fin m, ∀ w : Fin m, T.dist c w ≤ 2) → (∃ w : Fin m, 3 ≤ T.degree w) →
      ∃ f : ℕ → ℕ, IsChiBoundedBy T f

def H2 : Prop :=
  ∀ (m : ℕ), 300 < m → 7 ≤ m → ∀ (T : SimpleGraph (Fin m)) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : Fin m, ∀ w : Fin m, T.dist c w ≤ 2) → (∃ w : Fin m, 3 ≤ T.degree w) →
      ∃ f : ℕ → ℕ, IsChiBoundedBy T f

theorem main : H1 → H2 → OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R2.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R2_H2_R1
