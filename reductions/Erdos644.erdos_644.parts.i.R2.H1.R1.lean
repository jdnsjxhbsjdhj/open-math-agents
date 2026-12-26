import OMAReductions.R_Erdos644_erdos_644_parts_i_R2

/-!
Split H1 interval 1 ≤ m at m = 301.
-/

namespace OMA.R_Erdos644_erdos_644_parts_i_R2_H1_R1

open Filter Asymptotics Finset

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 301 → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
      (∀ e ∈ F, e.card = k) →
      (∀ E : Finset (Finset (Fin n)), E ⊆ F → E.card ≤ 7 →
        ∃ S : Finset (Fin n), S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e) →
      (∀ e ∈ F, ∀ g ∈ F, ¬ Disjoint e g) →
      ∃ T : Finset (Fin n), 4 * m * T.card ≤ (3 * m + 4) * k ∧ ∀ e ∈ F, ∃ x ∈ T, x ∈ e

def H2 : Prop :=
  ∀ m : ℕ, 301 < m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
      (∀ e ∈ F, e.card = k) →
      (∀ E : Finset (Finset (Fin n)), E ⊆ F → E.card ≤ 7 →
        ∃ S : Finset (Fin n), S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e) →
      (∀ e ∈ F, ∀ g ∈ F, ¬ Disjoint e g) →
      ∃ T : Finset (Fin n), 4 * m * T.card ≤ (3 * m + 4) * k ∧ ∀ e ∈ F, ∃ x ∈ T, x ∈ e

theorem main : H1 → H2 → OMA.R_Erdos644_erdos_644_parts_i_R2.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 301
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_Erdos644_erdos_644_parts_i_R2_H1_R1
