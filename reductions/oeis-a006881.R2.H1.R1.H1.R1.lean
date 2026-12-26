import OMAReductions.R_oeis_a006881_R2_H1_R1

/-!
Split H1 interval 100000 < m at m = 101000.
-/

namespace OMA.R_oeis_a006881_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 100000 < m → m ≤ 101000 → m % 6 = 0 →
    ¬ (m - 7).Prime → ¬ (m - 11).Prime → ¬ (m - 13).Prime → ¬ (m - 17).Prime → ¬ (m - 19).Prime → ¬ (m - 23).Prime → ¬ (m - 29).Prime → ¬ (m - 31).Prime → ¬ (m - 37).Prime → ¬ (m - 41).Prime →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ m = q + r

def H2 : Prop :=
  ∀ m : ℕ, 101000 < m → m % 6 = 0 →
    ¬ (m - 7).Prime → ¬ (m - 11).Prime → ¬ (m - 13).Prime → ¬ (m - 17).Prime → ¬ (m - 19).Prime → ¬ (m - 23).Prime → ¬ (m - 29).Prime → ¬ (m - 31).Prime → ¬ (m - 37).Prime → ¬ (m - 41).Prime →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ m = q + r

theorem main : H1 → H2 → OMA.R_oeis_a006881_R2_H1_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 101000
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a006881_R2_H1_R1_H1_R1
