import OMAReductions.R_OeisA103151_conjecture_R1_H1_R1

/-!
Split H1 interval 101 ≤ m at m = 401.
-/

namespace OMA.R_OeisA103151_conjecture_R1_H1_R1_H1_R1

open OeisA103151

def H1 : Prop :=
  ∀ m : ℕ, 101 ≤ m → m ≤ 401 → m % 2 = 1 → ¬ m.Prime → 3 ∣ m →
    (∀ r : ℕ, r ≤ 97 → r.Prime → r ≠ 2 →
      ¬ (3 * m - 2 * r).Prime ∧ ¬ ((3 * m - r) / 2).Prime) →
    ∃ k : ℕ, 0 < k ∧ k.Coprime m ∧
      ((97 < m - 2 * k ∧ (m - 2 * k).Prime ∧ (m + 4 * k).Prime) ∨
       (97 < m - 4 * k ∧ (m + 2 * k).Prime ∧ (m - 4 * k).Prime))

def H2 : Prop :=
  ∀ m : ℕ, 401 < m → m % 2 = 1 → ¬ m.Prime → 3 ∣ m →
    (∀ r : ℕ, r ≤ 97 → r.Prime → r ≠ 2 →
      ¬ (3 * m - 2 * r).Prime ∧ ¬ ((3 * m - r) / 2).Prime) →
    ∃ k : ℕ, 0 < k ∧ k.Coprime m ∧
      ((97 < m - 2 * k ∧ (m - 2 * k).Prime ∧ (m + 4 * k).Prime) ∨
       (97 < m - 4 * k ∧ (m + 2 * k).Prime ∧ (m - 4 * k).Prime))

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H1_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 401
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_OeisA103151_conjecture_R1_H1_R1_H1_R1
