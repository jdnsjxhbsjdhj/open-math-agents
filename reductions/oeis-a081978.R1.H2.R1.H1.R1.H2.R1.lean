import OMAReductions.R_oeis_a081978_R1_H2_R1_H1_R1

/-!
Split tail 22 < j at j = 322.
-/

namespace OMA.R_oeis_a081978_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ j : ℕ, 22 < j → j ≤ 322 → j.Prime → (∃ k : ℕ, j - 1 = 2 ^ k) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (2 * p ^ (j - 1) = q + 1 ∨ (p = 3 ∧ q = 2 * p ^ (j - 1) + 1) ∨
        (q % 4 = 1 ∧ 2 * q = p ^ (j - 1) + 1))

def H2 : Prop :=
  ∀ j : ℕ, 322 < j → j.Prime → (∃ k : ℕ, j - 1 = 2 ^ k) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (2 * p ^ (j - 1) = q + 1 ∨ (p = 3 ∧ q = 2 * p ^ (j - 1) + 1) ∨
        (q % 4 = 1 ∧ 2 * q = p ^ (j - 1) + 1))

theorem main : H1 → H2 → OMA.R_oeis_a081978_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 j hlo
  by_cases hle : j ≤ 322
  · exact h1 j hlo hle
  · exact h2 j (by omega)

end OMA.R_oeis_a081978_R1_H2_R1_H1_R1_H2_R1
