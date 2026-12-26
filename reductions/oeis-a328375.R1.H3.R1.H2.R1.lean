import OMAReductions.R_oeis_a328375_R1_H3_R1

/-!
Split tail 45000 < k at k = 46000.
-/

namespace OMA.R_oeis_a328375_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 45000 < k → k ≤ 46000 → (∀ j : ℕ, j < 4 →
      2 ^ (6 + (k - 6) % 12500) % 10 ^ (j + 3) / 10 ^ j ≠ 777) →
    ∃ j : ℕ, 4 ≤ j ∧ j + 3 ≤ k ∧
      2 ^ (j + 3 + (k - (j + 3)) % (4 * 5 ^ (j + 2))) % 10 ^ (j + 3) / 10 ^ j = 777

def H2 : Prop :=
  ∀ k : ℕ, 46000 < k → (∀ j : ℕ, j < 4 →
      2 ^ (6 + (k - 6) % 12500) % 10 ^ (j + 3) / 10 ^ j ≠ 777) →
    ∃ j : ℕ, 4 ≤ j ∧ j + 3 ≤ k ∧
      2 ^ (j + 3 + (k - (j + 3)) % (4 * 5 ^ (j + 2))) % 10 ^ (j + 3) / 10 ^ j = 777

theorem main : H1 → H2 → OMA.R_oeis_a328375_R1_H3_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 46000
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a328375_R1_H3_R1_H2_R1
