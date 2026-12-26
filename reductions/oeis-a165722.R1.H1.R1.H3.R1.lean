import OMAReductions.R_oeis_a165722_R1_H1_R1

/-!
Split H3 interval 1200 < k at k = 2200.
-/

namespace OMA.R_oeis_a165722_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ k : ℕ, 1200 < k → k ≤ 2200 → (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum ≤
      3 * k - 3 * k / 2

def H2 : Prop :=
  ∀ k : ℕ, 2200 < k → (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum ≤
      3 * k - 3 * k / 2

theorem main : H1 → H2 → OMA.R_oeis_a165722_R1_H1_R1.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 2200
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a165722_R1_H1_R1_H3_R1
