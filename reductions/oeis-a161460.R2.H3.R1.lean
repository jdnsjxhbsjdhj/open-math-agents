import OMAReductions.R_oeis_a161460_R2

/-!
Split H3 interval 0 < k at k = 300.
-/

namespace OMA.R_oeis_a161460_R2_H3_R1

open OMA.S_oeis_a161460

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 300 → ¬ IsSquare k → Nat.Prime (k + 1) → 8 < (Nat.divisors k).card →
    ∃ m : ℕ, 0 < m ∧ m ≠ k ∧ Nat.Prime (m + 1) ∧
      (Nat.divisors m).card = (Nat.divisors k).card

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ¬ IsSquare k → Nat.Prime (k + 1) → 8 < (Nat.divisors k).card →
    ∃ m : ℕ, 0 < m ∧ m ≠ k ∧ Nat.Prime (m + 1) ∧
      (Nat.divisors m).card = (Nat.divisors k).card

theorem main : H1 → H2 → OMA.R_oeis_a161460_R2.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a161460_R2_H3_R1
