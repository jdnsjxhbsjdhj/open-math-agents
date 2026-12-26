import OMAReductions.R_oeis_a177768_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_oeis_a177768_R1_H1_R1

open OMA.S_oeis_a177768

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 2 p).sum = 2 ^ k - 1 ∧ p < 2 ^ (2 ^ k)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ p : ℕ, p.Prime ∧ (Nat.digits 2 p).sum = 2 ^ k - 1 ∧ p < 2 ^ (2 ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a177768_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a177768_R1_H1_R1
