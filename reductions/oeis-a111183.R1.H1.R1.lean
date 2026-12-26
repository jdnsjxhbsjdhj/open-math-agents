import OMAReductions.R_oeis_a111183_R1

/-!
Split H1 interval 22 ≤ k at k = 322.
-/

namespace OMA.R_oeis_a111183_R1_H1_R1

open OMA.S_oeis_a111183
open OMA.S_oeis_a111183 A111183

def H1 : Prop :=
  ∀ k : ℕ, 22 ≤ k → k ≤ 322 → ∃ x : ℕ, 2 ≤ x ∧ (x + 1).Prime ∧
    (Nat.nth Nat.Prime x : ℤ) - (Nat.nth Nat.Prime (x - 1) : ℤ) = 2 * (k : ℤ)

def H2 : Prop :=
  ∀ k : ℕ, 322 < k → ∃ x : ℕ, 2 ≤ x ∧ (x + 1).Prime ∧
    (Nat.nth Nat.Prime x : ℤ) - (Nat.nth Nat.Prime (x - 1) : ℤ) = 2 * (k : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a111183_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 322
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a111183_R1_H1_R1
