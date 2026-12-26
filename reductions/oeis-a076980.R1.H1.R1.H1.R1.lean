import OMAReductions.R_oeis_a076980_R1_H1_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a076980_R1_H1_R1_H1_R1

open OMA.R_oeis_a076980_R1

def H1 : Prop :=
  ∀ k y : ℕ, k ≤ 300 → 100 ≤ k → 3 ≤ y → Nat.Coprime y k →
    20 * k ≤ 10 * y → 10 * y ≤ 21 * k →
    10 ^ k ≤ 3 ^ y + y ^ 3 → 10 ^ k + k ^ 10 ≤ 3 ^ y + y ^ 3

def H2 : Prop :=
  ∀ k y : ℕ, 300 < k → 100 ≤ k → 3 ≤ y → Nat.Coprime y k →
    20 * k ≤ 10 * y → 10 * y ≤ 21 * k →
    10 ^ k ≤ 3 ^ y + y ^ 3 → 10 ^ k + k ^ 10 ≤ 3 ^ y + y ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a076980_R1_H1_R1.H1 := by
  intro h1 h2 k y
  by_cases hle : k ≤ 300
  · exact h1 k y hle
  · exact h2 k y (by omega)

end OMA.R_oeis_a076980_R1_H1_R1_H1_R1
