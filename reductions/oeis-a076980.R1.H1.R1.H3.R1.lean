import OMAReductions.R_oeis_a076980_R1_H1_R1

/-!
Split H3 at k = 300.
-/

namespace OMA.R_oeis_a076980_R1_H1_R1_H3_R1

open OMA.R_oeis_a076980_R1

def H1 : Prop :=
  ∀ k y : ℕ, k ≤ 300 → 100 ≤ k → 9 ≤ y → Nat.Coprime y k →
    104 * k ≤ 100 * y → 10 * y ≤ 11 * k →
    10 ^ k ≤ 9 ^ y + y ^ 9 → 10 ^ k + k ^ 10 ≤ 9 ^ y + y ^ 9

def H2 : Prop :=
  ∀ k y : ℕ, 300 < k → 100 ≤ k → 9 ≤ y → Nat.Coprime y k →
    104 * k ≤ 100 * y → 10 * y ≤ 11 * k →
    10 ^ k ≤ 9 ^ y + y ^ 9 → 10 ^ k + k ^ 10 ≤ 9 ^ y + y ^ 9

theorem main : H1 → H2 → OMA.R_oeis_a076980_R1_H1_R1.H3 := by
  intro h1 h2 k y
  by_cases hle : k ≤ 300
  · exact h1 k y hle
  · exact h2 k y (by omega)

end OMA.R_oeis_a076980_R1_H1_R1_H3_R1
