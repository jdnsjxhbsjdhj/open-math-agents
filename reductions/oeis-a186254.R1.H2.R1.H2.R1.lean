import OMAReductions.R_oeis_a186254_R1_H2_R1

/-!
Split H2 at j = 300.
-/

namespace OMA.R_oeis_a186254_R1_H2_R1_H2_R1

open OMA.S_oeis_a186254
open OMA.S_oeis_a186254

def H1 : Prop :=
  ∀ j n : ℕ, j ≤ 300 → 2 ≤ j → j < n → u 2 n = 0 →
    (∀ k, j ≤ k → k < n → u 2 k ≠ 0 ∧ Nat.gcd (u 2 k) (2 * k + 1) = 1) →
    u 2 (j - 1) ≠ 0 → Nat.gcd (u 2 (j - 1)) (2 * j - 1) ≠ 1 →
    2 * j < (u 2 j) ^ 2

def H2 : Prop :=
  ∀ j n : ℕ, 300 < j → 2 ≤ j → j < n → u 2 n = 0 →
    (∀ k, j ≤ k → k < n → u 2 k ≠ 0 ∧ Nat.gcd (u 2 k) (2 * k + 1) = 1) →
    u 2 (j - 1) ≠ 0 → Nat.gcd (u 2 (j - 1)) (2 * j - 1) ≠ 1 →
    2 * j < (u 2 j) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a186254_R1_H2_R1.H2 := by
  intro h1 h2 j n
  by_cases hle : j ≤ 300
  · exact h1 j n hle
  · exact h2 j n (by omega)

end OMA.R_oeis_a186254_R1_H2_R1_H2_R1
