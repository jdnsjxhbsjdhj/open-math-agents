import OMAReductions.R_oeis_a391038_R1_H2_R1

/-!
Split tail 308 < n at n = 608.
-/

namespace OMA.R_oeis_a391038_R1_H2_R1_H2_R1

open OMA.S_oeis_a391038

def H1 : Prop :=
  ∀ n : ℕ, 308 < n → n ≤ 608 → (0 < n → ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧
    OneOrOddPrime r ∧ OneOrOddPrime s ∧
    n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4)

def H2 : Prop :=
  ∀ n : ℕ, 608 < n → (0 < n → ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧
    OneOrOddPrime r ∧ OneOrOddPrime s ∧
    n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4)

theorem main : H1 → H2 → OMA.R_oeis_a391038_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 608
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a391038_R1_H2_R1_H2_R1
