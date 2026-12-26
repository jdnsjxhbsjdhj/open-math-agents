import OMAReductions.R_oeis_a082613_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a082613_R1_H1_R1_H2_R1

open OMA.S_oeis_a082613

def H1 : Prop :=
  ∀ n P : ℕ, n ≤ 300 → 40 < n → n ≤ 60 → 0 < P → P < 21 ^ n → IsDecimalPalindrome P → 3 ^ n ∣ P →
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2 ^ n ∣ y ∧ y ≤ P

def H2 : Prop :=
  ∀ n P : ℕ, 300 < n → 40 < n → n ≤ 60 → 0 < P → P < 21 ^ n → IsDecimalPalindrome P → 3 ^ n ∣ P →
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2 ^ n ∣ y ∧ y ≤ P

theorem main : H1 → H2 → OMA.R_oeis_a082613_R1_H1_R1.H2 := by
  intro h1 h2 n P
  by_cases hle : n ≤ 300
  · exact h1 n P hle
  · exact h2 n P (by omega)

end OMA.R_oeis_a082613_R1_H1_R1_H2_R1
