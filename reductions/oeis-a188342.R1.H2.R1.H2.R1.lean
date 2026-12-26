import OMAReductions.R_oeis_a188342_R1_H2_R1

/-!
Split tail 5 ≤ n at n = 305.
-/

namespace OMA.R_oeis_a188342_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 305 → ∃ T : Finset ℕ, T.card = n ∧
    (∀ p ∈ T, Nat.Prime p ∧ Odd p) ∧
    2 * (∏ p ∈ T, p) < (∏ p ∈ T, (p+1)) ∧
    (∀ q ∈ T, (∏ p ∈ T.erase q, (p+1)) ≤ 2 * (∏ p ∈ T.erase q, p)) ∧
    ∃ (S : Finset ℕ) (p h : ℕ), S.card = n ∧ p ∈ S ∧ (∀ r ∈ S, p ≤ r) ∧ 3 ≤ p ∧
      (∀ r ∈ S, Nat.Prime r) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ r : ℕ, Nat.Prime r → a < r → r < b → r ≠ h → r ∈ S) ∧
      2 * (∏ r ∈ S, r) < (∏ r ∈ S, (r+1)) ∧
      ∀ q : ℕ, Nat.Prime q → Odd q →
        (∏ r ∈ T, r) ≤ q * (∏ r ∈ S, r) ∨
        16 * (∏ r ∈ T, r) ≤ 9 * p * (∏ r ∈ S, r) ∨
        ∃ j : ℕ, ∀ D : Finset ℕ, D.card = n → (∀ r ∈ D, Nat.Prime r ∧ Odd r) →
          q ∈ D → (∏ r ∈ T, r) * (2 * (∏ r ∈ D, r))^j <
            (q * (∏ r ∈ D, r)) * (∏ r ∈ D, (r+1))^j

def H2 : Prop :=
  ∀ n : ℕ, 305 < n → ∃ T : Finset ℕ, T.card = n ∧
    (∀ p ∈ T, Nat.Prime p ∧ Odd p) ∧
    2 * (∏ p ∈ T, p) < (∏ p ∈ T, (p+1)) ∧
    (∀ q ∈ T, (∏ p ∈ T.erase q, (p+1)) ≤ 2 * (∏ p ∈ T.erase q, p)) ∧
    ∃ (S : Finset ℕ) (p h : ℕ), S.card = n ∧ p ∈ S ∧ (∀ r ∈ S, p ≤ r) ∧ 3 ≤ p ∧
      (∀ r ∈ S, Nat.Prime r) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ r : ℕ, Nat.Prime r → a < r → r < b → r ≠ h → r ∈ S) ∧
      2 * (∏ r ∈ S, r) < (∏ r ∈ S, (r+1)) ∧
      ∀ q : ℕ, Nat.Prime q → Odd q →
        (∏ r ∈ T, r) ≤ q * (∏ r ∈ S, r) ∨
        16 * (∏ r ∈ T, r) ≤ 9 * p * (∏ r ∈ S, r) ∨
        ∃ j : ℕ, ∀ D : Finset ℕ, D.card = n → (∀ r ∈ D, Nat.Prime r ∧ Odd r) →
          q ∈ D → (∏ r ∈ T, r) * (2 * (∏ r ∈ D, r))^j <
            (q * (∏ r ∈ D, r)) * (∏ r ∈ D, (r+1))^j

theorem main : H1 → H2 → OMA.R_oeis_a188342_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 305
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a188342_R1_H2_R1_H2_R1
