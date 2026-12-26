import OMAReductions.R_OeisA250131_conjecture_1_R3

/-!
Split H3 interval 2 ≤ m at m = 302.
-/

namespace OMA.R_OeisA250131_conjecture_1_R3_H3_R1

open Nat OeisA250131

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 302 → 1 < a m → ¬ (a m).Prime → 29947 ≤ (a m).minFac →
    (∀ j : ℕ, 1 ≤ j → j < m → a j ≠ a m) →
    (∀ j : ℕ, 1 ≤ j → (3 : ℕ) ^ j < 10 ^ (a m - 1) →
      ¬ ((a j).Prime ∧ a j ∣ a m)) →
    ∃ j p u v : ℕ, 1 ≤ j ∧ j < m ∧ p.Prime ∧ 5 ≤ p ∧ p ∣ a m ∧
      (Nat.digits 10 (3 ^ j)).sum = 2 ^ u * 3 ^ v * p

def H2 : Prop :=
  ∀ m : ℕ, 302 < m → 1 < a m → ¬ (a m).Prime → 29947 ≤ (a m).minFac →
    (∀ j : ℕ, 1 ≤ j → j < m → a j ≠ a m) →
    (∀ j : ℕ, 1 ≤ j → (3 : ℕ) ^ j < 10 ^ (a m - 1) →
      ¬ ((a j).Prime ∧ a j ∣ a m)) →
    ∃ j p u v : ℕ, 1 ≤ j ∧ j < m ∧ p.Prime ∧ 5 ≤ p ∧ p ∣ a m ∧
      (Nat.digits 10 (3 ^ j)).sum = 2 ^ u * 3 ^ v * p

theorem main : H1 → H2 → OMA.R_OeisA250131_conjecture_1_R3.H3 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 302
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_OeisA250131_conjecture_1_R3_H3_R1
