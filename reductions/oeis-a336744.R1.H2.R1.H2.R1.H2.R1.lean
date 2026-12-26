import OMAReductions.R_oeis_a336744_R1_H2_R1_H2_R1

/-!
Split tail 6 ≤ b at b = 306.
-/

namespace OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a336744

def H1 : Prop :=
  ∀ b : ℕ, 6 ≤ b → b ≤ 306 → b % 4 = 2 → (b ^ 2 + 1).Prime →
    b % 17 ≠ 8 → b % 17 ≠ 15 → b % 53 ≠ 24 → b % 53 ≠ 42 →
    ((∃ u v : ℕ, b = u ^ 2 + v ^ 2) ∨
      (∃ u v : ℕ, b = u ^ 2 + v ^ 2 + 1) ∨
      ∃ x y : ℕ, 0 < x ∧ x < b ∧ 0 < y ∧ y < b ∧ x ^ 2 + y ^ 2 = b ^ 2 ∧
        ((∃ u v : ℕ, x * b + y = u ^ 2 + v ^ 2) ∨
          ∃ u v : ℕ, x * b + y = u ^ 2 + v ^ 2 + 1)) →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

def H2 : Prop :=
  ∀ b : ℕ, 306 < b → b % 4 = 2 → (b ^ 2 + 1).Prime →
    b % 17 ≠ 8 → b % 17 ≠ 15 → b % 53 ≠ 24 → b % 53 ≠ 42 →
    ((∃ u v : ℕ, b = u ^ 2 + v ^ 2) ∨
      (∃ u v : ℕ, b = u ^ 2 + v ^ 2 + 1) ∨
      ∃ x y : ℕ, 0 < x ∧ x < b ∧ 0 < y ∧ y < b ∧ x ^ 2 + y ^ 2 = b ^ 2 ∧
        ((∃ u v : ℕ, x * b + y = u ^ 2 + v ^ 2) ∨
          ∃ u v : ℕ, x * b + y = u ^ 2 + v ^ 2 + 1)) →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

theorem main : H1 → H2 → OMA.R_oeis_a336744_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 b hlo
  by_cases hle : b ≤ 306
  · exact h1 b hlo hle
  · exact h2 b (by omega)

end OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H2_R1
