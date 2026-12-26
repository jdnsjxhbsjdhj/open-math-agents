import OMAReductions.R_oeis_a235709_R1_H2_R1

/-!
Split H4 interval 700 < p at p = 1000.
-/

namespace OMA.R_oeis_a235709_R1_H2_R1_H4_R1

open OMA.S_oeis_a235709

def H1 : Prop :=
  ∀ p : ℕ, 700 < p → p ≤ 1000 → Nat.Prime p → (p % 12 = 5 ∨ p % 12 = 7) →
    ((p % 4 = 1 ∧ p % 7 ∈ ({3, 5, 6} : Finset ℕ)) ∨
      (p % 4 = 3 ∧ p % 7 ∈ ({1, 2, 4} : Finset ℕ))) →
    ((p % 4 = 1 ∧
        p % 31 ∈ ({3, 6, 11, 12, 13, 15, 17, 21, 22, 23, 24, 26, 27, 29, 30} : Finset ℕ)) ∨
      (p % 4 = 3 ∧
        p % 31 ∈ ({1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28} : Finset ℕ))) →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsQuadraticResidue (2 ^ q - 1) p

def H2 : Prop :=
  ∀ p : ℕ, 1000 < p → Nat.Prime p → (p % 12 = 5 ∨ p % 12 = 7) →
    ((p % 4 = 1 ∧ p % 7 ∈ ({3, 5, 6} : Finset ℕ)) ∨
      (p % 4 = 3 ∧ p % 7 ∈ ({1, 2, 4} : Finset ℕ))) →
    ((p % 4 = 1 ∧
        p % 31 ∈ ({3, 6, 11, 12, 13, 15, 17, 21, 22, 23, 24, 26, 27, 29, 30} : Finset ℕ)) ∨
      (p % 4 = 3 ∧
        p % 31 ∈ ({1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28} : Finset ℕ))) →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsQuadraticResidue (2 ^ q - 1) p

theorem main : H1 → H2 → OMA.R_oeis_a235709_R1_H2_R1.H4 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 1000
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a235709_R1_H2_R1_H4_R1
