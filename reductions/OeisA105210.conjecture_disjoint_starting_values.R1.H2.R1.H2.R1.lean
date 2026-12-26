import OMAReductions.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R1

/-!
Split H2 at j = 300.
-/

namespace OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R1_H2_R1

open OeisA105210 Finset

def H1 : Prop :=
  ∀ j k : ℕ, j ≤ 300 → j ∈ ({1,393,412,668,932} : Set ℕ) → k ∈ ({1,393,412,668,932} : Set ℕ) →
    j ≠ k → ∃ B : ℕ, ∀ m : ℕ, 100000000 < m → m ∈ sequenceSet j → m ∈ sequenceSet k →
      3*nextTermFn m ≤ 4*m+12 → ∀ q : ℕ, q.Prime → q ∣ m → q < m → q ≤ B

def H2 : Prop :=
  ∀ j k : ℕ, 300 < j → j ∈ ({1,393,412,668,932} : Set ℕ) → k ∈ ({1,393,412,668,932} : Set ℕ) →
    j ≠ k → ∃ B : ℕ, ∀ m : ℕ, 100000000 < m → m ∈ sequenceSet j → m ∈ sequenceSet k →
      3*nextTermFn m ≤ 4*m+12 → ∀ q : ℕ, q.Prime → q ∣ m → q < m → q ≤ B

theorem main : H1 → H2 → OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R1.H2 := by
  intro h1 h2 j k
  by_cases hle : j ≤ 300
  · exact h1 j k hle
  · exact h2 j k (by omega)

end OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R1_H2_R1
