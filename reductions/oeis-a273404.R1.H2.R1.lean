import OMAReductions.R_oeis_a273404_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a273404_R1_H2_R1

open OMA.S_oeis_a273404

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (a n = 1 →
     n = 0 ∨
     (∃ k m : ℕ, m ∈ ({8, 12, 23, 24, 47, 71, 168, 344, 632} : Finset ℕ) ∧
     n = 16 ^ k * m))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (a n = 1 →
     n = 0 ∨
     (∃ k m : ℕ, m ∈ ({8, 12, 23, 24, 47, 71, 168, 344, 632} : Finset ℕ) ∧
     n = 16 ^ k * m))

theorem main : H1 → H2 → OMA.R_oeis_a273404_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a273404_R1_H2_R1
