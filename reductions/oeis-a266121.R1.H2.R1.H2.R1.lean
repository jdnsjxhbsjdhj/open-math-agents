import OMAReductions.R_oeis_a266121_R1_H2_R1

/-!
Split tail 16 ≤ m at m = 316.
-/

namespace OMA.R_oeis_a266121_R1_H2_R1_H2_R1

open OMA.S_oeis_a266121

def H1 : Prop :=
  ∀ m : ℕ, 16 ≤ m → m ≤ 316 → (∀ k : ℕ, 1 ≤ k → k ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = k) →
    ∃ n : ℕ, 1 ≤ n ∧ a n = m + 1

def H2 : Prop :=
  ∀ m : ℕ, 316 < m → (∀ k : ℕ, 1 ≤ k → k ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = k) →
    ∃ n : ℕ, 1 ≤ n ∧ a n = m + 1

theorem main : H1 → H2 → OMA.R_oeis_a266121_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 316
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a266121_R1_H2_R1_H2_R1
