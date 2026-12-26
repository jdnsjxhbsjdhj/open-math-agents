import OMAReductions.R_oeis_a400984_R1_H1_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a400984_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → k % 3 ≠ 2 → (1 < k ∧ ∃ j : ℕ, _root_.OMA.S_oeis_a400984.T^[j] k = k + 1) →
      (k = 3 ∨ k = 7 ∨ k = 9 ∨ k = 19 ∨ k = 25 ∨ k = 91 ∨ k = 121 ∨ k = 166 ∨ k = 243 ∨ k = 250 ∨
      k = 333 ∨ k = 376 ∨ k = 432 ∨ k = 487 ∨ k = 649 ∨ k = 667 ∨ k = 865 ∨ k = 889 ∨ k = 1153 ∨
      k = 2307 ∨ k = 3643)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k % 3 ≠ 2 → (1 < k ∧ ∃ j : ℕ, _root_.OMA.S_oeis_a400984.T^[j] k = k + 1) →
      (k = 3 ∨ k = 7 ∨ k = 9 ∨ k = 19 ∨ k = 25 ∨ k = 91 ∨ k = 121 ∨ k = 166 ∨ k = 243 ∨ k = 250 ∨
      k = 333 ∨ k = 376 ∨ k = 432 ∨ k = 487 ∨ k = 649 ∨ k = 667 ∨ k = 865 ∨ k = 889 ∨ k = 1153 ∨
      k = 2307 ∨ k = 3643)

theorem main : H1 → H2 → OMA.R_oeis_a400984_R1_H1_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a400984_R1_H1_R1_H2_R1
