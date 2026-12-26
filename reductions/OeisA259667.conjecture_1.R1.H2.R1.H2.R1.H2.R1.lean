import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R1_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → k % 6 = 1 → 1 < k →
    (k / 2 / 3 ^ padicValNat 3 (k / 2) % 9 = 2 ∨
      k / 2 / 3 ^ padicValNat 3 (k / 2) % 9 = 8) →
    k % 1458 ∈ ({1, 37, 109, 145, 157, 265, 283, 307, 319, 325, 391, 427, 433, 595, 607, 631, 643, 685, 715, 751, 769, 877, 919, 973, 1009, 1093, 1171, 1201, 1279, 1291, 1297, 1399} : Finset ℕ) →
    OeisA259667.a (2 ^ k - 1) = 1 → False

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k % 6 = 1 → 1 < k →
    (k / 2 / 3 ^ padicValNat 3 (k / 2) % 9 = 2 ∨
      k / 2 / 3 ^ padicValNat 3 (k / 2) % 9 = 8) →
    k % 1458 ∈ ({1, 37, 109, 145, 157, 265, 283, 307, 319, 325, 391, 427, 433, 595, 607, 631, 643, 685, 715, 751, 769, 877, 919, 973, 1009, 1093, 1171, 1201, 1279, 1291, 1297, 1399} : Finset ℕ) →
    OeisA259667.a (2 ^ k - 1) = 1 → False

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H2_R1_H2_R1
