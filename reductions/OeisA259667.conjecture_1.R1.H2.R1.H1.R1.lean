import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → (k % 18 = 5 ∨ k % 18 = 17) → OeisA259667.a (2 ^ k - 1) = 1 → k = 5

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → (k % 18 = 5 ∨ k % 18 = 17) → OeisA259667.a (2 ^ k - 1) = 1 → k = 5

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_1_R1_H2_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1
