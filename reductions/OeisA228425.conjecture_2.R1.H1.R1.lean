import OMAReductions.R_OeisA228425_conjecture_2_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_OeisA228425_conjecture_2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → (∀ n : ℕ, 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y)) →
    k = 3 ∨ k = 39 ∨ k = 99

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → (∀ n : ℕ, 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y)) →
    k = 3 ∨ k = 39 ∨ k = 99

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_OeisA228425_conjecture_2_R1_H1_R1
