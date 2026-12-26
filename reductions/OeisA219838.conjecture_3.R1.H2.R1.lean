import OMAReductions.R_OeisA219838_conjecture_3_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_OeisA219838_conjecture_3_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p ≠ 2 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (((x * y) ^ p - 1) / (x * y - 1))

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p ≠ 2 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (((x * y) ^ p - 1) / (x * y - 1))

theorem main : H1 → H2 → OMA.R_OeisA219838_conjecture_3_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_OeisA219838_conjecture_3_R1_H2_R1
