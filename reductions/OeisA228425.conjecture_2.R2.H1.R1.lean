import OMAReductions.R_OeisA228425_conjecture_2_R2

/-!
Split H1 interval 1000 < k at k = 2000.
-/

namespace OMA.R_OeisA228425_conjecture_2_R2_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 1000 < k → k ≤ 2000 → k % 6 = 3 → (k + 2).Prime → (7 * k - 2).Prime →
    ((2 * k + 1).Prime ∨ (3 * k - 2).Prime) →
    ((6 * k - 1).Prime ∨ (6 * k - 7).Prime) →
    ∃ n : ℕ, 1 < n ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = n →
      ¬ Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y)

def H2 : Prop :=
  ∀ k : ℕ, 2000 < k → k % 6 = 3 → (k + 2).Prime → (7 * k - 2).Prime →
    ((2 * k + 1).Prime ∨ (3 * k - 2).Prime) →
    ((6 * k - 1).Prime ∨ (6 * k - 7).Prime) →
    ∃ n : ℕ, 1 < n ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = n →
      ¬ Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y)

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_2_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 2000
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_OeisA228425_conjecture_2_R2_H1_R1
