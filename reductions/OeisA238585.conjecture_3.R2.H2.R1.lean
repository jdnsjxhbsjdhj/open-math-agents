import OMAReductions.R_OeisA238585_conjecture_3_R2

/-!
Split tail 100 < n at n = 400.
-/

namespace OMA.R_OeisA238585_conjecture_3_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 400 → ∃ p : ℕ, p < n ∧ p.Prime ∧
      Nat.Prime (Nat.nth Nat.Prime (n - 1) ^ 2 + (Nat.nth Nat.Prime (p - 1) - 1) ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → ∃ p : ℕ, p < n ∧ p.Prime ∧
      Nat.Prime (Nat.nth Nat.Prime (n - 1) ^ 2 + (Nat.nth Nat.Prime (p - 1) - 1) ^ 2)

theorem main : H1 → H2 → OMA.R_OeisA238585_conjecture_3_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 400
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA238585_conjecture_3_R2_H2_R1
