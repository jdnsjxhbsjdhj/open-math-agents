import OMAReductions.R_OeisA217317_conjecture_R1_H2_R1

/-!
Split tail 4000000000000000000 < n at n = 4000000000000001000.
-/

namespace OMA.R_OeisA217317_conjecture_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 4000000000000000000 < n → n ≤ 4000000000000001000 → ∀ d : ℕ, d < (Nat.log 2 n + 1) ^ 2 →
      (Real.logb 2 (n : ℝ)) ^ 2 < (d : ℝ) → Nat.Prime (n ^ 2 + d) →
      ∃ e : ℕ, 0 < e ∧ e < d ∧ Nat.Prime (n ^ 2 + e)

def H2 : Prop :=
  ∀ n : ℕ, 4000000000000001000 < n → ∀ d : ℕ, d < (Nat.log 2 n + 1) ^ 2 →
      (Real.logb 2 (n : ℝ)) ^ 2 < (d : ℝ) → Nat.Prime (n ^ 2 + d) →
      ∃ e : ℕ, 0 < e ∧ e < d ∧ Nat.Prime (n ^ 2 + e)

theorem main : H1 → H2 → OMA.R_OeisA217317_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 4000000000000001000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA217317_conjecture_R1_H2_R1_H2_R1
