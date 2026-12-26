import OMAReductions.R_OeisA38098_conjecture2_R1_H2_R1

/-!
Split tail 15646 < n at n = 16646.
-/

namespace OMA.R_OeisA38098_conjecture2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 15646 < n → n ≤ 16646 → (Nat.primeCounting ((n + 1) ^ 2) : ℝ) - (Nat.primeCounting (n ^ 2) : ℝ) <
      (2 * (n : ℝ) + 1) *
        (1 / Real.log ((n : ℝ) ^ 2) + 1 / Real.log ((n : ℝ) ^ 2) ^ 2 +
          2 / Real.log ((n : ℝ) ^ 2) ^ 3 + 6 / Real.log ((n : ℝ) ^ 2) ^ 4)

def H2 : Prop :=
  ∀ n : ℕ, 16646 < n → (Nat.primeCounting ((n + 1) ^ 2) : ℝ) - (Nat.primeCounting (n ^ 2) : ℝ) <
      (2 * (n : ℝ) + 1) *
        (1 / Real.log ((n : ℝ) ^ 2) + 1 / Real.log ((n : ℝ) ^ 2) ^ 2 +
          2 / Real.log ((n : ℝ) ^ 2) ^ 3 + 6 / Real.log ((n : ℝ) ^ 2) ^ 4)

theorem main : H1 → H2 → OMA.R_OeisA38098_conjecture2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 16646
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA38098_conjecture2_R1_H2_R1_H2_R1
