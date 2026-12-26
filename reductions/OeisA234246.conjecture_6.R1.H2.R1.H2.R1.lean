import OMAReductions.R_OeisA234246_conjecture_6_R1_H2_R1

/-!
Split tail 50000 < n at n = 51000.
-/

namespace OMA.R_OeisA234246_conjecture_6_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → n ≤ 51000 → Odd n →
    ∃ A B m P Q : ℕ,
      let x := 2 * (A + 1)
      let y := B + 1
      let N := n - (x + y)
      let T := m * (m + 1)
      let D := A * (B - 1) + 2 * B
      x + y ≤ n ∧ 2 ≤ A ∧ 2 ≤ B ∧ A < P ∧ B < Q ∧
      (A + 1).Prime ∧ (B + 1).Prime ∧ (P + 1).Prime ∧ (Q + 1).Prime ∧
      D * P + y * T = B * N ∧ D * Q + A * N = x * T

/-- Invert the two numerator identities without truncated subtraction. -/

def H2 : Prop :=
  ∀ n : ℕ, 51000 < n → Odd n →
    ∃ A B m P Q : ℕ,
      let x := 2 * (A + 1)
      let y := B + 1
      let N := n - (x + y)
      let T := m * (m + 1)
      let D := A * (B - 1) + 2 * B
      x + y ≤ n ∧ 2 ≤ A ∧ 2 ≤ B ∧ A < P ∧ B < Q ∧
      (A + 1).Prime ∧ (B + 1).Prime ∧ (P + 1).Prime ∧ (Q + 1).Prime ∧
      D * P + y * T = B * N ∧ D * Q + A * N = x * T

/-- Invert the two numerator identities without truncated subtraction. -/

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_6_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 51000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA234246_conjecture_6_R1_H2_R1_H2_R1
