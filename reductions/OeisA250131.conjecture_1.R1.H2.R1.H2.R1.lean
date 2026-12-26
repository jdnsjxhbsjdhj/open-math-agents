import OMAReductions.R_OeisA250131_conjecture_1_R1_H2_R1

/-!
Split tail 2036162 ≤ n at n = 2037162.
-/

namespace OMA.R_OeisA250131_conjecture_1_R1_H2_R1_H2_R1

open OeisA250131

def H1 : Prop :=
  ∀ n : ℕ, 2036162 ≤ n → n ≤ 2037162 → 1009 ≤ (b n).minFac →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ b n ∧ q ∣ b n) →
    ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ (b j).Prime ∧ b j ∣ b n

/-- A composite survivor has a large least prime divisor and can occur only past the indicated index. -/

def H2 : Prop :=
  ∀ n : ℕ, 2037162 < n → 1009 ≤ (b n).minFac →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ b n ∧ q ∣ b n) →
    ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ (b j).Prime ∧ b j ∣ b n

/-- A composite survivor has a large least prime divisor and can occur only past the indicated index. -/

theorem main : H1 → H2 → OMA.R_OeisA250131_conjecture_1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2037162
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA250131_conjecture_1_R1_H2_R1_H2_R1
