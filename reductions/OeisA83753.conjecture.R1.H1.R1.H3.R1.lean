import OMAReductions.R_OeisA83753_conjecture_R1_H1_R1

/-!
Split H3 at x = 300.
-/

namespace OMA.R_OeisA83753_conjecture_R1_H1_R1_H3_R1

open OeisA83753

def H1 : Prop :=
  ∀ x p : ℕ, x ≤ 300 → 1 < x → p.Prime → 5 ≤ p → (15 < x ∨ 41 < p) →
    Odd (Nat.digits 10 (x ^ p)).length → ¬ IsDecimalPalindrome (x ^ p)

def H2 : Prop :=
  ∀ x p : ℕ, 300 < x → 1 < x → p.Prime → 5 ≤ p → (15 < x ∨ 41 < p) →
    Odd (Nat.digits 10 (x ^ p)).length → ¬ IsDecimalPalindrome (x ^ p)

theorem main : H1 → H2 → OMA.R_OeisA83753_conjecture_R1_H1_R1.H3 := by
  intro h1 h2 x p
  by_cases hle : x ≤ 300
  · exact h1 x p hle
  · exact h2 x p (by omega)

end OMA.R_OeisA83753_conjecture_R1_H1_R1_H3_R1
