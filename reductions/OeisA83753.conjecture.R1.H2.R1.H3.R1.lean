import OMAReductions.R_OeisA83753_conjecture_R1_H2_R1

/-!
Split H3 at x = 300.
-/

namespace OMA.R_OeisA83753_conjecture_R1_H2_R1_H3_R1

open OeisA83753

def H1 : Prop :=
  ∀ x e : ℕ, x ≤ 300 → 100 < x → (e = 6 ∨ e = 8 ∨ e = 9) →
    Odd (Nat.digits 10 (x ^ e)).length → ¬ IsDecimalPalindrome (x ^ e)

def H2 : Prop :=
  ∀ x e : ℕ, 300 < x → 100 < x → (e = 6 ∨ e = 8 ∨ e = 9) →
    Odd (Nat.digits 10 (x ^ e)).length → ¬ IsDecimalPalindrome (x ^ e)

theorem main : H1 → H2 → OMA.R_OeisA83753_conjecture_R1_H2_R1.H3 := by
  intro h1 h2 x e
  by_cases hle : x ≤ 300
  · exact h1 x e hle
  · exact h2 x e (by omega)

end OMA.R_OeisA83753_conjecture_R1_H2_R1_H3_R1
