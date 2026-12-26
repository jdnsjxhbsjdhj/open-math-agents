import OMAReductions.R_OeisA232174_conjecture_R1_H2_R1_H1_R1

/-!
Split tail 6000 < n at n = 7000.
-/

namespace OMA.R_OeisA232174_conjecture_R1_H2_R1_H1_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 6000 < n → n ≤ 7000 → ((Ico 1 n).filter fun y => ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      (p ∣ n-y+n*y ∨ (¬p ∣ n*(n+1) ∧
        ∃ z : ZMod p, z^2 = -(n : ZMod p) ∧ (y : ZMod p)*(1+z) = n))).card < n-1

def H2 : Prop :=
  ∀ n : ℕ, 7000 < n → ((Ico 1 n).filter fun y => ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      (p ∣ n-y+n*y ∨ (¬p ∣ n*(n+1) ∧
        ∃ z : ZMod p, z^2 = -(n : ZMod p) ∧ (y : ZMod p)*(1+z) = n))).card < n-1

theorem main : H1 → H2 → OMA.R_OeisA232174_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 7000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA232174_conjecture_R1_H2_R1_H1_R1_H2_R1
