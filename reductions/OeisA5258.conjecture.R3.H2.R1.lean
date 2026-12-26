import OMAReductions.R_OeisA5258_conjecture_R3

/-!
Split tail 1 ≤ n at n = 301.
-/

namespace OMA.R_OeisA5258_conjecture_R3_H2_R1

open Polynomial
open Polynomial
open Polynomial
open Polynomial OeisA5258
open Polynomial OeisA5258

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → (¬ ∃ b : ℕ, 0 < b ∧ n = 2 ^ b * 3) → Irreducible (aperyPoly n)

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → (¬ ∃ b : ℕ, 0 < b ∧ n = 2 ^ b * 3) → Irreducible (aperyPoly n)

theorem main : H1 → H2 → OMA.R_OeisA5258_conjecture_R3.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA5258_conjecture_R3_H2_R1
