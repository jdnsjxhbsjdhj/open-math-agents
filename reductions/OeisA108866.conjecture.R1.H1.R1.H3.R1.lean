import OMAReductions.R_OeisA108866_conjecture_R1_H1_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_OeisA108866_conjecture_R1_H1_R1_H3_R1

open OeisA108866
open Finset

def H1 : Prop :=
  ∀ p e : ℕ, p ≤ 300 → p.Prime → 17 < p → 4 ≤ e →
    3 ≤ padicValRat p (∑ i ∈ Finset.range (p-1), 1 / ((i+1 : ℕ) : ℚ)) →
    2 ≤ padicValRat p (ratExpression (p^3)) →
    ¬ (ratExpression (p^e)).num ≡ 0 [ZMOD (((p^e : ℕ) : ℤ)^2)]

def H2 : Prop :=
  ∀ p e : ℕ, 300 < p → p.Prime → 17 < p → 4 ≤ e →
    3 ≤ padicValRat p (∑ i ∈ Finset.range (p-1), 1 / ((i+1 : ℕ) : ℚ)) →
    2 ≤ padicValRat p (ratExpression (p^3)) →
    ¬ (ratExpression (p^e)).num ≡ 0 [ZMOD (((p^e : ℕ) : ℤ)^2)]

theorem main : H1 → H2 → OMA.R_OeisA108866_conjecture_R1_H1_R1.H3 := by
  intro h1 h2 p e
  by_cases hle : p ≤ 300
  · exact h1 p e hle
  · exact h2 p e (by omega)

end OMA.R_OeisA108866_conjecture_R1_H1_R1_H3_R1
