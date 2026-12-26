import OMAReductions.R_OeisA108866_conjecture_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_OeisA108866_conjecture_R1_H1_R1_H2_R1

open OeisA108866
open Finset

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 17 < p →
    3 ≤ padicValRat p (∑ i ∈ Finset.range (p-1), 1 / ((i+1 : ℕ) : ℚ)) →
    ¬ (ratExpression (p^3)).num ≡ 0 [ZMOD (((p^3 : ℕ) : ℤ)^2)]

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 17 < p →
    3 ≤ padicValRat p (∑ i ∈ Finset.range (p-1), 1 / ((i+1 : ℕ) : ℚ)) →
    ¬ (ratExpression (p^3)).num ≡ 0 [ZMOD (((p^3 : ℕ) : ℤ)^2)]

theorem main : H1 → H2 → OMA.R_OeisA108866_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_OeisA108866_conjecture_R1_H1_R1_H2_R1
