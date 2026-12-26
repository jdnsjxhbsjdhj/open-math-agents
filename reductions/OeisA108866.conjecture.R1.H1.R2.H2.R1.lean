import OMAReductions.R_OeisA108866_conjecture_R1_H1_R2

/-!
Split H2 at p = 300.
-/

namespace OMA.R_OeisA108866_conjecture_R1_H1_R2_H2_R1

open Finset Polynomial
open Finset
open Finset OeisA108866
open scoped Padic
open OeisA108866 Finset
open OeisA108866 A108866Cubic

def H1 : Prop :=
  ∀ p e : ℕ, p ≤ 300 → p.Prime → 17 < p → 3 ≤ e →
    3 ≤ padicValRat p (ratExpression (p^2)) →
    3 ≤ padicValRat p (ratExpression (p^3)) →
    ¬ (ratExpression (p^e)).num ≡ 0 [ZMOD ((p^e)^2 : ℤ)]

def H2 : Prop :=
  ∀ p e : ℕ, 300 < p → p.Prime → 17 < p → 3 ≤ e →
    3 ≤ padicValRat p (ratExpression (p^2)) →
    3 ≤ padicValRat p (ratExpression (p^3)) →
    ¬ (ratExpression (p^e)).num ≡ 0 [ZMOD ((p^e)^2 : ℤ)]

theorem main : H1 → H2 → OMA.R_OeisA108866_conjecture_R1_H1_R2.H2 := by
  intro h1 h2 p e
  by_cases hle : p ≤ 300
  · exact h1 p e hle
  · exact h2 p e (by omega)

end OMA.R_OeisA108866_conjecture_R1_H1_R2_H2_R1
