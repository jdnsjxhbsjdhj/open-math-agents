import Mathlib

/-!
Source: https://mathoverflow.net/questions/385186
Credit: @Kay0k1

Complex dimension one, where the normalized equation is Poisson. On the complete mean-zero Sobolev space with Dirichlet inner product and bounded forcing, prove weak existence, uniqueness and the exact energy gap. Completeness in this norm and forcing boundedness are hypotheses. No nonlinear regularity claim.
-/

namespace OMA.S_mo_385186

theorem main :
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : H →L[ℝ] ℝ), ∃! u : H, (∀ v, inner ℝ u v = F v) ∧
    ∀ v : H, (‖v‖ ^ 2 / 2 - F v) - (‖u‖ ^ 2 / 2 - F u) = ‖v-u‖ ^ 2 / 2 := by
  sorry

end OMA.S_mo_385186
