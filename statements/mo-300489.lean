import Mathlib

/-!
# Differential calculus over arbitrary fields: what breaks outside R and C

Source: https://mathoverflow.net/questions/300489
Credit: @Kay0k1

(1) Over every nontrivially normed ultrametric field the functions with zero derivative everywhere
form an infinite dimensional space. (2) Over R and C they are the constants. (3) Over Q_p there is
a function with zero derivative everywhere that is injective on the unit ball, with
dist (F x) (F y) = dist x y squared.
-/

namespace OMA.S_mo_300489

theorem main :
    (∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K],
      ∃ f : ℕ → K → K, (∀ n x, HasStrictDerivAt (f n) 0 x) ∧ LinearIndependent K f) ∧
    (∀ (K : Type) [RCLike K] (f : K → K), (∀ x, HasDerivAt f 0 x) → ∀ x y, f x = f y) ∧
    (∀ (p : ℕ) [Fact p.Prime], ∃ F : ℚ_[p] → ℚ_[p],
      (∀ x, HasStrictDerivAt F 0 x) ∧
      Set.InjOn F {x | ‖x‖ ≤ 1} ∧
      ∀ x y : ℚ_[p], ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖F x - F y‖ = ‖x - y‖ ^ 2) := by
  sorry

end OMA.S_mo_300489
