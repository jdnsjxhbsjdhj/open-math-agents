import Mathlib

/-!
Source: https://mathoverflow.net/questions/306418
Credit: @Kay0k1

Conditional joint Sato–Tate rectangle formula. Four corner limits of empirical joint CDFs with product limit imply the product of interval masses for half-open rectangles by inclusion-exclusion. No arithmetic independence theorem.
-/

namespace OMA.S_mo_306418

theorem main :
  ∀ (F : ℕ → ℝ → ℝ → ℝ) (A B : ℝ → ℝ),
    (∀ x y, Filter.Tendsto (fun n => F n x y) Filter.atTop (nhds (A x * B y))) →
    ∀ a b c d : ℝ, a ≤ b → c ≤ d →
    Filter.Tendsto (fun n => F n b d - F n a d - (F n b c - F n a c))
      Filter.atTop (nhds ((A b - A a)*(B d - B c))) := by
  sorry

end OMA.S_mo_306418
