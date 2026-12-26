import OMAStatements.S_mo_306418

/-!
Source: https://mathoverflow.net/questions/306418
Credit: @Kay0k1

Conditional joint Sato–Tate rectangle formula. Four corner limits of empirical joint CDFs with product limit imply the product of interval masses for half-open rectangles by inclusion-exclusion. No arithmetic independence theorem.
-/

open OMA.S_mo_306418

theorem OMA.solution : type_of% @OMA.S_mo_306418.main := by
  intro F A B h a b c d _ _
  rw [show (A b - A a)*(B d - B c) =
    A b*B d - A a*B d - (A b*B c - A a*B c) by ring]
  exact ((h b d).sub (h a d)).sub ((h b c).sub (h a c))
