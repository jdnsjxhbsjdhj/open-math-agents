import OMAStatements.S_mo_123163

/-!
Source: https://mathoverflow.net/questions/123163
Credit: @Kay0k1

Centered rectangles with side lengths a,b. The boundary integral of squared normal speed gives a positive metric and its perimeter gradient is (4/b,4/a). No general polytope space.
-/

open OMA.S_mo_123163

theorem OMA.solution : type_of% @OMA.S_mo_123163.main := by
  intro a b ha hb g
  constructor
  · intro x y h
    unfold g
    simp only [mul_assoc, ← sq]
    rcases h with hx | hy
    · positivity
    · positivity
  · intro u v
    unfold g
    field_simp
    <;> ring
