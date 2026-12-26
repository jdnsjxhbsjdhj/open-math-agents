import OMAStatements.S_mo_264520

open OMA.S_mo_264520

theorem OMA.solution : type_of% @OMA.S_mo_264520.main := by
  intro a b s t
  have invariant : ∀ l r, Related l r →
      l.foldr max (0 : Length) = r.foldr max (0 : Length) := by
    intro l r h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
    | merge pre x y tail =>
      induction pre with
      | nil => simp [max_assoc]
      | cons z zs ih => exact congrArg (max z) ih
  have normal : ∀ (l : List Length) (x : Length), Related (x :: l) [peak x l] := by
    intro l
    induction l with
    | nil =>
      intro x
      have hx : (0 : Length) ≤ x := x.property.1
      simp only [peak, List.foldr_nil, max_eq_left hx]
      exact .refl _
    | cons y ys ih =>
      intro x
      apply Related.trans (Related.merge [] x y ys)
      simpa only [peak, List.nil_append, List.foldr_cons, max_assoc] using ih (max x y)
  constructor
  · exact fun h => invariant _ _ h
  · intro h
    have hs := normal s a
    rw [h] at hs
    exact .trans hs (.symm (normal t b))
