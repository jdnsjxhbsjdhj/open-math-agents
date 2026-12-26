import OMAStatements.S_mo_385211

open CategoryTheory AlgebraicGeometry

-- The zero map is a morphism between any two unitless rings, so a duality would give a morphism
-- from the nonempty scheme Spec of a field to the empty scheme.
theorem OMA.solution : type_of% @OMA.S_mo_385211.main := fun ⟨E⟩ =>
  (E.functor.preimage (X := Spec (.of (ULift ℚ))) (Y := ∅) (.op (0 : _ →ₙ+* _)) default).elim
