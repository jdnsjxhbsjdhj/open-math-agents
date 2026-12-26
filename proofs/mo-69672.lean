import OMAStatements.S_mo_69672

/-!
Source: https://mathoverflow.net/questions/69672
Credit: @Kay0k1

Posetal strict case of internal hom: for nerves of preorders the pointwise ordered monotone maps have the cartesian exponential universal property. Proved on order data, not general weak complicial sets.
-/

-- Shorter proof by KoaOkano using Mathlib’s order isomorphism.
theorem OMA.solution : type_of% @OMA.S_mo_69672.main := by
  intro A B C _ _ _
  exact ⟨OrderHom.curry.toEquiv⟩
