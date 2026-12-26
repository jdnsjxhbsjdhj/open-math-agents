import OMAStatements.S_mo_334404

/-!
Source: https://mathoverflow.net/questions/334404
Credit: @Kay0k1

Genus one slope criterion: an integer intersection exponent p and longitudinal coefficient q extend to an oriented unimodular torus gluing exactly when coprime. This treats slope data, not arbitrary relator words or a prescribed manifold.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334404.main := by
  intro p q
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨-b,a,by linear_combination h⟩
  · rintro ⟨r,s,h⟩
    exact ⟨s,-r,by linear_combination h⟩
