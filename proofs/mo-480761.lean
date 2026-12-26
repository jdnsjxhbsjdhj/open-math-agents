import OMAStatements.S_mo_480761

/-!
Source: https://mathoverflow.net/questions/480761
Credit: @Kay0k1

Categorical reduction: if the two concordances admitting reverse concordances are identified up to isotopy, their inverses agree and both composites are cylinders. Does not identify units with ambient isotopies.
-/

open CategoryTheory
open OMA.S_mo_480761

theorem OMA.solution : type_of% @OMA.S_mo_480761.main := by
  intro C _ X Y f g h a b
  have e : g = h := by calc
    g = (h ≫ f) ≫ g := by rw [b]; simp
    _ = h := by rw [CategoryTheory.Category.assoc, a]; simp
  exact ⟨e, ⟨⟨g, a, e.symm ▸ b⟩⟩⟩
