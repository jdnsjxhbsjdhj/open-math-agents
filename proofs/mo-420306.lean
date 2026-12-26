import OMAStatements.S_mo_420306

-- The retraction r has the inclusion as a section, so it is a split epi; hence H.map r.op is a split mono of types, i.e. injective.
open CategoryTheory OMA.S_mo_420306 in
theorem OMA.solution : type_of% @OMA.S_mo_420306.main := fun f e h => by
  let r : C(_, {x // f x = origin}) := ⟨fun x => ⟨e.symm ((e x).1, origin), by simp [← h]⟩, by fun_prop⟩
  have k x : r x.1 = x := by simp [r, ← x.2, ← h]
  have : IsSplitEpi (TopCat.ofHom r) := ⟨⟨⟨TopCat.ofHom ⟨(·.1), by fun_prop⟩, by ext x; simp [k]⟩⟩⟩
  exact ⟨r, k, fun H => injective_of_mono _⟩
