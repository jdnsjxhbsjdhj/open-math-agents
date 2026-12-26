import OMAStatements.S_mo_487346

open OMA.S_mo_487346

theorem OMA.solution : type_of% @OMA.S_mo_487346.main := by
  classical
  rintro V E ⟨e, he⟩ hs hu hr a P
  choose s hs using hs
  let f := fun x => if P x then s x else e
  obtain ⟨b, hb⟩ := hr a (fun x y => y = f x) (fun x _ => ⟨f x, rfl, fun _ h => h⟩)
  obtain ⟨u, hu⟩ := hu b
  refine ⟨u, fun z => ?_⟩
  rw [hu]
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨x, hx, rfl⟩ := (hb y).mp hy
    by_cases h : P x
    · have eq : z = x := (hs x z).mp (by simpa [f, h] using hz)
      exact eq.symm ▸ And.intro hx h
    · exact (he z (by simpa [f, h] using hz)).elim
  · rintro ⟨hz, hp⟩
    exact ⟨f z, (hb _).mpr ⟨z, hz, rfl⟩, by simpa [f, hp] using (hs z z).mpr rfl⟩
