import OMAStatements.S_mo_302659
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302659.main := by
  intro R M G _ _ _ p ρ hinj hx
  refine ⟨fun g x => ⟨ρ g x, map_smul _ _ _⟩, ?_⟩
  rintro ⟨e, he, hfix⟩
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := he x
  have h : e x = x := hinj (by simpa only [map_smul] using hfix x)
  exact hx y (hy.symm.trans h)
