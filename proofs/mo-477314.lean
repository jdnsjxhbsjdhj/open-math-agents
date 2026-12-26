import OMAStatements.S_mo_477314
import Mathlib

open OMA.S_mo_477314

theorem OMA.solution : type_of% @OMA.S_mo_477314.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Obj ext hsd
    have hskew : ∀ E F : Obj, chiExt ext E F = -chiExt ext F E := by
      intro E F
      unfold chiExt
      have h0 : ext 0 E F = ext 3 F E := hsd 0 E F
      have h1 : ext 1 E F = ext 2 F E := hsd 1 E F
      have h2 : ext 2 E F = ext 1 F E := hsd 2 E F
      have h3 : ext 3 E F = ext 0 F E := hsd 3 E F
      omega
    refine ⟨hskew, fun E => by have := hskew E E; omega, fun E h0 h3 => ?_⟩
    have h12 : ext 1 E E = ext 2 E E := hsd 1 E E
    omega
  · intro c2X v w
    unfold cy3Euler cy3Chi
    refine ⟨by ring, by ring, by ring⟩
  · intro c1 c2 c3
    ring
  · intro c2X
    dsimp only [cy3Chi]
    refine ⟨rfl, rfl, rfl, by norm_num, by norm_num⟩
