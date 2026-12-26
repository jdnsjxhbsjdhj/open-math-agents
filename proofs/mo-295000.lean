import OMAStatements.S_mo_295000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295000.main := by
  refine ⟨?_, ?_⟩
  · intro PicS CHX H2S H2X _ _ _ _ clS clX p pH h
    have h1 : clS.ker.map p ≤ clX.ker := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : clS x = 0 := hx
      show clX (p x) = 0
      rw [h, hx', map_zero]
    refine ⟨h1, fun hp hi => le_antisymm h1 ?_⟩
    intro y hy
    obtain ⟨x, rfl⟩ := hp y
    have hy' : clX (p x) = 0 := hy
    refine ⟨x, ?_, rfl⟩
    show clS x = 0
    apply hi
    rw [← h, hy', map_zero]
  · refine ⟨AddMonoidHom.id ℤ, 0, AddMonoidHom.id ℤ, 0, fun x => rfl, fun x => ⟨x, rfl⟩, rfl, ?_⟩
    rintro ⟨x, hx, hx1⟩
    have h0 : x = 0 := hx
    have h1 : x = 1 := hx1
    omega
