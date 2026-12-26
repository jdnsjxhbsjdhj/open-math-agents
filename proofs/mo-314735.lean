import OMAStatements.S_mo_314735
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314735.main := by
  intro MW Sel Sha L _ _ _ _ ι π loc hsurj hex
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    let f : loc.ker →+ loc.ker.map π :=
      { toFun := fun s ↦ ⟨π s.1, ⟨s.1, s.2, rfl⟩⟩
        map_zero' := Subtype.ext (map_zero π)
        map_add' := fun a b ↦ Subtype.ext (map_add π a.1 b.1) }
    have hfsurj : Function.Surjective f := by
      rintro ⟨y, s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
    have hfker : f.ker = ι.range.addSubgroupOf loc.ker := by
      ext ⟨s, hs⟩
      simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, Subtype.ext_iff]
      change π s = 0 ↔ s ∈ ι.range
      rw [show (π s = 0) ↔ s ∈ π.ker from Iff.rfl, ← hex]
    exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hfker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f hfsurj)⟩
  · constructor
    · intro htop
      rw [eq_top_iff]; intro s _
      have hmem : π s ∈ loc.ker.map π := htop ▸ AddSubgroup.mem_top _
      obtain ⟨t, ht, hpt⟩ := hmem
      have hd : s - t ∈ π.ker := by
        change π (s - t) = 0; rw [map_sub, hpt, sub_self]
      rw [← hex] at hd
      rw [show s = (s - t) + t by abel]
      exact AddSubgroup.add_mem_sup hd ht
    · intro htop
      rw [eq_top_iff]; intro y _
      obtain ⟨s, rfl⟩ := hsurj y
      have hmem : s ∈ ι.range ⊔ loc.ker := htop ▸ AddSubgroup.mem_top _
      rw [AddSubgroup.mem_sup] at hmem
      obtain ⟨a, ha, b, hb, rfl⟩ := hmem
      refine ⟨b, hb, ?_⟩
      have hpa : π a = 0 := by rw [hex] at ha; exact ha
      rw [map_add, hpa, zero_add]
  · constructor
    · intro htop s
      have hmem : s ∈ ι.range ⊔ loc.ker := htop ▸ AddSubgroup.mem_top _
      rw [AddSubgroup.mem_sup] at hmem
      obtain ⟨a, ⟨m, rfl⟩, b, hb, hab⟩ := hmem
      refine ⟨m, ?_⟩
      have hb0 : loc b = 0 := hb
      have := congrArg loc hab
      rw [map_add, hb0, add_zero] at this
      exact this
    · intro h
      rw [eq_top_iff]; intro s _
      obtain ⟨m, hm⟩ := h s
      have hker : s - ι m ∈ loc.ker := by
        change loc (s - ι m) = 0; rw [map_sub, hm, sub_self]
      rw [show s = ι m + (s - ι m) by abel]
      exact AddSubgroup.add_mem_sup ⟨m, rfl⟩ hker
