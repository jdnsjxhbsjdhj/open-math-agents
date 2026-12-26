import OMAStatements.S_mo_294064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_294064.main := by
  constructor
  · intro H_dR H_et A G _ _ _ _ _ _ ρA ρG Hdg imB c
    let AHC : Submodule ℚ H_dR :=
      { carrier := {x | x ∈ Hdg ∧ ∀ a : A, ρA a x ∈ Hdg}
        add_mem' := fun hx hy ↦ ⟨Hdg.add_mem hx.1 hy.1, fun a ↦ by
          rw [map_add]; exact Hdg.add_mem (hx.2 a) (hy.2 a)⟩
        zero_mem' := ⟨Hdg.zero_mem, fun a ↦ by rw [map_zero]; exact Hdg.zero_mem⟩
        smul_mem' := fun r _ hx ↦ ⟨Hdg.smul_mem r hx.1, fun a ↦ by
          rw [map_smul]; exact Hdg.smul_mem r (hx.2 a)⟩ }
    let AHD : Submodule ℚ H_dR :=
      { carrier := {x | x ∈ AHC ∧ c x ∈ imB ∧ ∀ g : G, ρG g (c x) = c x}
        add_mem' := fun hx hy ↦ ⟨AHC.add_mem hx.1 hy.1,
          by rw [map_add]; exact imB.add_mem hx.2.1 hy.2.1,
          fun g ↦ by rw [map_add, map_add, hx.2.2 g, hy.2.2 g]⟩
        zero_mem' := ⟨AHC.zero_mem, by rw [map_zero]; exact imB.zero_mem,
          fun g ↦ by rw [map_zero, map_zero]⟩
        smul_mem' := fun r _ hx ↦ ⟨AHC.smul_mem r hx.1,
          by rw [map_smul]; exact imB.smul_mem r hx.2.1,
          fun g ↦ by rw [map_smul, map_smul, hx.2.2 g]⟩ }
    refine ⟨AHC, AHD, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl,
      fun _ hx ↦ hx.1, fun _ hx ↦ hx.1, fun hpres ↦ ?_⟩
    ext x; exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun a ↦ hpres a x hx⟩⟩
  · let ρG : Multiplicative (ZMod 2) →* Module.End ℚ ℚ :=
      { toFun := fun g ↦ if g = 1 then LinearMap.id else -LinearMap.id
        map_one' := by simp; rfl
        map_mul' := fun a b ↦ by
          ext
          have ha : Multiplicative.toAdd a = 0 ∨ Multiplicative.toAdd a = 1 := by
            generalize Multiplicative.toAdd a = x
            fin_cases x
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hb : Multiplicative.toAdd b = 0 ∨ Multiplicative.toAdd b = 1 := by
            generalize Multiplicative.toAdd b = x
            fin_cases x
            · exact Or.inl rfl
            · exact Or.inr rfl
          have h1 : ∀ u : Multiplicative (ZMod 2), u = 1 ↔ Multiplicative.toAdd u = 0 :=
            fun u ↦ ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by rw [← ofAdd_toAdd u, h]; rfl⟩
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · have ha1 : a = 1 := (h1 a).mpr ha
            have hb1 : b = 1 := (h1 b).mpr hb
            simp [ha1, hb1]
          · have ha1 : a = 1 := (h1 a).mpr ha
            have hb1 : b ≠ 1 := fun h ↦ h10 (hb.symm.trans ((h1 b).mp h))
            simp [ha1, hb1]
          · have ha1 : a ≠ 1 := fun h ↦ h10 (ha.symm.trans ((h1 a).mp h))
            have hb1 : b = 1 := (h1 b).mpr hb
            simp [ha1, hb1]
          · have ha1 : a ≠ 1 := fun h ↦ h10 (ha.symm.trans ((h1 a).mp h))
            have hb1 : b ≠ 1 := fun h ↦ h10 (hb.symm.trans ((h1 b).mp h))
            have hab1 : a * b = 1 := (h1 (a * b)).mpr (by rw [toAdd_mul, ha, hb, h11])
            simp [ha1, hb1, hab1] }
    refine ⟨ρG, fun g hg ↦ by simp [ρG, hg], fun x hx ↦ ?_⟩
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := fun h ↦
      (by decide : (1 : ZMod 2) ≠ 0) (by simpa using congrArg Multiplicative.toAdd h)
    have h := hx (Multiplicative.ofAdd (1 : ZMod 2))
    simp [ρG, hne] at h
    linarith
