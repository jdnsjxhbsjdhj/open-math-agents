import OMAStatements.S_mo_301173
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301173.main := by
  refine ⟨?_, ⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  · intro n X Xv _ _ p a av h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      rfl
    · ext i j
      rfl
    · intro i x
      simp only [OMA.S_mo_301173.refl, map_sub, map_zsmul, AddMonoidHom.sub_apply, AddMonoidHom.zsmul_apply, h i, smul_eq_mul]
      module
    · intro i y
      simp only [OMA.S_mo_301173.dualRefl, map_sub, map_zsmul, h i, smul_eq_mul]
      module
    · intro i x y
      simp only [OMA.S_mo_301173.refl, OMA.S_mo_301173.dualRefl, map_sub, map_zsmul, AddMonoidHom.sub_apply, AddMonoidHom.zsmul_apply, h i, smul_eq_mul]
      ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨fun w hw => hw.1, fun hs => ?_⟩
      have h1 := hs (show (1 : ℤ) ∈ {w : ℤ | 0 ≤ w} by simp)
      exact absurd h1.2 (by decide)
    · intro w hw
      exact ⟨fun h => h.2.two_dvd, fun h => ⟨hw, even_iff_two_dvd.mpr h⟩⟩
    · simp
    · intro h
      exact absurd h.2 (by decide)
