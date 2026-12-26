import OMAStatements.S_mo_431674
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431674.main := by
  intro R G M _ _ _ _ _ _
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro c ⟨m, hm⟩ g h
    rw [hm (g * h), hm g, hm h, mul_smul, smul_sub]
    abel
  · intro c hc
    have h1 := hc 1 1
    simp only [mul_one, one_smul] at h1
    exact add_right_cancel (b := c 1) (by simpa using h1.symm)
  · intro htriv
    refine ⟨?_, ?_, ?_⟩
    · ext m; simp [htriv]
    · ext c
      constructor
      · rintro ⟨m, hm⟩; funext g; rw [hm g, htriv g m, sub_self]; rfl
      · rintro rfl; exact ⟨0, fun g ↦ by simp⟩
    · ext c
      change (∀ g h : G, c (g * h) = c g + g • c h) ↔ ∀ g h : G, c (g * h) = c g + c h
      simp only [htriv]
  · constructor
    · ext m
      simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, LinearMap.coe_mk, AddHom.coe_mk,
        sub_eq_zero]
      rfl
    · ext c
      simp only [LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk, funext_iff]
      constructor
      · rintro ⟨m, hm⟩; exact ⟨m, fun g ↦ (hm g).symm⟩
      · rintro ⟨m, hm⟩; exact ⟨m, fun g ↦ (hm g).symm⟩
