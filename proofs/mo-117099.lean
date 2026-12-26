import OMAStatements.S_mo_117099
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_117099.main := by
  refine ⟨?_, ?_⟩
  · intro A B _ _ _ _ d hd pull push h
    have hd' : (d : ℚ) ≠ 0 := by
      have : d ≠ 0 := by omega
      exact_mod_cast this
    have hinj : Function.Injective pull := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have h1 := LinearMap.congr_fun h a
      simp only [LinearMap.comp_apply, ha, map_zero, LinearMap.smul_apply,
        LinearMap.id_apply] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left hd'
    refine ⟨hinj, ?_, ?_⟩
    · intro _ _
      exact LinearMap.finrank_le_finrank_of_injective hinj
    · intro hB a
      exact hinj ((hB _).trans (hB _).symm)
  · intro D P Q _ _ _ cyc res hres hex
    constructor
    · intro hQ p
      have hp : p ∈ res.ker := (AddMonoidHom.mem_ker).2 (hQ _)
      rw [← hex] at hp
      exact hp
    · intro hc q
      obtain ⟨p, rfl⟩ := hres q
      have hp : p ∈ cyc.range := hc p
      rw [hex] at hp
      exact hp
