import OMAStatements.S_mo_334325
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334325.main := by
  intro ι J hJ
  rintro ⟨L, hL⟩
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact hL v (fun i => by rw [hJ i]; rfl) hv
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simp at h
