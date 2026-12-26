import OMAStatements.S_mo_383816
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_383816.main := by
  constructor
  · intro K A B C _ _ _ _ _ _ _ _ _ _ f g hf hg hex
    have hrank := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.mpr hg, finrank_top, ← hex, LinearMap.finrank_range_of_inj hf] at hrank
    omega
  · dsimp only
    refine ⟨rfl, rfl, fun d b ↦ by cases b <;> simp <;> omega, fun d b ↦ by cases b <;> simp <;> omega⟩
