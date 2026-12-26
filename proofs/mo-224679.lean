import OMAStatements.S_mo_224679
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_224679.main := by
  intro p _ R _
  refine ⟨fun x ↦ WittVector.frobenius_verschiebung x,
    fun x y ↦ WittVector.verschiebung_mul_frobenius x y,
    fun n x ↦ WittVector.ghostComponent_frobenius n x,
    fun x ↦ ?_,
    fun n x ↦ ?_,
    fun n r ↦ by simp,
    fun k n r ↦ ?_⟩
  · rw [WittVector.ghostComponent_apply]
    simp [WittVector.verschiebung_coeff_zero]
  · exact WittVector.ghostComponent_verschiebung x n
  · simp [map_mul, map_pow, map_natCast]
