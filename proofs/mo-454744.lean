import OMAStatements.S_mo_454744
import Mathlib

open OMA.S_mo_454744 in
theorem OMA.solution : type_of% @OMA.S_mo_454744.main := by
  have h (a b c) : (evenGram a b c).det = 4 * a * c - b ^ 2 := by simp [evenGram]; ring
  refine ⟨by decide, fun a b c ↦ by obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' b <;> simp [h] <;> ring_nf <;> omega, fun a b c g r ↦ ⟨?_, ?_, ?_, by simp [r]⟩, fun m n _ _ ↦ by simp [h]; exact ⟨by omega, fun q g r e ↦ q (by simpa [r, h] using congrArg Matrix.det e)⟩⟩
  ext
  all_goals simp [Matrix.mul_apply, evenGram, parity_simps]; grind
