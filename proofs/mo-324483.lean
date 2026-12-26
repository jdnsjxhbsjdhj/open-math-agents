import OMAStatements.S_mo_324483
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324483.main := by
  refine ⟨fun d n ↦ ?_, fun P₁ P₂ hP ↦ ?_⟩
  · dsimp only
    exact ⟨fun hlt m hm ↦ mul_neg_of_pos_of_neg (by omega) (by omega),
      fun heq m _ ↦ by rw [show (d : ℤ) - (n + 2) = 0 by omega, mul_zero],
      fun hgt m hm ↦ mul_pos (by omega) (by omega)⟩
  · refine ⟨⟨fun h m hm ↦ by rw [← hP m hm]; exact h m hm,
        fun h m hm ↦ by rw [hP m hm]; exact h m hm⟩,
      ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun m hm ↦ by rw [← hP m hm]; exact hC m hm⟩,
        fun ⟨C, hC⟩ ↦ ⟨C, fun m hm ↦ by rw [hP m hm]; exact hC m hm⟩⟩,
      fun r ↦ ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun m hm ↦ by rw [← hP m hm]; exact h m hm⟩,
        fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun m hm ↦ by rw [hP m hm]; exact h m hm⟩⟩⟩
