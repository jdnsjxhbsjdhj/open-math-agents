import OMAStatements.S_mo_371880
import Mathlib

open OMA.S_mo_371880

theorem OMA.solution : type_of% @OMA.S_mo_371880.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ χ O F hOO
    have hl : χ O (leftMut χ O F) = 0 := by
      unfold leftMut
      simp [map_sub, map_zsmul, hOO]
    have hr : χ (rightMut χ O F) O = 0 := by
      unfold rightMut
      simp [map_sub, map_zsmul, hOO]
    refine ⟨hl, hr, ?_, ?_⟩
    · unfold leftMut at hl ⊢
      rw [hl, zero_zsmul, sub_zero]
    · unfold rightMut at hr ⊢
      rw [hr, zero_zsmul, sub_zero]
  · intro V _ χ E O F hEE hOO hOE
    dsimp only
    have hlO : χ O (leftMut χ O F) = 0 := by
      unfold leftMut
      simp [map_sub, map_zsmul, hOO]
    refine ⟨?_, ?_⟩
    · unfold leftMut
      simp [map_sub, map_zsmul, hOE, hOO]
    · unfold leftMut
      simp [map_sub, map_zsmul, hEE]
  · dsimp only
    unfold hrrGM chMul chDual
    norm_num
