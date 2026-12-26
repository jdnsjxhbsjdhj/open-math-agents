import OMAStatements.S_mo_244784
import Mathlib

open OMA.S_mo_244784 in
theorem OMA.solution : type_of% @OMA.S_mo_244784.main := by
  refine ⟨by decide, ⟨by decide, by decide, by decide⟩, ⟨by decide, ?_, ?_, ?_⟩,
    ⟨by decide, ?_⟩, ?_⟩
  · intro x y
    simp only [diagRes, roc2x2Add, roc2Add, ROC2.mk.injEq]
    constructor <;> ring
  · intro x y
    simp only [diagRes, roc2x2Mul, roc2Mul, ROC2.mk.injEq]
    constructor <;> ring
  · intro x
    simp only [diagRes, dimC2, dimC2x2]
    ring
  · intro n x
    refine ⟨?_, rfl, ?_, ?_⟩
    · simp only [dimC2, loopTwistPow]
      ring
    · simp [loopTwistPow]
    · intro m
      simp only [loopTwistPow, ROC2.mk.injEq]
      constructor <;> ring
  · intro G M _ _ χ ρ h1 hmul
    refine ⟨?_, ?_, ?_⟩
    · intro m
      simp [twistAction, h1]
    · intro g h m
      simp only [twistAction, map_mul, Units.val_mul, hmul, map_zsmul, mul_smul]
    · intro χ₁ χ₂ g m
      simp only [twistAction, MonoidHom.mul_apply, Units.val_mul, mul_smul]
