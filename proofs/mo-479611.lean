import OMAStatements.S_mo_479611
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479611.main := by
  intro G _ q v hv hpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c; rw [add_mul, zpow_add]
  · intro a b c; rw [mul_add, zpow_add]
  · intro a
    constructor
    · intro h
      have := h 1
      rw [mul_one, hv] at this
      nlinarith
    · rintro rfl b; rw [zero_mul, hv 0, zero_mul]
  · intro b
    constructor
    · intro h
      have := h 1
      rw [one_mul, hv] at this
      nlinarith
    · rintro rfl a; rw [mul_zero, hv 0, zero_mul]
