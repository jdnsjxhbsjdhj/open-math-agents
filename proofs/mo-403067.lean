import OMAStatements.S_mo_403067
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403067.main := by
  refine ⟨fun r g hr hg ↦ ?_, fun g hg ↦ by omega, by decide⟩
  have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r hr
  have hle : g ≤ r ^ 2 * (g - 1) + 1 := by
    have := Nat.mul_le_mul_right (g - 1) hr2; omega
  zify [hr2, show 1 ≤ g by omega, hle]
  ring
