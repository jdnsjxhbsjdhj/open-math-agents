import OMAStatements.S_mo_58146
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_58146.main := by
  constructor
  · intro C le0 ge0 Hom0 d hle hge horth
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n X h
      rw [show n + 1 + d = (n + d) + 1 by ring]
      exact hle (n + d) X h
    · intro n X h
      rw [show n - 1 + d = (n + d) - 1 by ring]
      exact hge (n + d) X h
    · intro n X Y hx hy
      rw [show n + 1 + d = (n + d) + 1 by ring] at hy
      exact horth (n + d) X Y hx hy
    · intro n X
      rw [sub_add_cancel]
    · intro n X
      rw [sub_add_cancel]
  · intro s d
    omega
