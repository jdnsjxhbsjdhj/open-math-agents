import OMAStatements.S_mo_461026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_461026.main := by
  refine ⟨by decide, ?_, ?_⟩
  · intro d hd hdvd
    have h7 : 7 ≤ d := Nat.le_of_dvd (by omega) hdvd
    exact ⟨h7, by omega, by omega⟩
  · intro d k hd hk
    have hpos : 0 < d * k := Nat.mul_pos hd hk
    exact ⟨by ring, by omega⟩
