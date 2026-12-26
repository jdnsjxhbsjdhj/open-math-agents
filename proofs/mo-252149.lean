import OMAStatements.S_mo_252149
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_252149.main := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro g₁ g₂ n₁ n₂ h1 h2
    refine ⟨by omega, by omega, by omega⟩
  · intro g n h
    refine ⟨by omega, by omega, by omega⟩
  · intro g n h
    refine ⟨by omega, ?_⟩
    constructor
    · intro h0; omega
    · rintro ⟨rfl, rfl⟩; norm_num
