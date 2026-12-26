import OMAStatements.S_mo_52775
import Mathlib

open OMA.S_mo_52775

theorem OMA.solution : type_of% @OMA.S_mo_52775.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0 h1 h2
    exact ⟨by ring, fun h => by omega, fun h1' h2' => by omega,
      fun h0' h2' => ⟨by omega, by omega⟩⟩
  · intro r d g
    unfold curveStackDim
    exact ⟨by ring, by ring, by ring, by ring⟩
  · intro r c1sq c2 chiO
    simp only [expDimStack, chiEndSurf, ch2End, bogDisc]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · intro r c1sq c2 c1L Lsq chiO
    simp only [expDimStack, chiEndSurf, ch2End, bogDisc]
    exact ⟨by ring, by ring, by ring⟩
  · intro n
    unfold expDimStack chiEndSurf ch2End
    exact ⟨by ring, by ring⟩
