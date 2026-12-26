import OMAStatements.S_mo_65709
import Mathlib

open OMA.S_mo_65709 in
theorem OMA.solution : type_of% @OMA.S_mo_65709.main := by
  intro g s K2 e chi hg
  dsimp only
  refine ⟨fun h => by linarith, fun harak hK2 => ?_, fun hg2 hs3 harak => ?_⟩
  · nlinarith
  · subst hg2; subst hs3
    exact ⟨by linarith, fun hhor => ⟨by linarith, by linarith⟩⟩
