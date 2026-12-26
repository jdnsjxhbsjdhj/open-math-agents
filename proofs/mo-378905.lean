import OMAStatements.S_mo_378905
import Mathlib

open OMA.S_mo_378905

theorem OMA.solution : type_of% @OMA.S_mo_378905.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S _ _ Z deg hlc s t
    exact hlc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ s) (Set.mem_univ t)
  · intro R _ _ _ K _ d
    have hR : Module.finrank R (Fin d → R) = d := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hK : Module.finrank K (Fin d → K) = d := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact ⟨hR, hK, hR.trans hK.symm⟩
  · intro m D d
    unfold vdimHyp
    refine ⟨fun hD => by subst hD; exact ⟨by ring, by omega⟩, by ring⟩
