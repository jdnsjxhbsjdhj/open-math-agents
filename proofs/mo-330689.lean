import OMAStatements.S_mo_330689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330689.main := by
  intro K V _ _ _ _ F Fbar
  constructor
  · constructor
    · intro hcomp
      refine ⟨hcomp.inf_eq_bot, ?_⟩
      have h := Submodule.finrank_sup_add_finrank_inf_eq F Fbar
      rw [hcomp.sup_eq_top, hcomp.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
      exact h.symm
    · rintro ⟨hinf, hdim⟩
      refine ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr ?_⟩
      have h := Submodule.finrank_sup_add_finrank_inf_eq F Fbar
      rw [hinf, finrank_bot, add_zero] at h
      exact Submodule.eq_top_of_finrank_eq (h.trans hdim)
  · intro hcomp
    let e : (↥F × ↥Fbar) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl F Fbar hcomp
    refine ⟨⟨e.symm⟩, fun v ↦ ?_⟩
    refine ⟨e.symm v, ?_, ?_⟩
    · exact e.apply_symm_apply v
    · intro p hp
      exact e.injective (hp.trans (e.apply_symm_apply v).symm)
