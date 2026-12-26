import OMAReductions.R_mo_289562_R1
import Mathlib

-- Credit: @bigdegenenergy

open CategoryTheory OMA.S_mo_289562 in
theorem OMA.solution : OMA.R_mo_289562_R1.H3 := by
  intro R _ _ _ h
  have := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  simp [projDim, leftGlobalDim] at h ⊢
  have : IsSemisimpleRing R := by
    refine .of_sSup_simples_eq_top (not_not.1 fun hne => ?_)
    obtain ⟨M, hM, hTM⟩ := Ideal.exists_le_maximal _ hne
    have := isSimpleModule_iff_isCoatom.2 hM.out
    have := IsSimpleModule.nontrivial R (R ⧸ M)
    have := (IsProjective.iff_projective _).2 (projective_iff_subsingleton_ext_one.2 fun N =>
      not_nontrivial_iff_subsingleton.1 (mt (h (R ⧸ M) N 1) one_ne_zero))
    obtain ⟨f, hf⟩ := Module.projective_lifting_property M.mkQ .id M.mkQ_surjective
    exact one_ne_zero (hf.symm.trans (LinearMap.range_le_ker_iff.1 ((hTM.trans' (le_sSup
      (IsSimpleModule.congr (LinearEquiv.ofInjective f
        (LinearMap.injective_of_comp_eq_id _ _ hf)).symm))).trans M.ker_mkQ.ge)))
  rintro X N (_ | k) _
  · rfl
  have := Module.projective_of_isSemisimpleRing R X
  exact (not_subsingleton _ (Abelian.Ext.subsingleton_of_projective X N k)).elim
