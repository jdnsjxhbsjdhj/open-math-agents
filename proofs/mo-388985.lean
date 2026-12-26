import OMAStatements.S_mo_388985

open OMA.S_mo_388985

theorem OMA.solution : type_of% @OMA.S_mo_388985.main := by
  rintro W hW hs hstar A V hA hV F Je Jm ⟨hFA, hFV⟩ ⟨hJm, hJe⟩
  have closed (U : KForm 1) (hU : ContDiffOn ℝ 2 U W) (p : Pt) (hp : p ∈ W) :
      extDerivWithin (extDerivWithin U W) W p = 0 :=
    extDerivWithin_extDerivWithin_apply (hU p hp) (by simp)
      hW.uniqueDiffOn (subset_closure (by rwa [hW.interior_eq])) hp
  have hdualField : Set.EqOn (fun p => hs p (F p))
      (fun p => (-1 : ℝ) • extDerivWithin V W p) W :=
    fun p hp => by simp [hFV p hp, hstar p hp]
  constructor <;> intro p hp
  · rw [← hJe p hp, extDerivWithin_congr' hdualField hp,
      extDerivWithin_fun_smul _ _ (hW.uniqueDiffWithinAt hp), closed V hV p hp, smul_zero]
  · rw [← hJm p hp, extDerivWithin_congr' hFA hp, closed A hA p hp]
