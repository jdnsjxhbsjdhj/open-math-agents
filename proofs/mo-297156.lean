import OMAStatements.S_mo_297156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_297156.main := by
  constructor
  · intro P _ _
    constructor
    · exact Algebra.GrothendieckAddGroup.of_injective
    · intro G _ f
      refine ⟨Algebra.GrothendieckAddGroup.lift f, ?_, ?_⟩
      · exact (Algebra.GrothendieckAddGroup.lift (M := P) (G := G)).symm_apply_apply f
      · intro g hg
        apply (Algebra.GrothendieckAddGroup.lift (M := P) (G := G)).symm.injective
        rw [Equiv.symm_apply_apply]
        exact hg
  · intro K _
    constructor
    · intro n
      refine ⟨⟨LaurentPolynomial.T n, LaurentPolynomial.T (-n), ?_, ?_⟩, rfl⟩
      · rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
      · rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    · intro f
      constructor
      · rintro ⟨hneg, hpos⟩
        refine ⟨f.coeff 0, ?_⟩
        ext n
        by_cases hn : n = 0
        · subst hn; simp
        · rcases lt_or_gt_of_ne hn with hlt | hgt
          · simp [hneg n hlt, hn]
          · simp [hpos n hgt, hn]
      · rintro ⟨a, rfl⟩
        exact ⟨fun n hn ↦ by simp [hn.ne],
               fun n hn ↦ by simp [hn.ne']⟩
