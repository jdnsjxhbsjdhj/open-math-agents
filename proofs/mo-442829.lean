import OMAStatements.S_mo_442829

open OMA.S_mo_442829 CategoryTheory

-- Connected components are a quotient of path components, whose number is the rank of
-- zeroth singular homology (a direct sum of copies of ZMod 2), one summand of the Betti sum.
theorem OMA.solution : type_of% @OMA.S_mo_442829.main := by
  intro m p k f _ h
  refine (Cardinal.mk_le_of_surjective ZerothHomotopy.toConnectedComponents_surjective).trans (le_trans ?_ ((Cardinal.le_sum _ 0).trans h))
  classical
  simp [betti, (TopCat.singularHomology₀Iso _ _ ≪≫ ModuleCat.coprodIsoDirectSum _).toLinearEquiv.rank_eq]
