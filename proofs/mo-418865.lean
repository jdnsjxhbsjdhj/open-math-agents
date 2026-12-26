import OMAStatements.S_mo_418865

/-!
Source: https://mathoverflow.net/questions/418865
Credit: @Kay0k1

Low-degree rigidity for simply connected minimal Sullivan models. Model d on degree three generators with target the quadratic products of degree two generators. Equal dimensions of H3 (kernel) and equal quadratic relation spaces (range) force equal generator counts. No higher degree classification.
-/

open OMA.S_mo_418865

theorem OMA.solution : type_of% @OMA.S_mo_418865.main := by
  intro U V Q _ _ _ _ _ _ _ _ d e hk hr
  have hd := d.finrank_range_add_finrank_ker
  have he := e.finrank_range_add_finrank_ker
  rw [hr,hk] at hd
  exact ⟨LinearEquiv.ofFinrankEq U V (hd.symm.trans he)⟩
