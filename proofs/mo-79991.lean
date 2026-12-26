import OMAStatements.S_mo_79991

/-!
Source: https://mathoverflow.net/questions/79991
Credit: @Kay0k1

For an inertia diffeomorphism f modeled as an equivalence of underlying types, correction to identity on fundamental groups is possible exactly when the inverse induced automorphism is realized by an allowed self-map. Assumes composition law; no exotic sphere constructed.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_79991.main := by
  intro _ _ _ _ _ _ _ _ h
  exact exists_congr fun g ↦ and_congr_right fun hg ↦ by rw [h g hg, mul_eq_one_iff_eq_inv]
