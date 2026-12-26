import OMAStatements.S_mo_307010

theorem OMA.solution : type_of% @OMA.S_mo_307010.main := by
  refine ⟨fun U V _ _ _ _ _ _ res h => ?_, ⟨by simp [Matrix.det_fin_two], fun a b h1 h2 ↦ ⟨by linarith, by linarith⟩, fun ⟨q, h1, h2⟩ ↦ by linarith⟩, fun d h => by omega, fun α _ U h => ?_⟩
  · by_contra! g
    exact h.not_ge (LinearMap.finrank_le_finrank_of_surjective g)
  · by_contra! g
    exact not_countable_iff.2 ‹_› (Set.countable_univ_iff.1 ((Set.countable_iUnion fun n => (h n).countable).mono fun x _ => Set.mem_iUnion.2 (g x)))
