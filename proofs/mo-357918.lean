import OMAStatements.S_mo_357918

theorem OMA.solution : type_of% @OMA.S_mo_357918.main := by
  intro n H hH
  constructor
  · intro h
    have g (v w) (q : (v, w) ∈ H) : (w, 0) ∈ H ∧ (0, v) ∈ H :=
      ⟨by simpa using H.sub_mem q (h 1 0 1 1 (by simp) v w q),
        by simpa using H.sub_mem q (h 1 1 0 1 (by simp) v w q)⟩
    refine ⟨H.comap (AddMonoidHom.inl (Fin n → ℝ) (Fin n → ℝ)), hH.preimage (continuous_id.prodMk continuous_const), ?_⟩
    ext ⟨v, w⟩
    exact ⟨fun q => ⟨(g 0 v (g v w q).2).1, (g v w q).1⟩,
      fun ⟨p, r⟩ => by simpa using H.add_mem p (g w 0 r).2⟩
  · rintro ⟨K, _, rfl⟩ a b c d _ v w ⟨p, q⟩
    refine ⟨?_, ?_⟩ <;> apply K.sub_mem <;> apply K.zsmul_mem <;> assumption
