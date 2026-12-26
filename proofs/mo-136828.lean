import OMAStatements.S_mo_136828

theorem OMA.solution : type_of% @OMA.S_mo_136828.main := by
  intro M X _ _ p τ S T C _ o c k i _ f _ s m n d q
  obtain ⟨b, g⟩ := n.1.image τ
  have B := d.subset_compl_left
  refine ⟨⟨b, B g⟩, fun u v U V H P Q => ?_⟩
  by_contra h
  wlog E : ¬(τ '' T ∩ v).Nonempty generalizing u v
  · exact this v u V U (Set.union_comm u v ▸ H) Q P (Set.inter_comm u v ▸ h) fun F =>
      h ((n.2.image τ k.continuousOn u v U V (B.trans H) F (of_not_not E)).mono
        (Set.inter_subset_inter_left _ B))
  have F : τ '' T ⊆ u := fun y R => Or.resolve_right (H (B R)) fun e => E ⟨y, R, e⟩
  obtain ⟨x, r, j⟩ := Q
  obtain ⟨z, -, ⟨G, a⟩, e | ⟨D, J⟩⟩ := C.2 _ _ (U.sdiff m) (V.union ((U.sdiff m).preimage k))
    (fun w _ => (em (w ∈ T)).elim (fun R => Or.inr (Or.inr ⟨F ⟨w, R, rfl⟩, B ⟨w, R, rfl⟩⟩))
      fun R => Or.imp (⟨·, R⟩) Or.inl (H R))
    ⟨b, trivial, F g, B g⟩ ⟨x, trivial, Or.inl j⟩
  · exact h ⟨z, a, G, e⟩
  obtain ⟨y, e, R⟩ : p z ∈ p '' v := s.2.subset_of_closure_inter_subset (o _ V)
    ⟨p x, fun R => Or.elim (q.le R) r fun R => E ⟨x, R, j⟩, x, j, rfl⟩
    (fun _ ⟨R, W⟩ => by
      obtain ⟨z, Z, rfl⟩ := c.closure_image_subset _ R
      have a : z ∉ T := fun a => W (q.ge (Or.inl a))
      refine ⟨z, Or.resolve_left (H a) fun G => ?_, rfl⟩
      obtain ⟨y, ⟨K, L⟩, N⟩ := mem_closure_iff.1 Z _ (U.sdiff m) ⟨G, a⟩
      exact h ⟨y, L, K, N⟩)
    fun R => Or.elim (q.le R) a fun ⟨t, R, e⟩ => J (by rwa [← e, i])
  rcases f y z R with rfl | rfl <;> exact h ⟨_, ‹_›, ‹_›, e⟩
