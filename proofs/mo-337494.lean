import OMAStatements.S_mo_337494

theorem OMA.solution : type_of% @OMA.S_mo_337494.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Compact Hausdorff stability under subquotients
    intro B _ _ _ _ _ _ N K hN hK
    haveI : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
    have hKsub : IsClosed (K.addSubgroupOf N : Set N) := hK.preimage continuous_subtype_val
    haveI : CompactSpace (N ⧸ K.addSubgroupOf N) :=
      Quotient.compactSpace
    have hT2 : T2Space (N ⧸ K.addSubgroupOf N) := by
      let H : AddSubgroup N := K.addSubgroupOf N
      haveI : ContinuousAdd N :=
        ⟨continuous_induced_rng.mpr ((continuous_subtype_val.comp continuous_fst).add
          (continuous_subtype_val.comp continuous_snd))⟩
      have hq : IsOpenQuotientMap (QuotientAddGroup.mk : N → N ⧸ H) :=
        QuotientAddGroup.isOpenQuotientMap_mk
      have hq2 : IsOpenQuotientMap (Prod.map (QuotientAddGroup.mk : N → N ⧸ H)
          (QuotientAddGroup.mk : N → N ⧸ H)) := hq.prodMap hq
      rw [t2_iff_isClosed_diagonal]
      rw [← hq2.isQuotientMap.isClosed_preimage]
      have hpre : (Prod.map (QuotientAddGroup.mk : N → N ⧸ H)
            (QuotientAddGroup.mk : N → N ⧸ H)) ⁻¹' Set.diagonal (N ⧸ H) =
          (fun p : N × N => p.1 - p.2) ⁻¹' (H : Set N) := by
        ext ⟨a, b⟩
        simp only [Set.mem_preimage, Prod.map_apply, Set.mem_diagonal_iff, SetLike.mem_coe]
        rw [QuotientAddGroup.eq, neg_add_eq_sub]
        exact ⟨fun h => by simpa [neg_sub] using H.neg_mem h,
               fun h => by simpa [neg_sub] using H.neg_mem h⟩
      rw [hpre]
      have hsub : Continuous (fun p : N × N => p.1 - p.2) := by
        refine continuous_induced_rng.mpr ?_
        change Continuous (fun p : N × N => p.1.1 - p.2.1)
        simp_rw [sub_eq_add_neg]
        exact (continuous_subtype_val.comp continuous_fst).add
          (continuous_neg.comp (continuous_subtype_val.comp continuous_snd))
      exact hKsub.preimage hsub
    exact ⟨inferInstance, hT2⟩
  · -- Part 2: Poincare-retract / idempotent splitting
    intro A B _ _ i p hpi
    dsimp only
    set e : B →+ B := i.comp p
    set f : B →+ B := AddMonoidHom.id B - e
    have hee : e.comp e = e := by
      ext b
      change i (p (i (p b))) = i (p b)
      have := DFunLike.congr_fun hpi (p b)
      simpa using congr_arg i this
    have hrange_ker : e.range = f.ker := by
      ext b
      constructor
      · rintro ⟨x, rfl⟩
        change e x - e (e x) = 0
        have : e (e x) = e x := DFunLike.congr_fun hee x
        rw [this, sub_self]
      · intro hb
        have hfb : b - e b = 0 := hb
        refine ⟨b, ?_⟩
        exact (sub_eq_zero.mp hfb).symm
    have hinf : e.range ⊓ f.range = ⊥ := by
      ext b
      simp only [AddSubgroup.mem_inf, AddSubgroup.mem_bot]
      constructor
      · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
        have h1 : e (f y) = 0 := by
          change e (y - e y) = 0
          rw [map_sub]
          have : e (e y) = e y := DFunLike.congr_fun hee y
          rw [this, sub_self]
        rw [hy] at h1
        have h2 : e (e x) = e x := DFunLike.congr_fun hee x
        rw [← h2, h1]
      · rintro rfl
        exact ⟨⟨0, map_zero e⟩, ⟨0, map_zero f⟩⟩
    have hsup : e.range ⊔ f.range = ⊤ := by
      rw [eq_top_iff]
      intro b _
      have hb : e b + f b = b := by
        change e b + (b - e b) = b
        abel
      rw [← hb]
      exact AddSubgroup.add_mem_sup ⟨b, rfl⟩ ⟨b, rfl⟩
    let iso : A ≃+ e.range :=
      { toFun := fun a => ⟨i a, ⟨i a, by
          change i (p (i a)) = i a
          have := DFunLike.congr_fun hpi a
          simpa using congr_arg i this⟩⟩
        invFun := fun b => p b.1
        left_inv := fun a => DFunLike.congr_fun hpi a
        right_inv := fun ⟨b, ⟨x, hx⟩⟩ => by
          ext
          change i (p b) = b
          rw [← hx]
          exact DFunLike.congr_fun hee x
        map_add' := fun a b => by
          ext
          exact map_add i a b }
    exact ⟨hee, hrange_ker, hinf, hsup, ⟨iso⟩⟩
  · -- Part 3: Closed and compact range of continuous idempotent retract
    intro A B _ _ _ _ _ _ i p hi hp hpi
    have hclosed : IsClosed ((i.comp p).range : Set B) := by
      have heq : ((i.comp p).range : Set B) = {b : B | i (p b) = b} := by
        ext b
        constructor
        · rintro ⟨x, rfl⟩
          change i (p (i (p x))) = i (p x)
          have := DFunLike.congr_fun hpi (p x)
          simpa using congr_arg i this
        · intro hb
          exact ⟨b, hb⟩
      rw [heq]
      exact isClosed_eq (hi.comp hp) continuous_id
    exact ⟨hclosed, hclosed.isCompact⟩
  · -- Part 4: Trivial inertia action descends to subquotients
    intro I B _ _ _ N K htriv
    refine ⟨fun σ b hb => by rwa [htriv σ b],
            fun σ b hb => by rwa [htriv σ b],
            fun σ n => ?_⟩
    congr 1
    ext
    exact htriv σ n.1
