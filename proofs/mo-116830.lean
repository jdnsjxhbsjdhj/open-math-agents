import OMAStatements.S_mo_116830

open OMA.S_mo_116830 Set

theorem OMA.solution : type_of% @OMA.S_mo_116830.main := by
  intro X Y V W _ _ _ _ _ _ _ _ f A hf hA
  have : ProperSpace W := FiniteDimensional.proper ℝ W
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  refine ⟨?_, ?_⟩
  · intro C hC hconic
    have hg : Continuous (fun p : C => (p.1.1, A p.1.1 p.1.2)) := by fun_prop
    constructor
    · intro hp x w hxw h0
      by_contra hw
      have hK := hp.isCompact_preimage (isCompact_singleton (x := (x, (0 : V))))
      have hK' : IsCompact ((fun p : C => p.1.2) '' ((fun p : C => (p.1.1, A p.1.1 p.1.2)) ⁻¹' {(x, (0 : V))})) :=
        hK.image (by fun_prop)
      obtain ⟨M, hM⟩ := hK'.isBounded.exists_norm_le
      have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
      set t : ℝ := (|M| + 1) / ‖w‖ with ht
      have ht0 : 0 ≤ t := by positivity
      have hmem : t • w ∈ (fun p : C => p.1.2) '' ((fun p : C => (p.1.1, A p.1.1 p.1.2)) ⁻¹' {(x, (0 : V))}) := by
        refine ⟨⟨(x, t • w), hconic x w hxw t ht0⟩, ?_, rfl⟩
        simp [h0]
      have := hM _ hmem
      rw [norm_smul, Real.norm_of_nonneg ht0, ht, div_mul_cancel₀ _ hw'.ne'] at this
      linarith [le_abs_self M]
    · intro hker
      rw [isProperMap_iff_isCompact_preimage]
      refine ⟨hg, fun K hK => ?_⟩
      set K1 := Prod.fst '' K with hK1
      have hK1c : IsCompact K1 := hK.image continuous_fst
      obtain ⟨M, hM⟩ := (hK.image continuous_snd).isBounded.exists_norm_le
      set S : Set (X × W) := (K1 ×ˢ Metric.sphere (0 : W) 1) ∩ C with hS
      have hSc : IsCompact S := (hK1c.prod (isCompact_sphere _ _)).inter_right hC
      have hφ : Continuous (fun p : X × W => ‖A p.1 p.2‖) := by fun_prop
      have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ S, δ ≤ ‖A p.1 p.2‖ := by
        rcases S.eq_empty_or_nonempty with h | h
        · exact ⟨1, one_pos, by simp [h]⟩
        · obtain ⟨q, hq, hmin⟩ := hSc.exists_isMinOn h hφ.continuousOn
          refine ⟨‖A q.1 q.2‖, ?_, fun p hp => hmin hp⟩
          rw [norm_pos_iff]
          intro h0
          have := hker q.1 q.2 hq.2 h0
          have h1 := hq.1.2
          simp [this] at h1
      obtain ⟨δ, hδ0, hδ⟩ := hδ
      have hbig : IsCompact ((K1 ×ˢ Metric.closedBall (0 : W) (M / δ)) ∩ C) :=
        (hK1c.prod (isCompact_closedBall _ _)).inter_right hC
      have hbig' : IsCompact ((Subtype.val : C → X × W) ⁻¹' (K1 ×ˢ Metric.closedBall (0 : W) (M / δ))) := by
        rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_comm]
        exact hbig
      refine hbig'.of_isClosed_subset (hK.isClosed.preimage hg) ?_
      rintro ⟨⟨x, w⟩, hxw⟩ hp
      have hx : x ∈ K1 := ⟨_, hp, rfl⟩
      have hAw : ‖A x w‖ ≤ M := hM _ ⟨_, hp, rfl⟩
      refine ⟨hx, ?_⟩
      rw [mem_closedBall_zero_iff, le_div_iff₀ hδ0]
      change ‖w‖ * δ ≤ M
      by_cases hw : w = 0
      · subst hw
        simpa using le_trans (norm_nonneg _) hAw
      have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hu : (x, ‖w‖⁻¹ • w) ∈ S := by
        refine ⟨⟨hx, ?_⟩, hconic x w hxw _ (by positivity)⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'.ne']
      have := hδ _ hu
      rw [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ hw'] at this
      linarith
  · intro L hL hconic
    set P : Set (X × W) := {p : X × W | (p.1, A p.1 p.2) ∈ L} with hP
    set S : Set X := {x : X | (x, (0 : V)) ∈ L} with hS
    have hPc : IsClosed P := hL.preimage (f := fun p : X × W => (p.1, A p.1 p.2)) (by fun_prop)
    have hSc : IsClosed S := hL.preimage (f := fun x : X => (x, (0 : V))) (by fun_prop)
    have hsupp : ∀ x w, (x, w) ∈ P → x ∈ S := by
      intro x w h
      have := hconic x _ h 0 le_rfl
      simpa [hS] using this
    have hg : Continuous (fun p : P => (f p.1.1, p.1.2)) := by fun_prop
    have hfS : Continuous (fun x : S => f x.1) := by fun_prop
    constructor
    · intro hp
      rw [isProperMap_iff_isCompact_preimage]
      refine ⟨hfS, fun K hK => ?_⟩
      have h1 := hp.isCompact_preimage (hK.prod (isCompact_singleton (x := (0 : W))))
      have h2 := h1.image (show Continuous (fun p : P => p.1.1) by fun_prop)
      rw [Subtype.isCompact_iff]
      convert h2 using 1
      ext x
      constructor
      · rintro ⟨⟨y, hy⟩, hyK, rfl⟩
        refine ⟨⟨(y, 0), ?_⟩, ⟨hyK, rfl⟩, rfl⟩
        change (y, A y 0) ∈ L
        rw [map_zero]
        exact hy
      · rintro ⟨⟨⟨y, w⟩, hy⟩, hyK, rfl⟩
        exact ⟨⟨y, hsupp y w hy⟩, hyK.1, rfl⟩
    · intro hp
      rw [isProperMap_iff_isCompact_preimage]
      refine ⟨hg, fun K hK => ?_⟩
      have h1 := hp.isCompact_preimage (hK.image continuous_fst)
      have h2 : IsCompact ((Subtype.val : S → X) '' ((fun x : S => f x.1) ⁻¹' (Prod.fst '' K))) :=
        h1.image continuous_subtype_val
      have h3 := (h2.prod (hK.image continuous_snd)).inter_right hPc
      have h4 : IsCompact ((Subtype.val : P → X × W) ⁻¹'
          (((Subtype.val : S → X) '' ((fun x : S => f x.1) ⁻¹' (Prod.fst '' K))) ×ˢ (Prod.snd '' K))) := by
        rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_comm]
        exact h3
      refine h4.of_isClosed_subset (hK.isClosed.preimage hg) ?_
      rintro ⟨⟨x, w⟩, hxw⟩ h
      exact ⟨⟨⟨x, hsupp x w hxw⟩, ⟨_, h, rfl⟩, rfl⟩, ⟨_, h, rfl⟩⟩
