import OMAStatements.S_mo_404900

open OMA.S_mo_404900

theorem OMA.solution : type_of% @OMA.S_mo_404900.main := by
  intro R _ _ 𝒜 _ S homog ρ mem fix add lin
  classical
  have contract : ∀ I : Ideal S, (I.map S.subtype).comap S.subtype = I := by
    intro I
    refine le_antisymm (fun a ha => ?_) Ideal.le_comap_map
    have h0 : ρ 0 = 0 := by
      have := add 0 0
      rw [add_zero] at this
      exact left_eq_add.mp this
    have : ∀ x ∈ I.map S.subtype, ∀ r : R, ∃ h : ρ (r * x) ∈ S, (⟨_, h⟩ : S) ∈ I := by
      intro x hx
      refine Submodule.span_induction (p := fun x _ => ∀ r : R, ∃ h : ρ (r * x) ∈ S, (⟨_, h⟩ : S) ∈ I)
        ?_ ?_ ?_ ?_ hx
      · rintro x ⟨s, hs, rfl⟩ r
        refine ⟨mem _, ?_⟩
        have : (⟨ρ (r * S.subtype s), mem _⟩ : S) = s * ⟨ρ r, mem r⟩ := by
          apply Subtype.ext
          change ρ (r * (s : R)) = (s : R) * ρ r
          rw [mul_comm r, lin _ s.2]
        rw [this]
        exact I.mul_mem_right _ hs
      · intro r
        refine ⟨mem _, ?_⟩
        have : (⟨ρ (r * 0), mem _⟩ : S) = 0 := Subtype.ext (by simp [h0])
        rw [this]; exact I.zero_mem
      · intro x y _ _ hx hy r
        refine ⟨mem _, ?_⟩
        obtain ⟨_, h1⟩ := hx r
        obtain ⟨_, h2⟩ := hy r
        have : (⟨ρ (r * (x + y)), mem _⟩ : S) = ⟨ρ (r * x), mem _⟩ + ⟨ρ (r * y), mem _⟩ := by
          apply Subtype.ext
          change ρ (r * (x + y)) = ρ (r * x) + ρ (r * y)
          rw [mul_add, add]
        rw [this]; exact I.add_mem h1 h2
      · intro c x _ hx r
        have := hx (r * c)
        simpa only [smul_eq_mul, mul_assoc] using this
    obtain ⟨_, h⟩ := this _ ha 1
    have e : (⟨ρ (1 * S.subtype a), mem _⟩ : S) = a := by
      apply Subtype.ext
      change ρ (1 * (a : R)) = a
      rw [one_mul, fix _ a.2]
    rwa [e] at h
  have noeth : IsNoetherianRing S := by
    rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
    intro f
    have mono : ∀ a b : ℕ, a ≤ b → Ideal.map S.subtype (f a) ≤ Ideal.map S.subtype (f b) :=
      fun a b h => Ideal.map_mono (f.monotone h)
    let g : ℕ →o Submodule R R := ⟨fun n => Ideal.map S.subtype (f n), fun a b h => mono a b h⟩
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) g
    refine ⟨n, fun m hm => ?_⟩
    have := congrArg (fun J : Ideal R => Ideal.comap S.subtype J) (hn m hm)
    change Ideal.comap S.subtype (Ideal.map S.subtype (f n))
      = Ideal.comap S.subtype (Ideal.map S.subtype (f m)) at this
    rwa [contract, contract] at this
  refine ⟨noeth, ?_⟩
  let G : Set S := {s | ∃ d, 0 < d ∧ (s : R) ∈ 𝒜 d}
  obtain ⟨T, hTG, hT⟩ := Submodule.fg_span_iff_fg_span_finset_subset G |>.mp
    (IsNoetherian.noetherian (Ideal.span G))
  refine ⟨T.image S.subtype, ?_, ?_⟩
  · intro f hf
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨t.2, hTG ht⟩
  set C := Subring.closure ({x : R | x ∈ S ∧ x ∈ 𝒜 0} ∪ ((T.image S.subtype : Finset R) : Set R)) with hC
  have Cle : C ≤ S := by
    rw [hC, Subring.closure_le]
    rintro x (hx | hx)
    · exact hx.1
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      exact t.2
  have hom : ∀ n (x : R), x ∈ S → x ∈ 𝒜 n → x ∈ C := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hxS hxn
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Subring.subset_closure (Or.inl ⟨hxS, hxn⟩)
      have hx : (⟨x, hxS⟩ : S) ∈ Ideal.span (T : Set S) := by
        have : (⟨x, hxS⟩ : S) ∈ Ideal.span G := Ideal.subset_span ⟨n, hn, hxn⟩
        change (⟨x, hxS⟩ : S) ∈ Submodule.span S (T : Set S)
        rw [← hT]; exact this
      obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hx
      have hsum : x = ∑ t ∈ T, ((c t : S) : R) * (t : R) := by
        have := congrArg S.subtype hc
        simp only [map_sum, smul_eq_mul, map_mul] at this
        exact this.symm
      have hx2 : x = ∑ t ∈ T, (DirectSum.decompose 𝒜 (((c t : S) : R) * (t : R)) n : R) := by
        conv_lhs => rw [← DirectSum.decompose_of_mem_same 𝒜 hxn, hsum]
        rw [DirectSum.decompose_sum, DFinsupp.finset_sum_apply, AddSubmonoidClass.coe_finset_sum]
      rw [hx2]
      refine Subring.sum_mem _ (fun t ht => ?_)
      obtain ⟨d, hd, htd⟩ := hTG ht
      rw [DirectSum.coe_decompose_mul_of_right_mem 𝒜 n htd]
      split_ifs with h
      · refine C.mul_mem (ih (n - d) (by omega) _ (homog _ (c t).2 _) (SetLike.coe_mem _)) ?_
        exact Subring.subset_closure (Or.inr (Finset.mem_image_of_mem S.subtype ht))
      · exact C.zero_mem
  refine le_antisymm Cle (fun x hx => ?_)
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  exact Subring.sum_mem _ (fun n _ => hom n _ (homog x hx n) (SetLike.coe_mem _))
