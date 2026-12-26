import OMAReductions.R_mo_492388_R1_H2_R1

-- Step mo-492388.R1.H2.R1.H2: hypothesis H2 of reduction mo-492388.R1.H2.R1
-- Credit: @seionwon

open Set Cardinal Ordinal

theorem OMA.solution : OMA.R_mo_492388_R1_H2_R1.H2 := by
  classical
  intro T hcof hsub
  by_cases hfin : T.Finite
  · refine ⟨fun _ _ _ => hfin.toFinset, ?_⟩
    intro A _ hAT x hx
    exact ⟨0, hfin.mem_toFinset.mpr (hAT 0 (hx 0))⟩
  · have hinf : T.Infinite := hfin
    have hc_inf : ℵ₀ ≤ #T := by
      have : Infinite T := hinf.to_subtype
      exact aleph0_le_mk T
    let o : Ordinal.{0} := (#T).ord
    have hmk_o : #o.ToType = #T := by
      rw [← Ordinal.card_type (α := o.ToType) (· < ·), Ordinal.type_toType, Cardinal.card_ord]
    obtain ⟨e⟩ : Nonempty (o.ToType ≃ T) := Cardinal.eq.mp hmk_o
    have hne_o : Nonempty o.ToType := by
      obtain ⟨x, hx⟩ := hinf.nonempty
      exact ⟨e.symm ⟨x, hx⟩⟩
    obtain ⟨C, hCcof, hCcard⟩ := Order.exists_cof_eq o.ToType
    have hC_cnt : C.Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable, hCcard, Ordinal.cof_toType]
      exact hcof
    have hC_ne : C.Nonempty := by
      obtain ⟨a₀⟩ := hne_o
      obtain ⟨b, hbC, _⟩ := hCcof a₀
      exact ⟨b, hbC⟩
    obtain ⟨φ, hφ⟩ := hC_cnt.exists_eq_range hC_ne
    let V : ℕ → Set ℝ := fun m => Subtype.val '' (e '' Set.Iic (φ m))
    have hVsub : ∀ m, V m ⊆ T := by
      rintro m _ ⟨y, _, rfl⟩
      exact y.2
    have hVlt : ∀ m, #(V m) < #T := by
      intro m
      have h1 : #(V m) ≤ #(e '' Set.Iic (φ m)) := Cardinal.mk_image_le
      have h2 : #(e '' Set.Iic (φ m)) ≤ #(Set.Iic (φ m)) := Cardinal.mk_image_le
      have hIic : Set.Iic (φ m) = Set.Iio (φ m) ∪ {φ m} := by
        ext z
        simp [le_iff_lt_or_eq]
      have h3 : #(Set.Iic (φ m)) ≤ #(Set.Iio (φ m)) + 1 := by
        rw [hIic]
        exact (Cardinal.mk_union_le _ _).trans (by simp)
      have h4 : #(Set.Iio (φ m)) < #T := by
        have hlt_ord : Ordinal.typein (α := o.ToType) (· < ·) (φ m) < o := by
          have := Ordinal.typein_lt_type (α := o.ToType) (· < ·) (φ m)
          rwa [Ordinal.type_toType] at this
        have hcard_lt : (Ordinal.typein (α := o.ToType) (· < ·) (φ m)).card < #T :=
          Cardinal.lt_ord.mp hlt_ord
        rwa [Ordinal.card_typein] at hcard_lt
      have h5 : #(Set.Iio (φ m)) + 1 < #T :=
        Cardinal.add_lt_of_lt hc_inf h4 (Cardinal.one_lt_aleph0.trans_le hc_inf)
      exact lt_of_le_of_lt (h1.trans (h2.trans h3)) h5
    have hcover : ∀ x ∈ T, ∃ m : ℕ, x ∈ V m := by
      intro x hx
      obtain ⟨b, hbC, hle⟩ := hCcof (e.symm ⟨x, hx⟩)
      rw [hφ] at hbC
      obtain ⟨m, rfl⟩ := hbC
      refine ⟨m, ⟨x, hx⟩, ⟨e.symm ⟨x, hx⟩, hle, e.apply_symm_apply _⟩, rfl⟩
    choose F hF using fun m => hsub (V m) (hVsub m) (hVlt m)
    refine ⟨fun n A B => (Finset.range (n + 1)).biUnion fun m => F m (n - m) (A ∩ V m) (B ∩ V m), ?_⟩
    intro A hAc hAT x hx
    obtain ⟨m, hxm⟩ := hcover x (hAT 0 (hx 0))
    let B : ℕ → Set ℝ := fun k => A (m + k) ∩ V m
    have hBc : ∀ k, (B k).Countable := fun k => (hAc (m + k)).mono inter_subset_left
    have hBV : ∀ k, B k ⊆ V m := fun k => inter_subset_right
    have hxB : ∀ k, x ∈ B k := fun k => ⟨hx (m + k), hxm⟩
    obtain ⟨k, hk⟩ := hF m B hBc hBV x hxB
    refine ⟨m + k, Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), ?_⟩⟩
    have hsub_eq : m + k - m = k := by omega
    have hadd_eq : m + k + 1 = m + (k + 1) := by omega
    rw [hsub_eq, hadd_eq]
    exact hk
