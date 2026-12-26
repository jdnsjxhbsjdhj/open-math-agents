import OMAReductions.R_oeis_a257879_R1_H1_R2

theorem OMA.solution : OMA.R_oeis_a257879_R1_H1_R2.H2 := by
  classical
  dsimp only [OMA.R_oeis_a257879_R1_H1_R2.H2]
  intro a d m n r hm hr hmiss hcov
  let x : ℕ → ℕ := fun i => (OMA.S_oeis_a257879.state a d i).1.getD 0 0
  let isFall : ℕ → Prop := fun i => x (i + 1) < x i
  let isRise : ℕ → Prop := fun i => x i < x (i + 1)
  -- Basic properties of state lists
  have hlen1 : ∀ k, (OMA.S_oeis_a257879.state a d k).1.length = k + 1 :=
    fun k => (OMA.R_oeis_a257879_R1.inv a d k).2.2.1
  have hlen2 : ∀ k, (OMA.S_oeis_a257879.state a d k).2.length = k + 1 :=
    fun k => (OMA.R_oeis_a257879_R1.inv a d k).2.2.2.1
  have hnodup1 : ∀ k, (OMA.S_oeis_a257879.state a d k).1.Nodup :=
    fun k => (OMA.R_oeis_a257879_R1.inv a d k).1
  have hnodup2 : ∀ k, (OMA.S_oeis_a257879.state a d k).2.Nodup :=
    fun k => (OMA.R_oeis_a257879_R1.inv a d k).2.1
  have hhead_mem : ∀ k, x k ∈ (OMA.S_oeis_a257879.state a d k).1 := by
    intro k
    have hl : 0 < (OMA.S_oeis_a257879.state a d k).1.length := by rw [hlen1]; omega
    change (OMA.S_oeis_a257879.state a d k).1.getD 0 0 ∈ (OMA.S_oeis_a257879.state a d k).1
    rw [List.getD_eq_getElem _ _ hl]
    exact List.getElem_mem hl
  have hstate_succ : ∀ k, ∃ v e, OMA.S_oeis_a257879.state a d (k + 1) =
      (v :: (OMA.S_oeis_a257879.state a d k).1, e :: (OMA.S_oeis_a257879.state a d k).2) ∧
      v ∉ (OMA.S_oeis_a257879.state a d k).1 ∧ e ∉ (OMA.S_oeis_a257879.state a d k).2 ∧ 1 ≤ v ∧ e ≠ 0 := by
    intro k
    exact OMA.R_oeis_a257879_R1.step_spec (OMA.S_oeis_a257879.state a d k).1 (OMA.S_oeis_a257879.state a d k).2
  have hmem1_mono : ∀ i j, i ≤ j → ∀ v ∈ (OMA.S_oeis_a257879.state a d i).1, v ∈ (OMA.S_oeis_a257879.state a d j).1 := by
    intro i j hij
    induction j with
    | zero =>
      have hi : i = 0 := by omega
      subst hi; exact fun _ h => h
    | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · intro v hv
        obtain ⟨w, _, hs, _⟩ := hstate_succ j
        rw [hs]
        exact List.mem_cons_of_mem w (ih (by omega) v hv)
      · have hi : i = j + 1 := by omega
        subst hi; exact fun _ h => h
  have hmem2_mono : ∀ i j, i ≤ j → ∀ e ∈ (OMA.S_oeis_a257879.state a d i).2, e ∈ (OMA.S_oeis_a257879.state a d j).2 := by
    intro i j hij
    induction j with
    | zero =>
      have hi : i = 0 := by omega
      subst hi; exact fun _ h => h
    | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · intro e he
        obtain ⟨_, w, hs, _⟩ := hstate_succ j
        rw [hs]
        exact List.mem_cons_of_mem w (ih (by omega) e he)
      · have hi : i = j + 1 := by omega
        subst hi; exact fun _ h => h
  have hx_eq_aSeq : ∀ i, x i = OMA.S_oeis_a257879.aSeq a d (i + 1) := by
    intro i
    rw [OMA.R_oeis_a257879_R1.aSeq_eq a d (i + 1) (i + 1) le_rfl]
    simp only [Nat.add_sub_cancel]
    rw [OMA.R_oeis_a257879_R1.fst_getD_le a d i (i + 1) i (by omega) (by omega)]
    have hl : (OMA.S_oeis_a257879.state a d i).1.length = i + 1 := hlen1 i
    have hlr : (OMA.S_oeis_a257879.state a d i).1.reverse.length = i + 1 := by rw [List.length_reverse, hl]
    change (OMA.S_oeis_a257879.state a d i).1.getD 0 0 = (OMA.S_oeis_a257879.state a d i).1.reverse.getD i 0
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    rw [List.getElem_reverse]
    congr 1
    omega
  have hx_ne_m : ∀ i ≤ n, x i ≠ m := by
    intro i hi
    rw [hx_eq_aSeq]
    exact hmiss i hi
  have hx_inj : ∀ i j, x i = x j → i = j := by
    intro i j hij
    rw [hx_eq_aSeq, hx_eq_aSeq] at hij
    have := OMA.R_oeis_a257879_R1.a_inj a d (show 1 ≤ i + 1 by omega) (show 1 ≤ j + 1 by omega) hij
    omega
  have hm_not_mem : ∀ i ≤ n, m ∉ (OMA.S_oeis_a257879.state a d i).1 := by
    intro i hi
    induction i with
    | zero =>
      have h0 : x 0 = a := rfl
      have hne : a ≠ m := by rw [← h0]; exact hx_ne_m 0 (by omega)
      simp [OMA.S_oeis_a257879.state, hne.symm]
    | succ i ih =>
      obtain ⟨v, _, hs, _⟩ := hstate_succ i
      have hv : x (i + 1) = v := by
        change (OMA.S_oeis_a257879.state a d (i + 1)).1.getD 0 0 = v
        rw [hs]; rfl
      rw [hs, List.mem_cons]
      rintro (rfl | hmem)
      · exact hx_ne_m (i + 1) hi hv
      · exact ih (by omega) hmem
  -- Step dichotomy: fall vs rise, with full failure/minimality conditions on rises
  have hstep_dich : ∀ k,
      (isFall k ∧ OMA.S_oeis_a257879.state a d (k + 1) = (x (k + 1) :: (OMA.S_oeis_a257879.state a d k).1,
        ((x (k + 1) : ℤ) - x k) :: (OMA.S_oeis_a257879.state a d k).2)) ∨
      (isRise k ∧ OMA.S_oeis_a257879.state a d (k + 1) = (x (k + 1) :: (OMA.S_oeis_a257879.state a d k).1,
        ((x (k + 1) - x k : ℕ) : ℤ) :: (OMA.S_oeis_a257879.state a d k).2) ∧
        (∀ v, 1 ≤ v → v < x k → v ∉ (OMA.S_oeis_a257879.state a d k).1 → ((v : ℤ) - x k) ∈ (OMA.S_oeis_a257879.state a d k).2) ∧
        (∀ h, 1 ≤ h → h < x (k + 1) - x k →
          (h : ℤ) ∈ (OMA.S_oeis_a257879.state a d k).2 ∨ x k + h ∈ (OMA.S_oeis_a257879.state a d k).1)) := by
    intro k
    have hdef : OMA.S_oeis_a257879.state a d (k + 1) = OMA.S_oeis_a257879.step (OMA.S_oeis_a257879.state a d k) := rfl
    unfold OMA.S_oeis_a257879.step at hdef
    set A := (OMA.S_oeis_a257879.state a d k).1 with hA_def
    set D := (OMA.S_oeis_a257879.state a d k).2 with hD_def
    change OMA.S_oeis_a257879.state a d (k + 1) =
      (let g := Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - x k) ∉ D ∧ v ∉ A) (x k - 1)
       if g ≠ 0 then (g :: A, ((g : ℤ) - x k) :: D)
       else
         let h := sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ x k + h ∉ A}
         ((x k + h) :: A, (h : ℤ) :: D)) at hdef
    dsimp only at hdef
    set g := Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - x k) ∉ D ∧ v ∉ A) (x k - 1) with hg_def
    by_cases hg0 : g ≠ 0
    · rw [if_pos hg0] at hdef
      have hP := Nat.findGreatest_of_ne_zero hg_def.symm hg0
      have hle : g ≤ x k - 1 := Nat.findGreatest_le (x k - 1)
      have hx1 : x (k + 1) = g := by
        change (OMA.S_oeis_a257879.state a d (k + 1)).1.getD 0 0 = g
        rw [hdef]; rfl
      left
      refine ⟨by dsimp [isFall]; omega, by rw [hx1]; exact hdef⟩
    · rw [if_neg hg0] at hdef
      push Not at hg0
      have hne : {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ x k + h ∉ A}.Nonempty := by
        refine ⟨A.sum + (D.map Int.natAbs).sum + 1, by omega, ?_, ?_⟩
        · intro hmem
          have h1 : Int.natAbs ((A.sum + (D.map Int.natAbs).sum + 1 : ℕ) : ℤ) ≤
              (D.map Int.natAbs).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hmem)
          rw [Int.natAbs_natCast] at h1
          omega
        · intro hmem
          have := List.le_sum_of_mem hmem
          omega
      set h := sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ x k + h ∉ A} with hh_def
      obtain ⟨hpos, _, _⟩ := Nat.sInf_mem hne
      have hx1 : x (k + 1) = x k + h := by
        change (OMA.S_oeis_a257879.state a d (k + 1)).1.getD 0 0 = x k + h
        rw [hdef]; rfl
      right
      refine ⟨by dsimp [isRise]; omega, ?_, ?_, ?_⟩
      · have hsub : x (k + 1) - x k = h := by omega
        rw [hsub, hx1]
        exact hdef
      · intro v hv1 hvlt hvA
        by_contra hvD
        have hfg : v ≤ g := Nat.le_findGreatest (by omega) ⟨hv1, hvD, hvA⟩
        omega
      · intro h' hh1 hhlt
        by_contra hnot
        push Not at hnot
        have hmem_s : h' ∈ {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ x k + h ∉ A} :=
          ⟨by omega, hnot.1, hnot.2⟩
        have hle_h : h ≤ h' := Nat.sInf_le hmem_s
        omega
  -- Fall + Rise = k
  have hFR_sum : ∀ k, ((Finset.range k).filter isFall).card +
      ((Finset.range k).filter isRise).card = k := by
    intro k
    have hdisj : Disjoint ((Finset.range k).filter isFall) ((Finset.range k).filter isRise) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 : x (i + 1) < x i := (Finset.mem_filter.mp hi1).2
      have h2 : x i < x (i + 1) := (Finset.mem_filter.mp hi2).2
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : ((Finset.range k).filter isFall) ∪ ((Finset.range k).filter isRise) =
        Finset.range k := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hi
        rcases hstep_dich i with ⟨hf, _⟩ | ⟨hr, _⟩
        · exact Or.inl ⟨hi, hf⟩
        · exact Or.inr ⟨hi, hr⟩
    rw [hunion, Finset.card_range]
  -- Count of negative differences in D_k is at most (#falls in range k) + 1
  let negD : ℕ → Finset ℤ := fun k => (OMA.S_oeis_a257879.state a d k).2.toFinset.filter (· < 0)
  have hnegD_le : ∀ k, (negD k).card ≤ ((Finset.range k).filter isFall).card + 1 := by
    intro k
    induction k with
    | zero =>
      simp only [negD, OMA.S_oeis_a257879.state, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      exact (Finset.card_filter_le _ _).trans (by simp)
    | succ k ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      rcases hstep_dich k with ⟨hf, hs⟩ | ⟨hr, hs, _, _⟩
      · rw [if_pos hf, Finset.card_insert_of_notMem (by simp)]
        have hsub : negD (k + 1) ⊆ insert ((x (k + 1) : ℤ) - x k) (negD k) := by
          intro e he
          simp only [negD, Finset.mem_filter, List.mem_toFinset] at he
          rw [hs, List.mem_cons] at he
          rcases he.1 with rfl | hmem
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, he.2⟩)
        calc (negD (k + 1)).card
            ≤ (insert ((x (k + 1) : ℤ) - x k) (negD k)).card := Finset.card_le_card hsub
          _ ≤ (negD k).card + 1 := Finset.card_insert_le _ _
          _ ≤ ((Finset.range k).filter isFall).card + 1 + 1 := by omega
      · rw [if_neg (by dsimp [isFall, isRise] at *; omega)]
        have hsub : negD (k + 1) ⊆ negD k := by
          intro e he
          simp only [negD, Finset.mem_filter, List.mem_toFinset] at he
          rw [hs, List.mem_cons] at he
          rcases he.1 with rfl | hmem
          · omega
          · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, he.2⟩
        exact (Finset.card_le_card hsub).trans ih
  -- Step 1: At every rise k, x (k + 1) ≤ 2 * k + 3
  have hrise_bound : ∀ k, isRise k → x (k + 1) ≤ 2 * k + 3 := by
    intro k hrk
    rcases hstep_dich k with ⟨hf, _⟩ | ⟨_, _, hfail, hmin⟩
    · dsimp [isFall, isRise] at hf hrk; omega
    let Alt : Finset ℕ := (OMA.S_oeis_a257879.state a d k).1.toFinset.filter (fun v => 1 ≤ v ∧ v < x k)
    let Agt : Finset ℕ := (OMA.S_oeis_a257879.state a d k).1.toFinset.filter (fun v => x k < v)
    let Dpos : Finset ℤ := (OMA.S_oeis_a257879.state a d k).2.toFinset.filter (fun e => 0 < e)
    have hdisjA : Disjoint Alt Agt := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have := (Finset.mem_filter.mp h1).2.2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hsubA : Alt ∪ Agt ⊆ (OMA.S_oeis_a257879.state a d k).1.toFinset.erase (x k) := by
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · obtain ⟨hm1, _, hlt⟩ := Finset.mem_filter.mp h1
        exact Finset.mem_erase.mpr ⟨by omega, hm1⟩
      · obtain ⟨hm2, hgt⟩ := Finset.mem_filter.mp h2
        exact Finset.mem_erase.mpr ⟨by omega, hm2⟩
    have hcardA : Alt.card + Agt.card ≤ k := by
      rw [← Finset.card_union_of_disjoint hdisjA]
      calc (Alt ∪ Agt).card
          ≤ ((OMA.S_oeis_a257879.state a d k).1.toFinset.erase (x k)).card := Finset.card_le_card hsubA
        _ = (OMA.S_oeis_a257879.state a d k).1.toFinset.card - 1 :=
            Finset.card_erase_of_mem (List.mem_toFinset.mpr (hhead_mem k))
        _ = (OMA.S_oeis_a257879.state a d k).1.length - 1 := by rw [List.toFinset_card_of_nodup (hnodup1 k)]
        _ = k := by rw [hlen1]; omega
    have hdisjD : Disjoint (negD k) Dpos := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hcardD : (negD k).card + Dpos.card ≤ k + 1 := by
      rw [← Finset.card_union_of_disjoint hdisjD]
      have hsubD : negD k ∪ Dpos ⊆ (OMA.S_oeis_a257879.state a d k).2.toFinset := by
        intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h2).1
      calc (negD k ∪ Dpos).card
          ≤ (OMA.S_oeis_a257879.state a d k).2.toFinset.card := Finset.card_le_card hsubD
        _ = (OMA.S_oeis_a257879.state a d k).2.length := List.toFinset_card_of_nodup (hnodup2 k)
        _ = k + 1 := hlen2 k
    -- Bound x k ≤ 1 + Alt.card + (negD k).card
    have hxk : x k ≤ 1 + Alt.card + (negD k).card := by
      have hmaps : Set.MapsTo (fun v : ℕ => (v : ℤ) - x k)
          ((Finset.Ico 1 (x k) \ Alt : Finset ℕ) : Set ℕ) (negD k : Set ℤ) := by
        intro v hv
        simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Ico] at hv
        have hvA : v ∉ (OMA.S_oeis_a257879.state a d k).1 := by
          intro hmem
          exact hv.2 (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, hv.1.1, hv.1.2⟩)
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (hfail v hv.1.1 hv.1.2 hvA), by dsimp only; omega⟩)
      have hinj : Set.InjOn (fun v : ℕ => (v : ℤ) - x k)
          ((Finset.Ico 1 (x k) \ Alt : Finset ℕ) : Set ℕ) := by
        intro v1 _ v2 _ heq; dsimp only at heq; omega
      have hle_diff : (Finset.Ico 1 (x k) \ Alt).card ≤ (negD k).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
      have hico_le : (Finset.Ico 1 (x k)).card ≤ (Finset.Ico 1 (x k) \ Alt).card + Alt.card := by
        have := Finset.card_sdiff_add_card_inter (Finset.Ico 1 (x k)) Alt
        have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := Finset.Ico 1 (x k)) (s₂ := Alt))
        omega
      rw [Nat.card_Ico] at hico_le
      omega
    -- Bound x (k + 1) - x k ≤ 1 + Dpos.card + Agt.card
    have hhk : x (k + 1) - x k ≤ 1 + Dpos.card + Agt.card := by
      have hcov_ico : Finset.Ico 1 (x (k + 1) - x k) ⊆
          (Dpos.image Int.toNat) ∪ (Agt.image (fun v => v - x k)) := by
        intro h' hh'
        rw [Finset.mem_Ico] at hh'
        rcases hmin h' hh'.1 hh'.2 with hD | hA
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨(h' : ℤ), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hD, by omega⟩, by simp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨x k + h', Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hA, by omega⟩, by omega⟩)
      have hle_u : (Finset.Ico 1 (x (k + 1) - x k)).card ≤ Dpos.card + Agt.card := by
        calc (Finset.Ico 1 (x (k + 1) - x k)).card
            ≤ ((Dpos.image Int.toNat) ∪ (Agt.image (fun v => v - x k))).card :=
              Finset.card_le_card hcov_ico
          _ ≤ (Dpos.image Int.toNat).card + (Agt.image (fun v => v - x k)).card :=
              Finset.card_union_le _ _
          _ ≤ Dpos.card + Agt.card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
      rw [Nat.card_Ico] at hle_u
      omega
    dsimp [isRise] at hrk
    omega
  -- Step 2: x i ≤ max a (2 * r + 1) for all i ≤ r
  have hx_le_max : ∀ i ≤ r, x i ≤ max a (2 * r + 1) := by
    intro i hi
    induction i with
    | zero =>
      change a ≤ max a (2 * r + 1)
      exact le_max_left _ _
    | succ i ih =>
      rcases hstep_dich i with ⟨hf, _⟩ | ⟨hr_i, _⟩
      · dsimp [isFall] at hf
        exact (le_of_lt hf).trans (ih (by omega))
      · have hb := hrise_bound i hr_i
        have : 2 * i + 3 ≤ 2 * r + 1 := by omega
        exact (hb.trans this).trans (le_max_right _ _)
  -- Step 3: Small origins bound: #{i < k | x i ≤ m} ≤ m for k ≤ n
  let Small : ℕ → Finset ℕ := fun k => (Finset.range k).filter (fun i => x i ≤ m)
  have hsmall_le : ∀ k ≤ n, (Small k).card ≤ m := by
    intro k hk
    have hmaps : Set.MapsTo x (Small k : Set ℕ) (Finset.range m : Set ℕ) := by
      intro i hi
      simp only [Small, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
      have hne := hx_ne_m i (by omega)
      omega
    have hinj : Set.InjOn x (Small k : Set ℕ) := fun i _ j _ hij => hx_inj i j hij
    calc (Small k).card
        ≤ (Finset.range m).card := Finset.card_le_card_of_injOn x hmaps hinj
      _ = m := Finset.card_range m
  -- Step 4: Prefix bound r ≤ 2 * Fr + m + 1
  set F := ((Finset.range n).filter isFall).card
  set R := ((Finset.range n).filter isRise).card
  set Fr := ((Finset.range r).filter isFall).card
  set Rr := ((Finset.range r).filter isRise).card
  have hsum_n : F + R = n := hFR_sum n
  have hsum_r : Fr + Rr = r := hFR_sum r
  have hr_bound : r ≤ 2 * Fr + m + 1 := by
    let RiseHigh : Finset ℕ := (Finset.range r).filter (fun i => isRise i ∧ m < x i)
    have hmaps : Set.MapsTo (fun i : ℕ => (m : ℤ) - x i)
        (RiseHigh : Set ℕ) (negD r : Set ℤ) := by
      intro i hi
      simp only [RiseHigh, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      rcases hstep_dich i with ⟨hf, _⟩ | ⟨_, _, hfail, _⟩
      · dsimp [isFall, isRise] at hf hi; omega
      have hmem_i : (m : ℤ) - x i ∈ (OMA.S_oeis_a257879.state a d i).2 :=
        hfail m hm hi.2.2 (hm_not_mem i (by omega))
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (hmem2_mono i r (by omega) _ hmem_i), by dsimp only; omega⟩)
    have hinj : Set.InjOn (fun i : ℕ => (m : ℤ) - x i) (RiseHigh : Set ℕ) := by
      intro i _ j _ hij
      dsimp only at hij
      exact hx_inj i j (by omega)
    have hrh_le : RiseHigh.card ≤ Fr + 1 :=
      (Finset.card_le_card_of_injOn _ hmaps hinj).trans (hnegD_le r)
    have hsub : (Finset.range r).filter isRise ⊆ RiseHigh ∪ Small r := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      by_cases hxm : x i ≤ m
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, hxm⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, hi.2, by omega⟩)
    have hRr_le : Rr ≤ Fr + m + 1 := by
      calc Rr ≤ (RiseHigh ∪ Small r).card := Finset.card_le_card hsub
        _ ≤ RiseHigh.card + (Small r).card := Finset.card_union_le _ _
        _ ≤ (Fr + 1) + m := Nat.add_le_add hrh_le (hsmall_le r hr)
        _ = Fr + m + 1 := by omega
    omega
  -- Step 5: Main charging bound R + Fr ≤ F + m + 1
  have hmain_charge : R + Fr ≤ F + m + 1 := by
    let S : Finset ℕ := (Finset.range n).filter (fun i => (isRise i ∨ i < r) ∧ m < x i)
    have hmaps : Set.MapsTo (fun i : ℕ => (m : ℤ) - x i) (S : Set ℕ) (negD n : Set ℤ) := by
      intro i hi
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      have hmem_n : (m : ℤ) - x i ∈ (OMA.S_oeis_a257879.state a d n).2 := by
        rcases hi.2.1 with hr_i | hir
        · rcases hstep_dich i with ⟨hf, _⟩ | ⟨_, _, hfail, _⟩
          · dsimp [isFall, isRise] at hf hr_i; omega
          exact hmem2_mono i n (by omega) _ (hfail m hm hi.2.2 (hm_not_mem i (by omega)))
        · have hxi : x i ≤ max a (2 * r + 1) := hx_le_max i (by omega)
          have hb_mem := hcov (x i - m) (by omega) (by omega)
          have heq : -((x i - m : ℕ) : ℤ) = (m : ℤ) - x i := by omega
          rwa [heq] at hb_mem
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hmem_n, by dsimp only; omega⟩)
    have hinj : Set.InjOn (fun i : ℕ => (m : ℤ) - x i) (S : Set ℕ) := by
      intro i _ j _ hij
      dsimp only at hij
      exact hx_inj i j (by omega)
    have hS_le : S.card ≤ F + 1 :=
      (Finset.card_le_card_of_injOn _ hmaps hinj).trans (hnegD_le n)
    have hdisj : Disjoint ((Finset.range n).filter isRise) ((Finset.range r).filter isFall) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      dsimp [isFall, isRise] at *
      omega
    have hsub : ((Finset.range n).filter isRise) ∪ ((Finset.range r).filter isFall) ⊆
        S ∪ Small n := by
      intro i hi
      rcases Finset.mem_union.mp hi with h1 | h2
      · obtain ⟨hin, hri⟩ := Finset.mem_filter.mp h1
        by_cases hxm : x i ≤ m
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hin, hxm⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hin, Or.inl hri, by omega⟩)
      · obtain ⟨hir, _⟩ := Finset.mem_filter.mp h2
        have hir' : i < r := Finset.mem_range.mp hir
        have hin : i ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        by_cases hxm : x i ≤ m
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hin, hxm⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hin, Or.inr hir', by omega⟩)
    calc R + Fr
        = (((Finset.range n).filter isRise) ∪ ((Finset.range r).filter isFall)).card := by
            rw [Finset.card_union_of_disjoint hdisj]
      _ ≤ (S ∪ Small n).card := Finset.card_le_card hsub
      _ ≤ S.card + (Small n).card := Finset.card_union_le _ _
      _ ≤ (F + 1) + m := Nat.add_le_add hS_le (hsmall_le n le_rfl)
      _ = F + m + 1 := by omega
  omega
