import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R5

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R5.H1 := by
  classical
  intro k F T hTbad
  let defi : Fin k → Prop :=
    fun x => ∃ S : Finset (Fin k), (∀ i ∈ S, i ≤ x) ∧ (S.biUnion F).card < S.card
  have hTne : T.Nonempty := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hTbad)
  let B : Finset (Fin k) := Finset.univ.filter defi
  have hBne : B.Nonempty := by
    refine ⟨T.max' hTne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨T, fun i hi => Finset.le_max' T i hi, hTbad⟩
  let b : Fin k := B.min' hBne
  have hb_defi : defi b := (Finset.mem_filter.mp (Finset.min'_mem B hBne)).2
  have hU_hall : ∀ S : Finset (Fin k), (∀ i ∈ S, i < b) → S.card ≤ (S.biUnion F).card := by
    intro S hS
    by_cases hSne : S.Nonempty
    · let x := S.max' hSne
      have hxlt : x < b := hS x (Finset.max'_mem S hSne)
      have hxnotB : x ∉ B := fun hxB => not_le_of_gt hxlt (Finset.min'_le B x hxB)
      have hxnot : ¬ defi x := fun h => hxnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      by_contra hlt
      exact hxnot ⟨S, fun i hi => Finset.le_max' S i hi, Nat.lt_of_not_ge hlt⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
      simp
  let V : Finset (Finset (Fin k)) :=
    Finset.univ.filter fun S => (∀ i ∈ S, i ≤ b) ∧ (S.biUnion F).card < S.card
  have hVne : V.Nonempty := by
    obtain ⟨S, hSle, hSbad⟩ := hb_defi
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSle, hSbad⟩⟩
  obtain ⟨J, hJV, hJmin⟩ := Finset.exists_min_image V Finset.card hVne
  have ⟨hJle, hJbad⟩ : (∀ i ∈ J, i ≤ b) ∧ (J.biUnion F).card < J.card :=
    (Finset.mem_filter.mp hJV).2
  have hbJ : b ∈ J := by
    by_contra hnot
    have hlt : ∀ i ∈ J, i < b := fun i hi =>
      lt_of_le_of_ne (hJle i hi) (fun heq => hnot (heq ▸ hi))
    exact not_le_of_gt hJbad (hU_hall J hlt)
  have hproper : ∀ W ⊂ J, W.card ≤ (W.biUnion F).card := by
    intro W hWJ
    by_contra hlt
    have hWV : W ∈ V := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun i hi => hJle i (hWJ.subset hi), Nat.lt_of_not_ge hlt⟩
    exact not_le_of_gt (Finset.card_lt_card hWJ) (hJmin W hWV)
  have hsize : (J.biUnion F).card + 1 = J.card := by
    have h1 := hproper (J.erase b) (Finset.erase_ssubset hbJ)
    have h2 : ((J.erase b).biUnion F).card ≤ (J.biUnion F).card :=
      Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.erase_subset b J))
    have h3 : (J.erase b).card + 1 = J.card := Finset.card_erase_add_one hbJ
    omega
  have hrec : ∀ p ∈ J.biUnion F, ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ p ∈ F i ∧ p ∈ F j := by
    intro p hp
    obtain ⟨i, hiJ, hpi⟩ := Finset.mem_biUnion.mp hp
    by_contra hnone
    push Not at hnone
    have hsub : (J.erase i).biUnion F ⊆ (J.biUnion F).erase p := by
      intro q hq
      obtain ⟨j, hj, hqj⟩ := Finset.mem_biUnion.mp hq
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hjJ : j ∈ J := (Finset.mem_erase.mp hj).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_biUnion.mpr ⟨j, hjJ, hqj⟩⟩
      intro hqp
      exact hnone i hiJ j hjJ hji.symm hpi (hqp ▸ hqj)
    have h1 := hproper (J.erase i) (Finset.erase_ssubset hiJ)
    have h2 := Finset.card_le_card hsub
    have h3 : (J.erase i).card + 1 = J.card := Finset.card_erase_add_one hiJ
    have h4 : ((J.biUnion F).erase p).card + 1 = (J.biUnion F).card :=
      Finset.card_erase_add_one hp
    omega
  have hext : ∀ E : Finset (Fin k), (∀ i ∈ E, i ≤ b ∧ i ∉ J) →
      E.card ≤ (E.biUnion F \ J.biUnion F).card := by
    intro E hE
    have hdisj : Disjoint J E := Finset.disjoint_left.mpr fun i hiJ hiE => (hE i hiE).2 hiJ
    have hWlt : ∀ i ∈ (J ∪ E).erase b, i < b := by
      intro i hi
      have hne : i ≠ b := (Finset.mem_erase.mp hi).1
      have hle : i ≤ b := by
        rcases Finset.mem_union.mp (Finset.mem_erase.mp hi).2 with hiJ | hiE
        · exact hJle i hiJ
        · exact (hE i hiE).1
      exact lt_of_le_of_ne hle hne
    have h1 := hU_hall ((J ∪ E).erase b) hWlt
    have hsub : ((J ∪ E).erase b).biUnion F ⊆ J.biUnion F ∪ (E.biUnion F \ J.biUnion F) := by
      intro q hq
      obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.mp hq
      rcases Finset.mem_union.mp (Finset.mem_erase.mp hi).2 with hiJ | hiE
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hiJ, hqi⟩)
      · by_cases hqJ : q ∈ J.biUnion F
        · exact Finset.mem_union_left _ hqJ
        · exact Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hiE, hqi⟩, hqJ⟩)
    have h2 : (((J ∪ E).erase b).biUnion F).card ≤
        (J.biUnion F).card + (E.biUnion F \ J.biUnion F).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hbJE : b ∈ J ∪ E := Finset.mem_union_left _ hbJ
    have h3 : ((J ∪ E).erase b).card + 1 = (J ∪ E).card := Finset.card_erase_add_one hbJE
    have h4 : (J ∪ E).card = J.card + E.card := Finset.card_union_of_disjoint hdisj
    omega
  exact ⟨b, J, hbJ, hJle, hsize, hproper, hrec, hext⟩
