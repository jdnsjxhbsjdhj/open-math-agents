import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R1

-- Shorter unified proof of the Asymmetric Lovász Local Lemma via a single strong induction
-- Credit: @alpofreely

open Finset in
theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R1.H1 := by
  classical
  intro M K w I E Γ p x hw hpos hΓ hx hp hcond
  let W (S : Finset (Fin K)) : ℝ := ∑ ω ∈ univ.filter (fun ω => ∀ j ∈ S, ω ∉ E j), w ω
  let B (i : Fin K) (S : Finset (Fin K)) : ℝ := ∑ ω ∈ (E i).filter (fun ω => ∀ j ∈ S, ω ∉ E j), w ω
  have hWin : ∀ j S, W (insert j S) = W S - B j S := fun j S => by
    have h := sum_filter_add_sum_filter_not (univ.filter (fun ω => ∀ k ∈ S, ω ∉ E k)) (· ∈ E j) w
    have h1 : (univ.filter (fun ω => ∀ k ∈ S, ω ∉ E k)).filter (· ∈ E j) =
        (E j).filter (fun ω => ∀ k ∈ S, ω ∉ E k) := by ext; simp [and_comm]
    have h2 : (univ.filter (fun ω => ∀ k ∈ S, ω ∉ E k)).filter (· ∉ E j) =
        univ.filter (fun ω => ∀ k ∈ insert j S, ω ∉ E k) := by ext; simp [and_comm]
    rw [h1, h2] at h; dsimp [W, B]; linarith
  have hclaim : ∀ S ⊆ I,
      (∀ T ⊆ S, (∏ j ∈ S \ T, (1 - x j)) * W T ≤ W S) ∧
      (∀ i ∈ I, i ∉ S → B i S ≤ x i * W S) := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hSI
      have hratio : ∀ T ⊆ S, (∏ j ∈ S \ T, (1 - x j)) * W T ≤ W S := by
        intro T hTS
        by_cases hne : (S \ T).Nonempty
        · obtain ⟨j, hj⟩ := hne
          obtain ⟨hjS, hjT⟩ := mem_sdiff.mp hj
          have hih := ih (S.erase j) (erase_ssubset hjS) ((erase_subset j S).trans hSI)
          have hTe : T ⊆ S.erase j := fun a ha => mem_erase.mpr ⟨fun h => hjT (h ▸ ha), hTS ha⟩
          have h2 := hih.2 j (hSI hjS) (notMem_erase j S)
          have hsd : S \ T = insert j (S.erase j \ T) := by
            ext a; simp only [mem_sdiff, mem_insert, mem_erase]; grind
          rw [hsd, prod_insert (by simp), mul_assoc]
          rw [show W S = W (S.erase j) - B j (S.erase j) by rw [← hWin, insert_erase hjS]]
          exact (mul_le_mul_of_nonneg_left (hih.1 T hTe)
            (sub_nonneg.mpr (hx j (hSI hjS)).2.le)).trans (by linarith)
        · have he := not_nonempty_iff_eq_empty.mp hne
          rw [he, prod_empty, one_mul, subset_antisymm hTS (sdiff_eq_empty_iff_subset.mp he)]
      refine ⟨hratio, fun i hi hiS => ?_⟩
      let T := S \ Γ i
      have hTS : T ⊆ S := sdiff_subset
      have hB1 : B i S ≤ B i T :=
        sum_le_sum_of_subset_of_nonneg (fun ω hω => by
          rcases mem_filter.mp hω with ⟨h1, h2⟩
          exact mem_filter.mpr ⟨h1, fun j hj => h2 j (hTS hj)⟩) (fun ω _ _ => hw ω)
      have hB2 : B i T ≤ p i * W T :=
        hcond i hi T (hTS.trans hSI) (fun h => hiS (hTS h)) disjoint_sdiff_self_left
      have hsub : S \ T ⊆ Γ i := fun a ha => by
        rcases mem_sdiff.mp ha with ⟨haS, haT⟩
        by_contra h; exact haT (mem_sdiff.mpr ⟨haS, h⟩)
      have hprod : ∏ j ∈ Γ i, (1 - x j) ≤ ∏ j ∈ S \ T, (1 - x j) := by
        rw [← prod_sdiff hsub]
        apply mul_le_of_le_one_left
        · exact prod_nonneg fun j hj => sub_nonneg.mpr (hx j (hSI (sdiff_subset hj))).2.le
        · exact prod_le_one
            (fun j hj => sub_nonneg.mpr (hx j (hΓ i hi (sdiff_subset hj))).2.le)
            (fun j hj => sub_le_self _ (hx j (hΓ i hi (sdiff_subset hj))).1)
      have hxi := (hx i hi).1
      refine (hB1.trans hB2).trans ((mul_le_mul_of_nonneg_right
        ((hp i hi).trans (mul_le_mul_of_nonneg_left hprod hxi))
        (show 0 ≤ W T from sum_nonneg fun ω _ => hw ω)).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hratio T hTS) hxi
  have hfin := (hclaim I subset_rfl).1 ∅ (empty_subset I)
  rw [sdiff_empty] at hfin
  have hWI : 0 < W I := lt_of_lt_of_le
    (mul_pos (prod_pos fun j hj => sub_pos.mpr (hx j hj).2) (by simpa [W] using hpos)) hfin
  by_contra h
  have hempty : univ.filter (fun ω : Fin M => ∀ j ∈ I, ω ∉ E j) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun ω hω => h ⟨ω, (mem_filter.mp hω).2⟩
  simp [W, hempty] at hWI
