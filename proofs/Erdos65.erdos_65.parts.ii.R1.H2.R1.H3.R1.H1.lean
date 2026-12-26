import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H3_R1

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H3_R1.H1 := by
  classical
  intro a V inst hV G hd hg
  obtain ⟨x⟩ := hV
  have degree (y : V) : a + 1 ≤ (G.neighborFinset y).card := by
    have h := hd y
    rw [← G.coe_neighborFinset y, Set.ncard_coe_finset] at h
    exact h
  have tri {y z : V} (hy : G.Adj x y) (hz : G.Adj x z) (e : G.Adj y z) : False := by
    let p := Walk.cons hy (.cons e (.cons hz.symm .nil))
    have hp : p.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
      simp [p, e.ne, hy.ne.symm, hz.ne.symm]
    exact (by decide : ¬ 4 < 3) (hg _ ⟨x, p, hp, rfl⟩)
  let B := fun y => (insert y (G.neighborFinset y)).erase x
  have dis : (↑(G.neighborFinset x) : Set V).PairwiseDisjoint B := by
    intro y hy z hz hne
    have ey := (G.mem_neighborFinset _ _).mp hy
    have ez := (G.mem_neighborFinset _ _).mp hz
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    simp only [B, mem_erase, mem_insert, mem_neighborFinset] at hw hw'
    obtain ⟨hx, rfl | e⟩ := hw
    · exact hw'.2.elim hne (fun h => tri ez ey h)
    obtain ⟨_, rfl | f⟩ := hw'
    · exact tri ey ez e
    let p := Walk.cons ey (.cons e (.cons f.symm (.cons ez.symm .nil)))
    have hp : p.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
      simp [p, e.ne, hne, ey.ne.symm, f.ne.symm, hx, ez.ne.symm]
    exact (by decide : ¬ 4 < 4) (hg _ ⟨x, p, hp, rfl⟩)
  let U := (G.neighborFinset x).biUnion B
  have fresh : x ∉ U := by simp [U, B]
  have lower : (a+1)^2 ≤ U.card := by
    unfold U
    rw [card_biUnion dis, pow_two]
    calc
      _ ≤ (G.neighborFinset x).card * (a+1) := Nat.mul_le_mul_right _ (degree x)
      _ = ∑ _y ∈ G.neighborFinset x, (a+1) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro y hy
        have h : x ∈ insert y (G.neighborFinset y) :=
          mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hy).symm)
        unfold B
        rw [card_erase_of_mem h, card_insert_of_notMem (by simp)]
        exact degree y
  have upper := card_le_univ (insert x U)
  rw [card_insert_of_notMem fresh] at upper
  exact (Nat.add_le_add_right lower 1).trans upper
