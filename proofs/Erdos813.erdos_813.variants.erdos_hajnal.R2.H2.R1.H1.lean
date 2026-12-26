import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R2_H2_R1

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2_H2_R1.H1 := by
  classical
  intro n G S h
  have bound (k : ℕ) (T : Finset (Fin n))
      (small : ∀ A ⊆ T, G.IsIndepSet A → A.card ≤ k) :
      T.card + 1 ≤ (G.cliqueNum + 1) ^ k := by
    induction k generalizing T with
    | zero =>
      have ht : T = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have := small {x} (singleton_subset_iff.mpr hx) (by simp [IsIndepSet])
        simp at this
      simp [ht]
    | succ k ih =>
      obtain ⟨C, hc, hmax⟩ := exists_max_image
        (T.powerset.filter fun (U : Finset (Fin n)) => G.IsClique U) card
        ⟨∅, by simp [isClique_empty]⟩
      obtain ⟨sub, cl⟩ := mem_filter.mp hc
      have ct := mem_powerset.mp sub
      -- Each vertex outside C misses a vertex of C by maximality.
      let D := fun x => T.filter fun y => x ≠ y ∧ ¬ G.Adj x y
      have cover : T ⊆ C.biUnion (fun x => insert x (D x)) := by
        intro y hy
        apply mem_biUnion.mpr
        by_cases yc : y ∈ C
        · exact ⟨y, yc, mem_insert_self _ _⟩
        by_contra bad
        have bigger : G.IsClique (↑(insert y C) : Set (Fin n)) := by
          rw [coe_insert, isClique_insert]
          refine ⟨cl, ?_⟩
          intro x hx ne
          by_contra nadj
          exact bad ⟨x, hx, mem_insert_of_mem (mem_filter.mpr
            ⟨hy, ne.symm, fun a => nadj a.symm⟩)⟩
        have := hmax (insert y C) (mem_filter.mpr
          ⟨mem_powerset.mpr (insert_subset hy ct), bigger⟩)
        rw [card_insert_of_notMem yc] at this
        omega
      have sizes (x : Fin n) (hx : x ∈ C) :
          (insert x (D x)).card ≤ (G.cliqueNum + 1) ^ k := by
        apply (card_insert_le _ _).trans
        apply ih
        intro A ha ia
        have xa : x ∉ A := fun m => (mem_filter.mp (ha m)).2.1 rfl
        have ind : G.IsIndepSet (↑(insert x A) : Set (Fin n)) := by
          rw [← isClique_compl, coe_insert, isClique_insert]
          exact ⟨by simpa using ia, fun y hy _ => (mem_filter.mp (ha hy)).2⟩
        have := small (insert x A) (insert_subset (ct hx)
          (ha.trans (filter_subset _ _))) ind
        rw [card_insert_of_notMem xa] at this
        omega
      have le := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ sizes)
      rw [pow_succ, mul_add, mul_one, mul_comm _ G.cliqueNum]
      have pos : 0 < (G.cliqueNum + 1) ^ k := by positivity
      have := le.trans (Nat.mul_le_mul_right _ cl.card_le_cliqueNum)
      omega
  exact (Nat.le_succ _).trans (bound 3 S h)
