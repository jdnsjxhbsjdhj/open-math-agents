import OMAReductions.R_Erdos151_erdos_151_R1_H1_R3

/-!
The closed neighborhoods of a maximum independent subset of `r` cover `r`.
Each has at most `D + 1` vertices, giving the greedy independent set bound.
-/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R1_H1_R3.H1 := by
  intro m D G hD r
  -- Choose a largest independent subset of r.
  let candidates := r.powerset.filter fun t : Finset (Fin m) => G.IsIndepSet ↑t
  have hne : candidates.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    rw [Finset.coe_empty]
    exact Set.pairwise_empty _
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image candidates Finset.card hne
  obtain ⟨hsub, hind⟩ := Finset.mem_filter.mp hs
  have hsr := Finset.mem_powerset.mp hsub
  refine ⟨s, hsr, hind, ?_⟩
  -- Any uncovered vertex could be added to s.
  let closed := fun x => insert x (Finset.univ.filter (G.Adj x))
  have cover : r ⊆ s.biUnion closed := by
    intro x hx
    by_contra hmiss
    have hxs : x ∉ s := fun h => hmiss (Finset.mem_biUnion.mpr
      ⟨x, h, Finset.mem_insert_self _ _⟩)
    have hfree : ∀ y ∈ s, ¬ G.Adj y x := by
      intro y hy hyx
      exact hmiss (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩)⟩)
    have hnew : insert x s ∈ candidates := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hsr), ?_⟩
      rw [Finset.coe_insert]
      exact Set.Pairwise.insert hind fun y hy _ => ⟨fun h => hfree y hy h.symm, hfree y hy⟩
    have hle := hmax _ hnew
    rw [Finset.card_insert_of_notMem hxs] at hle
    exact Nat.not_succ_le_self _ hle
  calc
    r.card ≤ (s.biUnion closed).card := Finset.card_le_card cover
    _ ≤ ∑ x ∈ s, (closed x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ s, (D + 1) := Finset.sum_le_sum fun x _ =>
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hD x))
    _ = s.card * (D + 1) := by simp
