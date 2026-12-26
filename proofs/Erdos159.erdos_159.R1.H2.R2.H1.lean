import OMAReductions.R_Erdos159_erdos_159_R1_H2_R2

open SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H2_R2.H1 := by
  intro m G I free hi mx
  have add (x : Fin m) (S : Finset (Fin m)) (hs : G.IsIndepSet S)
      (h : ∀ z ∈ S, ¬ G.Adj x z) : G.IsIndepSet (insert x S : Finset (Fin m)) := by
    intro a ha b hb ne
    rcases Finset.mem_insert.mp ha with rfl | haS <;>
      rcases Finset.mem_insert.mp hb with rfl | hbS
    · exact (ne rfl).elim
    · exact h _ hbS
    · exact fun e => h _ haS e.symm
    · exact hs haS hbS ne
  let B := fun y : Fin m => Finset.univ.filter (fun x =>
    (x = y ∨ G.Adj x y) ∧ ∀ z ∈ I.erase y, ¬ G.Adj x z)
  have cover : Finset.univ.filter (fun x => (I.filter (G.Adj x)).card ≤ 1) ⊆
      I.biUnion B := by
    intro x hx
    apply Finset.mem_biUnion.mpr
    by_cases xi : x ∈ I
    · exact ⟨x,xi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl,
        fun z hz e => hi xi (Finset.mem_erase.mp hz).2 e.ne e⟩⟩
    have hit : ∃ y ∈ I, G.Adj x y := by
      by_contra! h
      have t := mx _ (add x I hi h)
      rw [Finset.card_insert_of_notMem xi] at t
      omega
    obtain ⟨y,hy,e⟩ := hit
    refine ⟨y,hy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr e,?_⟩⟩
    intro z hz a
    exact (Finset.mem_erase.mp hz).1 (Finset.card_le_one_iff.mp (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hz).2,a⟩) (Finset.mem_filter.mpr ⟨hy,e⟩))
  have bound (y : Fin m) (hy : y ∈ I) : (B y).card ≤ 3 := by
    let K := I.erase y
    have sub : K ⊆ I := Finset.erase_subset _ _
    have outside (x : Fin m) (hx : x ∈ B y) : x ∉ K := by
      intro hk
      rcases (Finset.mem_filter.mp hx).2.1 with eq | e
      · exact (Finset.mem_erase.mp hk).1 eq
      · exact hi (sub hk) hy e.ne e
    have cl : G.IsClique (B y) := by
      intro a ha b hb ne
      by_contra h
      have ik : G.IsIndepSet K := fun _ hx _ hz d => hi (sub hx) (sub hz) d
      have ib := add b K ik (Finset.mem_filter.mp hb).2.2
      have t := mx _ (add a _ ib (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact h
        · exact (Finset.mem_filter.mp ha).2.2 z hz))
      have na : a ∉ insert b K := by simp [ne, outside a ha]
      rw [Finset.card_insert_of_notMem na, Finset.card_insert_of_notMem (outside b hb)] at t
      have k : K.card = I.card - 1 := Finset.card_erase_of_mem hy
      omega
    by_contra! big
    obtain ⟨S,ss,cs⟩ := Finset.exists_subset_card_eq (show 4 ≤ (B y).card by omega)
    apply free
    apply IsContained.mono_left (show cycleGraph 4 ≤ completeGraph (Fin 4) from le_top)
    apply (G.not_cliqueFree_iff_top_isContained 4).mp
    exact fun cf => cf S ⟨SimpleGraph.IsClique.subset ss cl,cs⟩
  calc
    _ ≤ (I.biUnion B).card := Finset.card_le_card cover
    _ ≤ ∑ y ∈ I, (B y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ I, 3 := Finset.sum_le_sum bound
    _ = 3 * I.card := by simp [Nat.mul_comm]
