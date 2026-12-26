import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-!
After the deletion, flip the components that do not meet a neighbor on
the second side. Exchange the outside independent set for its remaining
neighbors on the first side.
-/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G I K S D
  dsimp only
  intro hI hK hd hopt hST hS hDel
  let I' := I \ D
  let K' := K \ D
  let W := I' ∪ K'
  have hW : W = (I ∪ K) \ D := Set.union_sdiff_distrib.symm
  have hIs : G.IsIndepSet I' := hI.mono Set.sdiff_subset
  have hKs : G.IsIndepSet K' := hK.mono Set.sdiff_subset
  have hds : Disjoint I' K' := hd.mono Set.sdiff_subset Set.sdiff_subset
  have hsplitW : W.ncard + D.ncard = I.ncard + K.ncard := by
    rw [hW, Set.ncard_sdiff_add_ncard_of_subset hDel, Set.ncard_union_eq hd]
  -- Mark the surviving components with a neighbor of S on the K side.
  let U : Set V := {a | ∃ p q : W, p.val = a ∧ q.val ∈ K ∧
    (∃ s ∈ S, G.Adj s q.val) ∧ (G.induce W).Reachable p q}
  have closed {x y : V} (hx : x ∈ U) (hy : y ∈ W) (hxy : G.Adj x y) :
      y ∈ U := by
    obtain ⟨p, q, hp, hq, hSQ, hr⟩ := hx
    have hstep : (G.induce W).Adj ⟨y, hy⟩ p := by
      change G.Adj y p.val
      rw [hp]
      exact hxy.symm
    exact ⟨⟨y, hy⟩, q, rfl, hq, hSQ, hstep.reachable.trans hr⟩
  let A := (I' ∩ U) ∪ (K' \ U)
  let B := (K' ∩ U) ∪ (I' \ U)
  have flip {P Q : Set V} (hP : G.IsIndepSet P) (hQ : G.IsIndepSet Q)
      (hQW : Q ⊆ W) :
      G.IsIndepSet ((P ∩ U) ∪ (Q \ U)) := by
    intro x hx y hy hne hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hP hx.1 hy.1 hne hxy
    · exact hy.2 (closed hx.2 (hQW hy.1) hxy)
    · exact hx.2 (closed hy.2 (hQW hx.1) hxy.symm)
    · exact hQ hx.1 hy.1 hne hxy
  have hA : G.IsIndepSet A := flip hIs hKs Set.subset_union_right
  have hB : G.IsIndepSet B := flip hKs hIs Set.subset_union_left
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Set.disjoint_left.mp hds hx.1 hy.1
    · exact hy.2 hx.2
    · exact hx.2 hy.2
    · exact Set.disjoint_left.mp hds hy.1 hx.1
  have hcover : A ∪ B = W := by
    ext x
    simp only [A, B, W, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    by_cases hx : x ∈ U <;> simp [hx, or_comm]
  have hcard : A.ncard + B.ncard = W.ncard := by
    rw [← Set.ncard_union_eq hAB, hcover]
  -- Flip the unmarked components and delete the remaining neighbors on the A side.
  let N := {y ∈ A | ∃ s ∈ S, G.Adj s y}
  have hN : N = {y ∈ I' | (∃ x ∈ S, G.Adj x y) ∧ y ∈ U} := by
    ext y
    constructor
    · rintro ⟨hy, hSy⟩
      rcases hy with hy | hy
      · exact ⟨hy.1, hSy, hy.2⟩
      · let z : W := ⟨y, Or.inr hy.1⟩
        exact (hy.2 ⟨z, z, rfl, hy.1.1, hSy, SimpleGraph.Reachable.refl z⟩).elim
    · rintro ⟨hy, hSy, hU⟩
      exact ⟨Or.inl ⟨hy, hU⟩, hSy⟩
  have houtside : Disjoint S (A ∪ B) := by
    rw [hcover, hW]
    exact Set.disjoint_left.mpr fun _ hx hy => hST hx hy.1
  have hSA : Disjoint S A := houtside.mono_right Set.subset_union_left
  have hSB : Disjoint S B := houtside.mono_right Set.subset_union_right
  have hNA : N ⊆ A := fun _ hy => hy.1
  let L := (A \ N) ∪ S
  have hL : G.IsIndepSet L := by
    intro x hx y hy hne hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hA hx.1 hy.1 hne hxy
    · exact hx.2 ⟨hx.1, y, hy, hxy.symm⟩
    · exact hy.2 ⟨hy.1, x, hx, hxy⟩
    · exact hS hx hy hne hxy
  have hLB : Disjoint L B :=
    Set.disjoint_union_left.mpr ⟨hAB.mono_left Set.sdiff_subset, hSB⟩
  have hnone : Disjoint (A \ N) S := hSA.symm.mono_left Set.sdiff_subset
  have hbound := hopt L B hL hB hLB
  change ((A \ N) ∪ S).ncard + B.ncard ≤ I.ncard + K.ncard at hbound
  rw [Set.ncard_union_eq hnone, ← hsplitW, ← hcard] at hbound
  have hsplit := Set.ncard_sdiff_add_ncard_of_subset hNA
  change S.ncard ≤ D.ncard + ({y ∈ I' | (∃ x ∈ S, G.Adj x y) ∧ y ∈ U} : Set V).ncard
  rw [← hN]
  omega
