import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! Count the edges gained and lost in a degree-preserving vertex exchange. -/

open Set
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G A B
  dsimp only
  intro hA hB hAB hmin x hx y hy hxy hdegree
  let C := A \ {y}
  let P := insert x C
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let N := G.neighborSet
  let w (v : V) := (1 + ∑ z,(N z).ncard) + (N v).ncard
  let m (S : Set V) := ∑ v ∈ S.toFinite.toFinset, w v
  have hxA : x ∉ A := fun hxA => hx (Or.inl hxA)
  have hxB : x ∉ B := fun hxB => hx (Or.inr hxB)
  have hyB : y ∉ B := fun hyB => Set.disjoint_left.mp hAB hy hyB
  have hyC : y ∉ C := fun h => h.2 rfl
  have hxC : x ∉ C := fun h => hxA h.1
  have hAy : insert y C = A := by
    rw [show C = A \ {y} from rfl, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hy]
  have hPC : G.IsIndepSet C := hA.mono Set.sdiff_subset
  have hxN : Disjoint (N x) C := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hzC
    exact hzC.2 (hxy ⟨hz, hzC.1⟩)
  have hyN : Disjoint (N y) C := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hzC
    exact hA hy hzC.1 (Ne.symm hzC.2) hz
  have hP : G.IsIndepSet P := by
    intro a ha b hb hab h
    rcases Set.mem_insert_iff.mp ha with rfl | haC
    · rcases Set.mem_insert_iff.mp hb with rfl | hbC
      · exact hab rfl
      · exact Set.disjoint_left.mp hxN h hbC
    · rcases Set.mem_insert_iff.mp hb with rfl | hbC
      · exact Set.disjoint_left.mp hxN h.symm haC
      · exact hPC haC hbC hab h
  have hPB : Disjoint P B := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hzB
    rcases Set.mem_insert_iff.mp hz with rfl | hzC
    · exact hxB hzB
    · exact Set.disjoint_left.mp hAB hzC.1 hzB
  have hmass (z : V) (hz : z ∉ C) : m (insert z C) = w z + m C := by
    have hf : (insert z C).toFinite.toFinset = insert z C.toFinite.toFinset := by
      ext v
      simp
    unfold m
    rw [hf, Finset.sum_insert (by simpa using hz)]
  have hmassEq : m P = m A := by
    change m (insert x C) = m A
    rw [← hAy, hmass x hxC, hmass y hyC]
    change (1 + ∑ z,(N z).ncard) + (N x).ncard + m C =
      (1 + ∑ z,(N z).ncard) + (N y).ncard + m C
    rw [hdegree]
  have hedgeLe : E (A ∪ B) ≤ E (P ∪ B) :=
    hmin P B hP hB hPB (congrArg (· + m B) hmassEq)
  have hins (S : Set V) (z : V) (hz : z ∉ S) :
      E (insert z S) = E S + (N z ∩ S).ncard := by
    let T : Set V := insert z S
    let p : T := ⟨z, Set.mem_insert z S⟩
    let H := G.induce T
    let D : Set T := {p}ᶜ
    have hsub (u : D) : (u.val : V) ∈ S := by
      rcases Set.mem_insert_iff.mp u.val.property with hu | hu
      · exact False.elim (u.property (Subtype.ext hu))
      · exact hu
    let f : H.induce D ≃g G.induce S :=
      { toFun := fun u => ⟨u.val.val, hsub u⟩
        invFun := fun u => ⟨⟨u.val, Set.mem_insert_of_mem z u.property⟩,
          by
            intro he
            have hueq : u.val = z := congrArg Subtype.val (show _ = p from he)
            exact hz (hueq ▸ u.property)⟩
        left_inv := fun u => Subtype.ext (Subtype.ext rfl)
        right_inv := fun u => Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    let e : H.neighborSet p ≃ (N z ∩ S : Set V) :=
      { toFun := fun u => ⟨u.val.val, u.property, hsub ⟨u.val,
          fun he => (show G.Adj z (u.val : V) from u.property).ne
            (congrArg Subtype.val (show _ = p from he)).symm⟩⟩
        invFun := fun u => ⟨⟨u.val, Set.mem_insert_of_mem z u.property.2⟩, u.property.1⟩
        left_inv := fun u => Subtype.ext (Subtype.ext rfl)
        right_inv := fun u => Subtype.ext rfl }
    have hDel : (H.induce D).edgeFinset.card = (G.induce S).edgeFinset.card :=
      f.card_edgeFinset_eq
    have hDeg : H.degree p = (N z ∩ S).ncard := by
      rw [← H.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
      exact Set.ncard_congr' e
    have hDiff := H.card_edgeFinset_induce_compl_singleton p
    rw [H.card_edgeFinset_deleteIncidenceSet] at hDiff
    change (H.induce D).edgeFinset.card = H.edgeFinset.card - H.degree p at hDiff
    have hle := H.degree_le_card_edgeFinset (v := p)
    change H.edgeSet.ncard = (G.induce S).edgeSet.ncard + (N z ∩ S).ncard
    rw [← Set.fintypeCard_eq_ncard H.edgeSet,
      ← Set.fintypeCard_eq_ncard (G.induce S).edgeSet, H.card_edgeSet, (G.induce S).card_edgeSet]
    omega
  have hswap (z : V) (hzC : z ∉ C) (hzB : z ∉ B) (hzN : Disjoint (N z) C) :
      E (insert z C ∪ B) = E (C ∪ B) + (N z ∩ B).ncard := by
    have hcap : N z ∩ (C ∪ B) = N z ∩ B := by
      rw [Set.inter_union_distrib_left, hzN.inter_eq, Set.empty_union]
    rw [Set.insert_union, hins (C ∪ B) z (fun hz => hz.elim hzC hzB), hcap]
  rw [← hAy, hswap y hyC hyB hyN, show P = insert x C from rfl, hswap x hxC hxB hxN] at hedgeLe
  change (N y ∩ B).ncard ≤ (N x ∩ B).ncard
  omega
