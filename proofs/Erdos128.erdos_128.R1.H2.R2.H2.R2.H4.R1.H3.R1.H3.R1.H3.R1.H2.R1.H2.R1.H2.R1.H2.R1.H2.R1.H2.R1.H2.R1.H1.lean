import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Partition both neighborhoods into the two independent sides and the reserve. -/

open Set

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G A B
  dsimp only
  intro hTF hA hAB x hx y hy hxy hd hcross hAdj
  let N := G.neighborSet
  let T := (A ∪ B)ᶜ
  let c (z : V) (S : Set V) := (N z ∩ S).ncard
  change c y B ≤ c x B at hcross
  change 2 * c y B ≤ B.ncard ∧ 1 + c x T ≤ c y T
  have hdis : Disjoint (N x ∩ B) (N y ∩ B) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    exact hTF {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hAdj, hz.1, hz'.1⟩)
  have hub : c x B + c y B ≤ B.ncard := by
    rw [show c x B + c y B = ((N x ∩ B) ∪ (N y ∩ B)).ncard from
      (Set.ncard_union_eq hdis).symm]
    exact Set.ncard_le_ncard (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
  have hpartition (z : V) : (N z).ncard = c z A + c z B + c z T := by
    have hdis₁ : Disjoint (N z ∩ A) (N z ∩ B) :=
      hAB.mono Set.inter_subset_right Set.inter_subset_right
    have hdis₂ : Disjoint (N z ∩ (A ∪ B)) (N z ∩ T) :=
      disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
    calc
      (N z).ncard = ((N z ∩ (A ∪ B)) ∪ (N z ∩ T)).ncard := by
        rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
      _ = c z A + c z B + c z T := by
        rw [Set.ncard_union_eq hdis₂, Set.inter_union_distrib_left, Set.ncard_union_eq hdis₁]
  have hxA : N x ∩ A = {y} :=
    Set.Subset.antisymm hxy (Set.singleton_subset_iff.mpr ⟨hAdj, hy⟩)
  have hyA : N y ∩ A = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro z hz
    exact hA hy hz.2 (show G.Adj y z from hz.1).ne hz.1
  have h₁ : c x A = 1 := by simp [c, hxA]
  have h₀ : c y A = 0 := by simp [c, hyA]
  rw [hpartition x, hpartition y, h₁, h₀] at hd
  omega
