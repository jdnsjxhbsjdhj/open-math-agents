import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Each edge added by padding has an endpoint among the new vertices. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G k n E hdeg hhalf S
  by_cases hsize : n ≤ 2*S.ncard+1
  · exact (hhalf S hsize).trans_le (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  let s := S.toFinset
  have hs : #s = S.ncard := S.ncard_eq_toFinset_card'.symm
  have hs' : #s ≤ n/2 := by omega
  have hbig : n/2 ≤ #(univ : Finset V) := by simpa using Nat.div_le_self n 2
  obtain ⟨t, hst, ht, htcard⟩ := exists_subsuperset_card_eq s.subset_univ hs' hbig
  let F (u : Finset V) := G.edgeFinset.filter (fun e => e.toFinset ⊆ u)
  have hF (u : Finset V) : #(F u) = E (u : Set V) := by
    change #(F u) = (G.induce (u : Set V)).edgeSet.ncard
    rw [G.card_filter_edgeFinset_toFinset_subset u, Set.ncard_eq_toFinset_card']
    rfl
  have hsset : (s : Set V) = S := Set.coe_toFinset S
  have hts : (t : Set V).ncard = n/2 := by simpa using htcard
  have hlower := hhalf (t : Set V) (by omega)
  have hcover : F t ⊆ F s ∪ (t \ s).biUnion (fun v => G.incidenceFinset v) := by
    intro e he
    obtain ⟨heG, het⟩ := Finset.mem_filter.mp he
    by_cases hes : e.toFinset ⊆ s
    · exact mem_union_left _ (mem_filter.mpr ⟨heG, hes⟩)
    · simp only [Finset.subset_iff, not_forall] at hes
      obtain ⟨v, hve, hvs⟩ := hes
      have hv : v ∈ t \ s := mem_sdiff.mpr ⟨het hve, hvs⟩
      have hve' : v ∈ e := Sym2.mem_toFinset.mp hve
      have hinc : e ∈ G.incidenceFinset v :=
        (G.mem_incidenceFinset v e).mpr ⟨G.mem_edgeFinset.mp heG, hve'⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨v, hv, hinc⟩)
  have hbnd : #((t \ s).biUnion (fun v => G.incidenceFinset v)) ≤ #(t \ s)*k := by
    calc
      _ ≤ ∑ v ∈ t \ s, #(G.incidenceFinset v) := card_biUnion_le
      _ ≤ ∑ _v ∈ t \ s, k := sum_le_sum fun v _ => by
        rw [G.card_incidenceFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
          G.neighborFinset_def, ← Set.ncard_eq_toFinset_card']
        exact hdeg v
      _ = _ := by simp
  have hupper : #(F t) ≤ #(F s) + #(t \ s)*k :=
    (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_left hbnd _))
  rw [hF, hF, hsset, card_sdiff_of_subset hst, htcard, hs] at hupper
  exact hlower.trans_le (Nat.mul_le_mul_left _ hupper)
