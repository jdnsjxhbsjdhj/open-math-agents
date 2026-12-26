import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count edges across the exclusive parts by summing degrees on the smaller part. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G a b m N hTF hab hmax S hS x y
  let J := G.induce S
  let X (p q : V) := S ∩ (N p \ N q)
  have bound (p q : V) (hpq : ¬ G.Adj p q) (hsub : S ⊆ N p ∪ N q) :
      J.edgeSet.ncard ≤ (X p q).ncard * min m (X q p).ncard := by
    let L : Set S := Subtype.val ⁻¹' X p q
    let R : Set S := Subtype.val ⁻¹' X q p
    have bip : J.IsBipartiteWith L R := by
      constructor
      · rw [Set.disjoint_left]
        intro v hv hw
        exact hv.2.2 hw.2.1
      · intro v w hadj
        have hvw : G.Adj v.val w.val := hadj
        have split (z t : V) (hz : z ∈ N p) (ht : t ∈ S) (hzt : G.Adj z t) :
            z ∈ N p \ N q ∧ t ∈ N q \ N p := by
          have htp : t ∉ N p := fun h =>
            (G.isIndepSet_neighborSet_of_triangleFree hTF p) hz h hzt.ne hzt
          have htq := (hsub ht).resolve_left htp
          have hzq : z ∉ N q := fun h =>
            (G.isIndepSet_neighborSet_of_triangleFree hTF q) h htq hzt.ne hzt
          exact ⟨⟨hz, hzq⟩, ⟨htq, htp⟩⟩
        by_cases hv : v.val ∈ N p
        · obtain ⟨hv', hw'⟩ := split v.val w.val hv w.property hvw
          exact Or.inl ⟨⟨v.property, hv'⟩, ⟨w.property, hw'⟩⟩
        · have hw : w.val ∈ N p := by
            by_contra hwp
            exact (G.isIndepSet_neighborSet_of_triangleFree hTF q)
              ((hsub v.property).resolve_left hv) ((hsub w.property).resolve_left hwp) hvw.ne hvw
          obtain ⟨hw', hv'⟩ := split w.val v.val hw v.property hvw.symm
          exact Or.inr ⟨⟨v.property, hv'⟩, ⟨w.property, hw'⟩⟩
    let _ : Fintype S := Fintype.ofFinite S
    let _ : DecidableRel J.Adj := Classical.decRel _
    have hleft : L.ncard = (X p q).ncard := by
      apply Set.ncard_preimage_of_injective_subset_range Subtype.coe_injective
      rintro z hz
      exact ⟨⟨z, hz.1⟩, rfl⟩
    have hright : R.ncard = (X q p).ncard := by
      apply Set.ncard_preimage_of_injective_subset_range Subtype.coe_injective
      rintro z hz
      exact ⟨⟨z, hz.1⟩, rfl⟩
    have degreeBound (v : S) (hv : v ∈ L) : J.degree v ≤ min m (X q p).ncard := by
      have hvq : ¬ G.Adj v.val q := fun h => hv.2.2 h.symm
      have hne : v.val ≠ q := fun h => hpq (h ▸ hv.2.1)
      have hNR := J.isBipartiteWith_neighborSet_subset bip hv
      rw [← J.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_def,
        ← Set.ncard_eq_toFinset_card']
      apply le_min
      · refine le_trans (Set.ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.coe_injective.injOn)
          (hmax v.val q hne hvq)
        intro w hw
        exact ⟨hw, (hNR hw).2.1⟩
      · rw [← hright]
        exact Set.ncard_le_ncard hNR
    rw [Set.ncard_eq_toFinset_card']
    change #J.edgeFinset ≤ _
    rw [← J.isBipartiteWith_sum_degrees_eq_card_edges (s := L.toFinset) (t := R.toFinset)
      (by simpa only [Set.coe_toFinset] using bip), ← hleft, Set.ncard_eq_toFinset_card']
    simpa using (Finset.sum_le_sum fun v hv => degreeBound v (Set.mem_toFinset.mp hv))
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy]
    exact bound a b hab hS
  · rw [min_eq_right hyx, max_eq_left hyx]
    exact bound b a (fun h => hab h.symm) (by rwa [Set.union_comm])
