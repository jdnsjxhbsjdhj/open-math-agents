import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R1_H1_R2

-- Step Erdos30.erdos_30.variants.O_one.R1.H1.R2.H2: hypothesis H2 of reduction Erdos30.erdos_30.variants.O_one.R1.H1.R2
-- Credit: @derek1403
-- Take a matching M of maximum size among the edges inside A and let T be its union. T has at
-- most 4 |M| <= 4k points, and an edge missing T could be added to M.

theorem OMA.solution : OMA.R_Erdos30_erdos_30_variants_O_one_R1_H1_R2.H2 := by
  unfold OMA.R_Erdos30_erdos_30_variants_O_one_R1_H1_R2.H2
  classical
  intro A P k hcard hk
  let Cand := ((A.powerset.filter P).powerset).filter
    (fun M : Finset (Finset ℕ) => (M : Set (Finset ℕ)).PairwiseDisjoint id)
  have hne : Cand.Nonempty := ⟨∅, by simp [Cand]⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image Cand Finset.card hne
  simp only [Cand, Finset.mem_filter, Finset.mem_powerset] at hM
  obtain ⟨hMsub, hMdisj⟩ := hM
  have hMedge : ∀ E ∈ M, E ⊆ A ∧ P E := by
    intro E hE
    have := hMsub hE
    rw [Finset.mem_filter, Finset.mem_powerset] at this
    exact this
  refine ⟨M.biUnion id, ?_, ?_⟩
  · calc (M.biUnion id).card ≤ ∑ E ∈ M, E.card := Finset.card_biUnion_le
      _ ≤ ∑ _E ∈ M, 4 := Finset.sum_le_sum fun E hE => (hcard E (hMedge E hE).2).2
      _ = 4 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * k := Nat.mul_le_mul_left 4 (hk M hMedge hMdisj)
  · intro E hEA hPE hd
    have hEne : E.Nonempty := Finset.card_pos.mp (by have := (hcard E hPE).1; omega)
    have hEnot : E ∉ M := by
      intro hEM
      obtain ⟨x, hx⟩ := hEne
      exact Finset.disjoint_left.mp hd hx (Finset.mem_biUnion.mpr ⟨E, hEM, hx⟩)
    have hins : insert E M ∈ Cand := by
      simp only [Cand, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro F hF
        rw [Finset.mem_insert] at hF
        rcases hF with rfl | hF
        · rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨hEA, hPE⟩
        · exact hMsub hF
      · rw [Finset.coe_insert]
        refine hMdisj.insert fun F hF _ => ?_
        exact hd.mono_right (fun x hx => Finset.mem_biUnion.mpr ⟨F, hF, hx⟩)
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hEnot] at this
    omega
