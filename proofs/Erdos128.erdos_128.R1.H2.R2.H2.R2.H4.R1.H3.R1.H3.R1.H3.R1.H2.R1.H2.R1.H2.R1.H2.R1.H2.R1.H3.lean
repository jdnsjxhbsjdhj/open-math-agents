import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 states the same proposition as OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1,
-- solved in proofs/Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean (LTS 0d90fb4). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91/proofs/Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)

/-! Weight the deleted vertices and choose the cheaper orientation per label. -/

open Set
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  intro V _ G I K w
  dsimp only
  intro hI hK hIK hopt S Q D f
  intro hS hQ hSi hQi hSQ hDel hlabel
  let mass (v : V → ℕ) (P : Set V) : ℕ := ∑ x ∈ P.toFinite.toFinset,v x
  have massUnion (v : V → ℕ) (P M : Set V) (h : Disjoint P M) :
      mass v (P ∪ M) = mass v P + mass v M := by
    unfold mass
    rw [show (P ∪ M).toFinite.toFinset = P.toFinite.toFinset ∪ M.toFinite.toFinset by
      ext x
      simp]
    apply Finset.sum_union
    simpa only [Finset.disjoint_left, Set.Finite.mem_toFinset] using Set.disjoint_left.mp h

  have massDiff {P M : Set V} (h : M ⊆ P) : mass w (P \ M) + mass w M = mass w P := by
    rw [← massUnion w _ _ disjoint_sdiff_left, Set.sdiff_union_of_subset h]
  let I' := I \ D
  let K' := K \ D
  let W := I' ∪ K'
  let cost (P M : Set V) (c : V) :=
    mass w {x ∈ P | f x = c ∧ ∃ y ∈ M, G.Adj y x}
  let keep (c : V) := cost I' S c + cost K' Q c ≤ cost K' S c + cost I' Q c
  let U : Set V := {x | keep (f x)}
  let A := (I' ∩ U) ∪ (K' \ U)
  let B := (K' ∩ U) ∪ (I' \ U)
  have hW : W = (I ∪ K) \ D := Set.union_sdiff_distrib.symm
  have hI' : G.IsIndepSet I' := hI.mono Set.sdiff_subset
  have hK' : G.IsIndepSet K' := hK.mono Set.sdiff_subset
  have hd' : Disjoint I' K' := hIK.mono Set.sdiff_subset Set.sdiff_subset

  have flip {P R : Set V} (hP : G.IsIndepSet P) (hR : G.IsIndepSet R)
      (hPW : P ⊆ W) (hRW : R ⊆ W) :
      G.IsIndepSet ((P ∩ U) ∪ (R \ U)) := by
    intro x hx y hy hne hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hP hx.1 hy.1 hne hxy
    · have he := hlabel x (hPW hx.1) y (hRW hy.1) hxy
      exact hy.2 (show keep (f y) by
        rw [← he]
        exact hx.2)
    · have he := hlabel x (hRW hx.1) y (hPW hy.1) hxy
      exact hx.2 (show keep (f x) by
        rw [he]
        exact hy.2)
    · exact hR hx.1 hy.1 hne hxy
  have hA : G.IsIndepSet A := flip hI' hK' Set.subset_union_left Set.subset_union_right
  have hB : G.IsIndepSet B := flip hK' hI' Set.subset_union_right Set.subset_union_left
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Set.disjoint_left.mp hd' hx.1 hy.1
    · exact hy.2 hx.2
    · exact hx.2 hy.2
    · exact Set.disjoint_left.mp hd' hy.1 hx.1
  have hcover : A ∪ B = W := by
    ext x
    simp only [A, B, W, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    by_cases hx : x ∈ U <;> simp [hx, or_comm]
  have hsize : mass w A + mass w B + mass w D = mass w I + mass w K := by
    rw [← massUnion w A B hAB, hcover, hW, massDiff hDel,
      massUnion w I K hIK]

  let remove (P M : Set V) : Set V := {x ∈ P | ∃ y ∈ M, G.Adj y x}
  have remove_subset (P M : Set V) : remove P M ⊆ P := fun _ hx => hx.1
  have replace {P M : Set V} (hP : G.IsIndepSet P) (hM : G.IsIndepSet M) :
      G.IsIndepSet ((P \ remove P M) ∪ M) := by
    intro x hx y hy hne hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hP hx.1 hy.1 hne hxy
    · exact hx.2 ⟨hx.1, y, hy, hxy.symm⟩
    · exact hy.2 ⟨hy.1, x, hx, hxy⟩
    · exact hM hx hy hne hxy
  have outside {M : Set V} (hM : M ⊆ (I ∪ K)ᶜ) : Disjoint M (A ∪ B) := by
    rw [hcover, hW]
    exact Set.disjoint_left.mpr fun _ hx hy => hM hx hy.1
  have hSA : Disjoint S A := (outside hS).mono_right Set.subset_union_left
  have hSB : Disjoint S B := (outside hS).mono_right Set.subset_union_right
  have hQA : Disjoint Q A := (outside hQ).mono_right Set.subset_union_left
  have hQB : Disjoint Q B := (outside hQ).mono_right Set.subset_union_right
  have hdisj : Disjoint ((A \ remove A S) ∪ S) ((B \ remove B Q) ∪ Q) := by
    apply Set.disjoint_union_left.mpr
    exact ⟨Set.disjoint_union_right.mpr
        ⟨hAB.mono Set.sdiff_subset Set.sdiff_subset, hQA.symm.mono_left Set.sdiff_subset⟩,
      Set.disjoint_union_right.mpr ⟨hSB.mono_right Set.sdiff_subset, hSQ⟩⟩
  have hbound := hopt _ _ (replace hA hSi) (replace hB hQi) hdisj
  change mass w ((A \ remove A S) ∪ S) + mass w ((B \ remove B Q) ∪ Q) ≤
    mass w I + mass w K at hbound
  rw [massUnion w _ _ (hSA.symm.mono_left Set.sdiff_subset),
    massUnion w _ _ (hQB.symm.mono_left Set.sdiff_subset)] at hbound
  have hsplitA := massDiff (remove_subset A S)
  have hsplitB := massDiff (remove_subset B Q)
  have hexchange : mass w S + mass w Q ≤ mass w D + (mass w (remove A S) + mass w (remove B Q)) := by
    omega

  have sum_cost (P M : Set V) : mass w (remove P M) = ∑ c, cost P M c := by
    let t := (remove P M).toFinite.toFinset
    have ht : (t : Set V).MapsTo f (Finset.univ : Finset V) := by simp
    have hcard := (Finset.sum_fiberwise_of_maps_to ht w).symm
    have hfiber (c : V) :
        t.filter (fun x => f x = c) = ({x ∈ P | f x = c ∧ ∃ y ∈ M, G.Adj y x} : Set V).toFinite.toFinset := by
      ext x
      simp only [t, Finset.mem_filter, Set.Finite.mem_toFinset, remove, Set.mem_ofPred_eq]
      tauto
    simp_rw [hfiber] at hcard
    simpa only [t, cost, mass] using hcard
  have oriented_cost (P R M : Set V) (c : V) :
      cost ((P ∩ U) ∪ (R \ U)) M c = if keep c then cost P M c else cost R M c := by
    classical
    split <;> rename_i hc
    all_goals
      apply congrArg (mass w)
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
      by_cases hx : f x = c
      · simp [hx, U, hc]
      · simp [hx]
  have hcost (c : V) : cost A S c + cost B Q c =
      min (cost I' S c + cost K' Q c) (cost K' S c + cost I' Q c) := by
    rw [oriented_cost I' K' S c, oriented_cost K' I' Q c]
    by_cases hc : keep c
    · rw [if_pos hc, if_pos hc, min_eq_left hc]
    · rw [if_neg hc, if_neg hc, min_eq_right (le_of_not_ge hc)]
  rw [sum_cost A S, sum_cost B Q, ← Finset.sum_add_distrib] at hexchange
  simpa only [hcost] using hexchange
