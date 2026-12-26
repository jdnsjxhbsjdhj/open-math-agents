import OMAReductions.R_Erdos642_erdos_642_R1_H1_R2

/-
Proof of `Erdos642.erdos_642.R1.H1.R2.H1`:
Separation bookkeeping for graphs in which every cycle has more vertices than chords.
-/

-- Credit: @GusEllerm

namespace OMA.R_Erdos642_erdos_642_R1_H1_R2

/-- Restricting `G` to a vertex set `S` (renumbered by `Fin m`) keeps the cycle condition and
keeps every edge of `G` with both ends in `S`. -/
private lemma restrict {n m : ℕ} {G : SimpleGraph (Fin n)}
    (hG : Erdos642.CyclesHaveMoreVerticesThanChords G) (S : Finset (Fin n)) (h : S.card = m) :
    ∃ F : SimpleGraph (Fin m), Erdos642.CyclesHaveMoreVerticesThanChords F ∧
      (G.edgeSet ∩ S.sym2).ncard ≤ F.edgeSet.ncard := by
  let f := S.orderEmbOfFin h
  have hf : Function.Injective (SimpleGraph.Hom.comap f G) := f.injective
  refine ⟨G.comap f, fun v c hc => (Set.ncard_le_ncard_of_injOn _ ?_
    (Sym2.map.injective hf).injOn).trans_lt ((hG _ _ (hc.map hf)).trans_eq (c.length_map _)),
    (Set.ncard_le_ncard ?_).trans (Set.ncard_image_le (f := Sym2.map f))⟩
  · -- a chord of `c` maps to a chord of the image cycle
    rintro e ⟨h1, h2, h3⟩
    refine ⟨SimpleGraph.Hom.map_mem_edgeSet _ h1, by
      rwa [SimpleGraph.Walk.edges_map, List.mem_map_of_injective (Sym2.map.injective hf)], ?_⟩
    induction e
    simp_all
  · -- an edge inside `S` comes from an edge of the restriction
    rintro e ⟨he, hS⟩
    induction e
    obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.1 hS
    obtain ⟨i, rfl⟩ := (S.range_orderEmbOfFin h).ge hx
    obtain ⟨j, rfl⟩ := (S.range_orderEmbOfFin h).ge hy
    exact ⟨s(i, j), he, rfl⟩

end OMA.R_Erdos642_erdos_642_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos642_erdos_642_R1_H1_R2.H1 := by
  intro k n hk G hG
  refine ⟨fun hn => ?_, fun hgt A B hA hB hAB hABi hcross => ?_⟩
  · nlinarith [Erdos642.le_maxEdges G hG, Erdos642.maxEdges_le_choose_two n,
      Nat.choose_le_pow n 2]
  by_cases h : 2 * k ≤ A.card ∧ 2 * k ≤ B.card
  · -- both bags are large: restrict to each bag
    obtain ⟨F, hF, h1⟩ := OMA.R_Erdos642_erdos_642_R1_H1_R2.restrict hG A rfl
    obtain ⟨J, hJ, h2⟩ := OMA.R_Erdos642_erdos_642_R1_H1_R2.restrict hG B rfl
    have h3 := Finset.card_union_add_card_inter A B
    rw [hAB, Finset.card_fin] at h3
    have h4 : G.edgeSet ⊆ G.edgeSet ∩ A.sym2 ∪ G.edgeSet ∩ B.sym2 := by
      intro e he
      induction e with
      | _ x y =>
        have := hcross x y
        have := hcross y x
        have : x ∈ A ∪ B := hAB ▸ Finset.mem_univ x
        have : y ∈ A ∪ B := hAB ▸ Finset.mem_univ y
        simp only [Set.mem_union, Set.mem_inter_iff, Finset.mem_coe, Finset.mk_mem_sym2_iff,
          SimpleGraph.mem_edgeSet, Finset.mem_union] at *
        have := he.symm
        tauto
    have := (Set.ncard_le_ncard h4).trans (Set.ncard_union_le _ _)
    refine .inr ⟨_, _, ?_, ?_, ?_, ?_, ?_, F, J, hF, hJ, ?_⟩ <;> omega
  · -- a small bag: delete a vertex whose neighbours all lie in it
    left
    obtain ⟨S, v, hS, hv⟩ : ∃ S : Finset (Fin n), ∃ v, S.card < 2 * k ∧ ∀ w, G.Adj v w → w ∈ S := by
      simp only [ne_eq, Finset.eq_univ_iff_forall, not_forall] at hA hB
      obtain ⟨u, hu⟩ := hA
      obtain ⟨v, hv⟩ := hB
      by_cases h' : A.card < 2 * k
      · exact ⟨A, v, h', fun w h => not_not.1 fun hw => hcross w v hw hv h.symm⟩
      · exact ⟨B, u, by omega, fun w h => not_not.1 fun hw => hcross u w hu hw h⟩
    obtain ⟨F, hF, h1⟩ :=
      OMA.R_Erdos642_erdos_642_R1_H1_R2.restrict (m := n - 1) hG (Finset.univ.erase v) (by simp)
    have h2 : G.edgeSet ⊆ G.edgeSet ∩ (Finset.univ.erase v).sym2 ∪ (s(v, ·)) '' S := by
      intro e he
      by_cases h : v ∈ e
      · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 h
        exact Or.inr ⟨w, hv w he, rfl⟩
      · exact Or.inl ⟨he, Finset.mem_sym2_iff.2 fun a ha => by simp [ha.ne_of_notMem h]⟩
    have := (Set.ncard_le_ncard h2).trans (Set.ncard_union_le _ _)
    have := (Set.ncard_image_le (f := (s(v, ·))) (s := S)).trans_eq (Set.ncard_coe_finset S)
    exact ⟨F, hF, by omega⟩
