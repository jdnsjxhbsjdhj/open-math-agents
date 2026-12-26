import OMAReductions.R_Erdos568_erdos_568_R1_H2_R2

/-! Erdős 568, step Erdos568.erdos_568.R1.H2.R2.H1. Every graph on two vertices
has the Ramsey size bound with constant two. -/

-- Credit: @gaogentleman-beep
-- Source: https://www.erdosproblems.com/568
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/290533 (reduction by @zxcipo753)
-- The endpoint count also appears in the public notes by @micmor624 (#3122902)
-- and @k-karthik-pai (#3126326) on this step.

theorem OMA.solution : OMA.R_Erdos568_erdos_568_R1_H2_R2.H1 := by
  classical
  intro G _ _
  refine ⟨2, by decide, ?_⟩
  intro n H hmin C
  let E := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)
  by_cases red : ∃ x y : Fin (2 * E.card), C.Adj x y
  · -- A single red edge contains a copy of every graph on two vertices.
    obtain ⟨x, y, hxy⟩ := red
    refine Or.inl ⟨fun i => if i = 0 then x else y, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hxy.ne hij).elim
      · exact (hxy.ne hij.symm).elim
      · rfl
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij.ne rfl).elim
      · exact hxy
      · exact hxy.symm
      · exact (hij.ne rfl).elim
  · -- Every vertex occurs as one of the two endpoints of an edge of H.
    have cover : (Finset.univ : Finset (Fin n)) ⊆ E.image Prod.fst ∪ E.image Prod.snd := by
      intro v _
      obtain ⟨w, hvw⟩ := hmin v
      rcases lt_or_gt_of_ne hvw.ne with h | h
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
          ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hvw⟩, rfl⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨(w, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hvw.symm⟩, rfl⟩))
    have hsize : n ≤ 2 * E.card := by
      calc
        n = (Finset.univ : Finset (Fin n)).card := by simp
        _ ≤ (E.image Prod.fst ∪ E.image Prod.snd).card := Finset.card_le_card cover
        _ ≤ (E.image Prod.fst).card + (E.image Prod.snd).card := Finset.card_union_le _ _
        _ ≤ E.card + E.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * E.card := (two_mul _).symm
    exact Or.inr ⟨Fin.castLE hsize,
      fun _ _ h => Fin.ext (congrArg (@Fin.val (2 * E.card)) h),
      fun _ _ _ h => red ⟨_, _, h⟩⟩
