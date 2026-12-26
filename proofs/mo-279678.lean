import OMAStatements.S_mo_279678

open OMA.S_mo_279678

theorem OMA.solution : type_of% @OMA.S_mo_279678.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS k
    have hmax : (S.image (fun n => n + k)).max' (hS.image _) = S.max' hS + k := by
      apply le_antisymm
      · apply Finset.max'_le
        intro x hx
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
        exact add_le_add_left (Finset.le_max' S s hs) k
      · exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun n : ℤ => n + k) (Finset.max'_mem S hS))
    have hmin : (S.image (fun n => n + k)).min' (hS.image _) = S.min' hS + k := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun n : ℤ => n + k) (Finset.min'_mem S hS))
      · apply Finset.le_min'
        intro x hx
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
        exact add_le_add_left (Finset.min'_le S s hs) k
    unfold zSpread
    rw [hmax, hmin]
    exact ⟨sub_nonneg.mpr (Finset.min'_le _ _ (Finset.max'_mem S hS)), by ring⟩
  · intro A B C hA hB hC h
    obtain ⟨a, ha, b, hb, hmax⟩ := h _ (Finset.max'_mem C hC)
    obtain ⟨a', ha', b', hb', hmin⟩ := h _ (Finset.min'_mem C hC)
    have ha1 := Finset.le_max' A a ha
    have hb1 := Finset.le_max' B b hb
    have ha2 := Finset.min'_le A a' ha'
    have hb2 := Finset.min'_le B b' hb'
    unfold zSpread
    rw [hmax, hmin]
    omega
  · intro N hn hs
    let u : Subadditive N := hs
    have hdiv (p : ℕ) : 0 ≤ N p / (p : ℝ) :=
      div_nonneg (hn p) (Nat.cast_nonneg p)
    have hbdd : BddBelow (Set.range (fun p : ℕ => N p / (p : ℝ))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨p, rfl⟩
      exact hdiv p
    refine ⟨u.lim, ?_, u.tendsto_lim hbdd, fun p hp => u.lim_le_div hbdd hp.ne'⟩
    rw [Subadditive.lim]
    apply le_csInf
    · exact ⟨N 1 / (1 : ℝ), 1, by simp, by simp⟩
    · rintro _ ⟨p, _, rfl⟩
      exact hdiv p
  · dsimp
    have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
    refine ⟨?_, ?_, by linarith, by nlinarith⟩
    · norm_num [Matrix.det_fin_two, Matrix.of_apply]
    · norm_num [Matrix.trace, Fin.sum_univ_two, Matrix.of_apply]
