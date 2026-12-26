import OMAStatements.S_mo_363757

private def P : Set (Fin 3 → ℝ) := Set.Icc 0 1 ∩ {x | x 0 ≤ x 1}

private def f : ℤ × ℤ × ℤ × Bool → (Fin 3 → ℝ) ≃ᵢ (Fin 3 → ℝ)
  | (a, b, c, s) => bif s then .addLeft ![a, b, c] else .subLeft ![1 + a, 1 + b, 1 + c]

private lemma K {i y} (h : y ∈ interior (f i '' P)) :
    (⌊y 0⌋, ⌊y 1⌋, ⌊y 2⌋, decide (y 0 - ⌊y 0⌋ ≤ y 1 - ⌊y 1⌋)) = i := by
  rw [← (f i).coe_toHomeomorph, ← Homeomorph.image_interior] at h
  obtain ⟨x, hx, rfl⟩ := h
  have hB := interior_mono Set.inter_subset_left hx
  simp [← Set.pi_univ_Icc, interior_pi_set] at hB
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hD := (hb (show x + Pi.single 0 (ε / 2) ∈ _ by simp [Pi.norm_single, abs_of_pos hε, hε])).2
  have h1 : ∀ k, ⌊x k⌋ = 0 := fun k => Int.floor_eq_zero_iff.2 ⟨(hB k).1.le, (hB k).2⟩
  have h2 : ∀ (m : ℤ) k, ⌊1 + (m : ℝ) - x k⌋ = m := fun m k =>
    Int.floor_eq_iff.2 ⟨by linarith [(hB k).2], by linarith [(hB k).1]⟩
  simp at hD
  rcases i with ⟨a, b, c, _ | _⟩ <;> simp [f, h1, h2] <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_363757.main := by
  refine ⟨P, f, (convex_Icc 0 1).inter fun x h y h' a b ha hb _ => ?_,
    isCompact_Icc.inter_right (isClosed_le (continuous_apply 0) (continuous_apply 1)), ?_,
    Set.iUnion_eq_univ_iff.2 fun y => ?_,
    fun i j h => Set.disjoint_left.2 fun y hi hj => h ((K hi).symm.trans (K hj))⟩
  · simp at *
    nlinarith
  · rintro ⟨c, h⟩
    have := ((h 0).1 (by simp [P])).1.2 1
    have := ((h 1).1 (by simp [P])).1.1 0
    have := ((h ![0, 1, 0]).1 (by simp [P, Pi.le_def, Fin.forall_fin_succ])).2
    simp at *
    linarith
  · by_cases h : Int.fract (y 0) ≤ Int.fract (y 1)
    · exact ⟨(⌊y 0⌋, ⌊y 1⌋, ⌊y 2⌋, true), (Int.fract <| y ·),
        by simp [P, Pi.le_def, (Int.fract_lt_one _).le, h], by ext k; fin_cases k <;> simp [f]⟩
    · exact ⟨(⌊y 0⌋, ⌊y 1⌋, ⌊y 2⌋, false), fun k => 1 - Int.fract (y k),
        by simp [P, Pi.le_def, (Int.fract_lt_one _).le]; linarith,
        by ext k; fin_cases k <;> simp [f]⟩
