import OMAStatements.S_mo_177854

theorem OMA.solution : type_of% @OMA.S_mo_177854.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n p
    dsimp only [OMA.S_mo_177854.stereoInv, OMA.S_mo_177854.stereoFwd]
    set s : ℝ := ∑ i : Fin n, p i ^ 2
    have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg (p i)
    have h1s : 0 < 1 + s := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have hsum : ∑ i : Fin n, (2 * p i / (1 + s)) ^ 2 = 4 * s / (1 + s) ^ 2 := by
        calc
          ∑ i : Fin n, (2 * p i / (1 + s)) ^ 2
              = ∑ i : Fin n, 4 * p i ^ 2 / (1 + s) ^ 2 := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [div_pow]
                  ring
          _ = (∑ i : Fin n, 4 * p i ^ 2) / (1 + s) ^ 2 := by
                  rw [Finset.sum_div]
          _ = 4 * s / (1 + s) ^ 2 := by
                  rw [← Finset.mul_sum]
      rw [hsum]
      field_simp [h1s.ne']
      ring
    · rw [div_lt_one h1s]
      linarith
    · funext i
      dsimp only [OMA.S_mo_177854.stereoFwd]
      field_simp [h1s.ne']
      ring
  · intro n
    simp [OMA.S_mo_177854.stereoInv]
    rfl
  · intro n x z hsum hz
    dsimp only [OMA.S_mo_177854.stereoInv, OMA.S_mo_177854.stereoFwd]
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
    have hs : ∑ i : Fin n, (x i / (1 - z)) ^ 2 = (1 + z) / (1 - z) := by
      have hx : ∑ i : Fin n, x i ^ 2 = 1 - z ^ 2 := by linarith
      calc
        ∑ i : Fin n, (x i / (1 - z)) ^ 2
            = ∑ i : Fin n, x i ^ 2 / (1 - z) ^ 2 := by
                congr 1; ext i; rw [div_pow]
        _ = (∑ i : Fin n, x i ^ 2) / (1 - z) ^ 2 := by
                rw [Finset.sum_div]
        _ = (1 - z ^ 2) / (1 - z) ^ 2 := by rw [hx]
        _ = (1 + z) / (1 - z) := by
                field_simp [h1z]
                ring
    rw [hs]
    refine Prod.ext ?_ ?_
    · funext i
      field_simp [h1z]
      ring
    · field_simp [h1z]
      ring
  · intro ε r hε
    refine ⟨fun hr => ⟨le_min (by norm_num) (div_nonneg hr hε.le), min_le_left _ _⟩,
      by simp,
      fun h => min_eq_left ((one_le_div hε).mpr h),
      fun h => min_lt_of_right_lt ((div_lt_one hε).mpr h)⟩
  · intro V W _ _ _ _ _ _ L R hLR
    refine ⟨?_, ?_, ?_⟩
    · intro v
      simp [LinearMap.mem_ker, hLR]
    · ext v
      simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_range, Submodule.mem_bot]
      constructor
      · rintro ⟨hv, w, rfl⟩
        rw [hLR] at hv
        simp [hv]
      · rintro rfl
        exact ⟨map_zero L, 0, map_zero R⟩
    · have hsurj : Function.Surjective L := fun w => ⟨R w, hLR w⟩
      have h := LinearMap.finrank_range_add_finrank_ker L
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
      omega
