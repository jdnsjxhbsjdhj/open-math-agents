import OMAStatements.S_mo_214740
open Matrix

-- Half-space x 0 < 1 (convex_halfSpace_lt gives connectedness); the shear with entry -2/r sends
-- v = (1, r/2) to (0, r/2), so v is r-short but leaves the half-space.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214740.main) := fun h => by
  obtain ⟨r, hr, H⟩ := h 2 le_rfl {x | x 0 < 1} (isOpen_lt (continuous_apply 0) continuous_const)
    ((convex_halfSpace_lt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 1).isConnected ⟨0, zero_lt_one' ℝ⟩) (zero_lt_one' ℝ)
  have := H !![1, -(2/r); 0, 1] (by simp [det_fin_two])
    (by norm_num [OMA.S_mo_214740.sq, dotProduct, mulVec, Fin.sum_univ_two, Pi.single_apply]) ![1, r/2] ?_ 1 ⟨zero_le_one, le_rfl⟩
  · simp at this
  · norm_num [OMA.S_mo_214740.sq, mulVec, dotProduct, Fin.sum_univ_two, hr.ne']
    nlinarith
