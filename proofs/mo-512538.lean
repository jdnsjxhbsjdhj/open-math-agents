import OMAStatements.S_mo_512538

-- Source: https://mathoverflow.net/questions/512538 (edit, fixed prime)
-- Based on the existing LTS proof at 6b2d3a4. The rational square argument
-- follows the suggestion in the LTS Wiki failure note for mo-512538.
-- If v vanishes, then t/2 is a rational square root of p. Otherwise
-- v² is at least one, and multiplication by D reverses that inequality.
theorem OMA.solution : type_of% @OMA.S_mo_512538.main := fun p hp =>
  (fun h => ⟨h, (Set.finite_Icc _ _).subset h⟩) fun D ⟨hd, t, v, he⟩ => by
    obtain rfl | hv := eq_or_ne v 0
    · qify at he
      exact (hp.prime.not_isSquare (Rat.isSquare_natCast_iff.mp ⟨(t : ℚ) / 2, by linarith⟩)).elim
    constructor <;> nlinarith [sq_pos_of_ne_zero hv]
