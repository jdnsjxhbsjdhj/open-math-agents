import OMAStatements.S_mo_431181

/- Ordinary cusp local model modulo the conductor. Lines in k[t]/(t²) are classified by finite slope or the boundary line. The units 1+ut act transitively on finite slopes and fix the boundary. This is a pointwise calculation only. -/
open OMA.S_mo_431181

theorem OMA.solution : type_of% @OMA.S_mo_431181.main := by
  intro k _ x y h
  refine ⟨?_, ?_, ?_⟩
  · by_cases hx : x = 0
    · exact Or.inl ⟨hx,fun hy => h (Prod.ext hx hy)⟩
    · exact Or.inr ⟨y / x, (div_mul_cancel₀ _ hx).symm,
        fun a ha => (eq_div_iff hx).2 ha.symm⟩
  · intro z
    by_cases hx : x = 0
    · simp [hx]
    · refine iff_of_true ⟨(z-y)/x, ?_⟩ (Or.inl hx)
      rw [div_mul_cancel₀ _ hx]
      ring
  · intro u v
    rw [add_right_inj, ← sub_eq_zero, ← sub_mul, mul_eq_zero, sub_eq_zero, or_comm]
