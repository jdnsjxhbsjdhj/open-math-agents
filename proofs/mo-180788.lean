import OMAStatements.S_mo_180788

open OMA.S_mo_180788

/- Liouville obstruction for divisor complements containing an entire curve. Given an entire lift through a proposed bounded domain in complex coordinate space, the projected curve is constant. This excludes a bounded realization for affine space with the identity cover. Holomorphic lifting and classification are outside scope. -/

theorem OMA.solution : type_of% @OMA.S_mo_180788.main := by
  intro ι X U π f bound hol z w
  apply congrArg π
  apply Subtype.ext
  funext i
  obtain ⟨C, h⟩ := bound i
  apply (hol i).apply_eq_apply_of_bounded _ z w
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact h (f t)
