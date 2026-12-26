import OMAStatements.S_mo_372720

/- Rank-two monodromy obstruction for local representations. A nonidentity unipotent inertia operator on a plane preserves the first coordinate line but has no invariant complementary line. The proof rules out every equivariant retraction. No realization in cohomology of a rigid variety is claimed. -/
theorem OMA.solution : type_of% @OMA.S_mo_372720.main := by
  intro K _ t ht T
  constructor
  · intro a
    simp [T]
  · rintro ⟨p, hp, he⟩
    have hu : T (0, 1) = (t, 0) + ((0, 1) : K × K) := by
      ext <;> simp [T]
    have h := he (0, 1)
    rw [hu, map_add, hp] at h
    exact ht (add_right_cancel (h.trans (zero_add _).symm))
