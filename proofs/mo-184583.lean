import OMAStatements.S_mo_184583

open OMA.S_mo_184583

theorem OMA.solution : type_of% @OMA.S_mo_184583.main := by
  intro R _ t
  let M := Submonoid.powers t
  let L := Localization M
  change IsUnit (algebraMap R L t) ∧ _
  have ht : t ∈ M := ⟨1, pow_one t⟩
  refine ⟨IsLocalization.map_units L ⟨t, ht⟩, ?_, ?_, ?_⟩
  · intro S _ f hf
    have hu (m : M) : IsUnit (f m) := by
      obtain ⟨n, hn⟩ := m.property
      rw [← hn, map_pow]
      exact hf.pow n
    refine ⟨IsLocalization.lift (S := L) hu, ?_, ?_⟩
    · ext x
      exact IsLocalization.lift_eq hu x
    · intro g hg
      apply IsLocalization.ringHom_ext M
      rw [hg]
      ext x
      exact (IsLocalization.lift_eq hu x).symm
  · intro x y
    rw [IsLocalization.eq_iff_exists M]
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨n, hn⟩ := m.property
      exact ⟨n, by simpa only [hn] using hm⟩
    · rintro ⟨n, hn⟩
      exact ⟨⟨t ^ n, ⟨n, rfl⟩⟩, hn⟩
  · intro cancel x y h
    obtain ⟨m, hm⟩ := (IsLocalization.eq_iff_exists M L).mp h
    obtain ⟨n, hn⟩ := m.property
    have aux (k : ℕ) : t ^ k * x = t ^ k * y → x = y := by
      induction k with
      | zero => simpa
      | succ k ih =>
        simp only [pow_succ', mul_assoc]
        intro he
        exact ih (cancel _ _ he)
    exact aux n (by simpa only [hn] using hm)
