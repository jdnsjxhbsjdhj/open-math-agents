import OMAStatements.S_mo_481161

theorem OMA.solution : type_of% @OMA.S_mo_481161.main := by
  intro G I _ _ F unit tensor reflect
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  apply hg
  apply reflect
  intro i
  obtain ⟨u⟩ := unit i
  have t := tensor g g⁻¹ i
  rw [mul_inv_cancel] at t
  obtain ⟨e⟩ := t
  let p := e (u.symm ())
  have uniq : ∀ x : F g i, p.1 = x := by
    intro x
    have eq : p = (x,p.2) := by
      apply e.symm.injective
      apply u.injective
      exact Subsingleton.elim _ _
    exact congrArg Prod.fst eq
  refine ⟨⟨fun _ => u.symm (), fun _ => p.1, uniq, ?_⟩⟩
  intro x
  apply u.injective
  exact Subsingleton.elim _ _
