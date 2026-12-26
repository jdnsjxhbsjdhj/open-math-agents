import OMAStatements.S_mo_35882

/-!
Source: https://mathoverflow.net/questions/35882
Credit: @Kay0k1

Three-strand braid sector: replace the first crossing by the resolved triple crossing aba and retain b. The braid relation becomes conjugation swapping generators. The two substitutions are inverse on solution pairs in every group; no planar closure calculus asserted.
-/

theorem OMA.solution : type_of% @OMA.S_mo_35882.main := by
  intro G inst
  refine ⟨⟨fun p => ⟨(p.val.2*p.val.1*p.val.2,p.val.2), ?_⟩,
    fun p => ⟨(p.val.2⁻¹*p.val.1*p.val.2⁻¹,p.val.2), ?_⟩, ?_, ?_⟩⟩
  · obtain ⟨⟨a,b⟩,h⟩ := p
    change a*b*a = b*a*b at h
    change b*a*b*b*(b*a*b)⁻¹ = b⁻¹*(b*a*b)*b⁻¹
    calc
      _ = (b*a*b)*b*(b*a*b)⁻¹ := rfl
      _ = (a*b*a)*b*(b*a*b)⁻¹ := by rw [← h]
      _ = a := by group
      _ = _ := by group
  · obtain ⟨⟨d,b⟩,h⟩ := p
    change d*b*d⁻¹ = b⁻¹*d*b⁻¹ at h
    change b⁻¹*d*b⁻¹*b*(b⁻¹*d*b⁻¹) = b*(b⁻¹*d*b⁻¹)*b
    calc
      _ = (b⁻¹*d*b⁻¹)*d*b⁻¹ := by group
      _ = (d*b*d⁻¹)*d*b⁻¹ := by rw [h]
      _ = d := by group
      _ = _ := by group
  · rintro ⟨⟨a,b⟩,h⟩
    apply Subtype.ext
    apply Prod.ext
    · change b⁻¹*(b*a*b)*b⁻¹ = a
      group
    · rfl
  · rintro ⟨⟨d,b⟩,h⟩
    apply Subtype.ext
    apply Prod.ext
    · change b*(b⁻¹*d*b⁻¹)*b = d
      group
    · rfl
