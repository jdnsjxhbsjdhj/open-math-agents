import OMAStatements.S_mo_48717

theorem OMA.solution : type_of% @OMA.S_mo_48717.main := by
  refine ⟨fun p q r _ _ _ h => ?_, by norm_num⟩
  obtain ⟨_, _⟩ : 0 < q ∧ 0 < r := by omega
  field_simp at h ⊢
  norm_cast at h
  obtain h | ⟨rfl, rfl, rfl⟩ : 42*(q*r+p*r+p*q) < 41*p*q*r ∨ p = 2 ∧ q = 3 ∧ r = 7 := by
    by_cases 6 ≤ q
    · left; nlinarith [(q*r).zero_le, (p*r).zero_le]
    · interval_cases q <;> interval_cases p <;> omega
  · qify at h
    exact ⟨by linarith, fun _ => by linarith, by rintro ⟨rfl, rfl, rfl⟩; norm_num⟩
  · norm_num
