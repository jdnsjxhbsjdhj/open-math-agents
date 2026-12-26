import OMAStatements.S_mo_191148

open OMA.S_mo_191148

theorem OMA.solution : type_of% @OMA.S_mo_191148.main := by
  intro K V _ _ _ _ e₁ e₂ h₁ h₂
  have idem₁ (v : V) : e₁ (e₁ v) = e₁ v := LinearMap.congr_fun h₁ v
  have idem₂ (v : V) : e₂ (e₂ v) = e₂ v := LinearMap.congr_fun h₂ v
  have fixed₁ (v : V) (hv : v ∈ LinearMap.range e₁) : e₁ v = v := by
    obtain ⟨x, rfl⟩ := hv
    exact idem₁ x
  have fixed₂ (v : V) (hv : v ∈ LinearMap.range e₂) : e₂ v = v := by
    obtain ⟨x, rfl⟩ := hv
    exact idem₂ x
  refine ⟨⟨?_, e₁.finrank_range_add_finrank_ker, fixed₁⟩, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [disjoint_iff_inf_le]
      intro v hv
      exact (Submodule.mem_bot K).mpr ((fixed₁ v hv.1).symm.trans hv.2)
    · rw [codisjoint_iff_le_sup]
      intro v _
      apply Submodule.mem_sup.mpr
      refine ⟨e₁ v, ⟨v, rfl⟩, v - e₁ v, ?_, by abel⟩
      change e₁ (v - e₁ v) = 0
      rw [map_sub, idem₁, sub_self]
  · intro hc
    have commute (v : V) : e₁ (e₂ v) = e₂ (e₁ v) := LinearMap.congr_fun hc v
    refine ⟨?_, ?_, by rw [Nat.add_comm]; exact Submodule.finrank_sup_add_finrank_inf_eq _ _⟩
    · ext v
      change e₁ (e₂ (e₁ (e₂ v))) = e₁ (e₂ v)
      rw [← commute (e₂ v), idem₁, idem₂]
    · apply le_antisymm
      · intro v hv
        obtain ⟨x, rfl⟩ := hv
        exact ⟨⟨e₂ x, rfl⟩, ⟨e₁ x, (commute x).symm⟩⟩
      · intro v hv
        refine ⟨v, ?_⟩
        change e₁ (e₂ v) = v
        rw [fixed₂ v hv.2, fixed₁ v hv.1]
