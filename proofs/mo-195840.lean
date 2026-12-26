import OMAStatements.S_mo_195840

open OMA.S_mo_195840

theorem OMA.solution : type_of% @OMA.S_mo_195840.main := by
  have facets : ∀ x y z : ℤ, chart x y z ↔ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ x+z ∧ 0 ≤ y+z := by
    intro x y z
    constructor
    · rintro ⟨a,b,c,d,ha,hb,hc,hd,rfl,rfl,rfl⟩
      omega
    · intro h
      by_cases hz : 0 ≤ z
      · exact ⟨x,y,z,0,by omega⟩
      · exact ⟨x+z,y+z,0,-z,by omega⟩
  intro x y z
  refine ⟨facets _ _ _, ?_⟩
  intro n hn h
  rw [facets, ← mul_add, ← mul_add] at h
  rw [facets]
  exact ⟨nonneg_of_mul_nonneg_right h.1 hn, nonneg_of_mul_nonneg_right h.2.1 hn,
    nonneg_of_mul_nonneg_right h.2.2.1 hn, nonneg_of_mul_nonneg_right h.2.2.2 hn⟩
