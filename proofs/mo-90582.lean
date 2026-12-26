import OMAStatements.S_mo_90582

open OMA.S_mo_90582

theorem OMA.solution : type_of% @OMA.S_mo_90582.main := by
  intro I G _ o c
  constructor
  · intro h
    refine ⟨c o, fun i j => ?_, fun g hg => ?_⟩
    · rw [← h o i j, inv_mul_cancel_left]
    · refine ⟨g o, fun i => ?_, fun a ha => ?_⟩
      · rw [hg, mul_inv_cancel_left]
      · simpa [hg] using (ha o).symm
  · rintro ⟨f, hf, _⟩ i j k
    simp only [hf]
    group
