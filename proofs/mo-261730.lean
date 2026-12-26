import OMAStatements.S_mo_261730

open OMA.S_mo_261730

theorem OMA.solution : type_of% @OMA.S_mo_261730.main := by
  intro A _ φ hφ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hsurj
    obtain ⟨a, ha⟩ := hsurj (1, 0)
    obtain ⟨b, hb⟩ := hsurj (0, 1)
    have hcomm : φ (a * b) = φ (b * a) := by rw [mul_comm]
    rw [hφ, hφ, ha, hb] at hcomm
    revert hcomm
    decide
  · refine ⟨(1, 0), (0, 1), ?_⟩
    decide
  · decide
  · decide
