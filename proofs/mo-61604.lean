import OMAStatements.S_mo_61604

open OMA.S_mo_61604

theorem OMA.solution : type_of% @OMA.S_mo_61604.main := by
  intro A B C A' B' _ _ _ _ _ i p j d e hex hi hcomm b z hz
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨b - i a, ?_, ?_⟩
    · rw [map_sub, (hex (i a)).mpr ⟨a, rfl⟩, sub_zero]
    · rw [map_sub, hcomm, hz, sub_self]
  · rintro ⟨b₀, hp, he⟩
    obtain ⟨a, ha⟩ := (hex (b - b₀)).mp (by rw [map_sub, hp, sub_self])
    refine ⟨a, hi ?_⟩
    rw [← hcomm, ha, map_sub, he, sub_zero, hz]
