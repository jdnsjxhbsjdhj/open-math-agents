import OMAStatements.S_mo_61508

open OMA.S_mo_61508

theorem OMA.solution : type_of% @OMA.S_mo_61508.main := by
  intro A B _ _ d e f g h k hf hg ha hb
  constructor
  · intro y hy
    refine ⟨g y, by rw [hg, hy, map_zero], k y, ?_⟩
    rw [hb, hy, map_zero, add_zero]
  · intro x hx
    constructor
    · rintro ⟨b, hb'⟩
      have q := ha x
      rw [hx, map_zero, add_zero, hb', ← hg] at q
      exact ⟨g b - h x, by rw [map_sub, ← q]; abel⟩
    · rintro ⟨a, rfl⟩
      exact ⟨f a, (hf a).symm⟩
