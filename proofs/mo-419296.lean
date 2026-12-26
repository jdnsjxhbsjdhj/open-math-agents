import OMAStatements.S_mo_419296

open OMA.S_mo_419296

theorem OMA.solution : type_of% @OMA.S_mo_419296.main := by
  intro G H A _ _ _ π ρ z onto coc
  constructor
  · intro vanish
    choose s hs using onto
    have lift (g : G) : z (s (π g)) = z g := by
      have hv := vanish (g⁻¹ * s (π g)) (by simp [hs])
      have e := coc g (g⁻¹ * s (π g))
      simpa [hv] using e
    refine ⟨fun h => z (s h), ⟨?_,lift⟩, ?_⟩
    · intro h k
      have e := lift (s h * s k)
      rw [map_mul, hs, hs, coc, hs] at e
      exact e
    · intro w hw
      funext h
      simpa [hs] using hw.2 (s h)
  · rintro ⟨w,⟨hw,fac⟩,_⟩ g hg
    have e := hw 1 1
    simp at e
    rw [← fac, hg]
    exact e
