import OMAStatements.S_mo_421379

theorem OMA.solution : type_of% @OMA.S_mo_421379.main := by
  intro X d mul e refl tri tensor assoc unit
  constructor
  · rintro ⟨R, hR, hu, hc⟩ a y
    refine ⟨R a y, fun x => le_antisymm ?_ ?_⟩
    · have h1 := tensor a a x (R a y)
      have h2 := tri (mul a x) (mul a (R a y)) y
      rw [refl a, zero_add] at h1
      rw [hc a y, add_zero] at h2
      exact h2.trans h1
    · have h1 := tri x (R a (mul a x)) (R a y)
      have h2 := hR a (mul a x) y
      rw [hu a x, zero_add] at h1
      exact h1.trans h2
  · intro h
    choose R hR using h
    refine ⟨R, ?_, ?_, ?_⟩
    · intro a y z
      have h1 := tri (mul a (R a y)) y z
      have h2 : d (mul a (R a y)) y = 0 := by rw [hR a y (R a y)]; exact refl _
      rw [h2, zero_add] at h1
      rw [← hR a z (R a y)]
      exact h1
    · intro a x
      rw [← hR a (mul a x) x]; exact refl _
    · intro a y
      rw [hR a y (R a y)]; exact refl _
