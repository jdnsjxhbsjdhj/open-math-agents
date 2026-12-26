import OMAStatements.S_mo_391516

open OMA.S_mo_391516

theorem OMA.solution : type_of% @OMA.S_mo_391516.main := by
  intro X _ _ _ _ _ _ f J d h g hJ ⟨x, hx⟩ hlocal hh hg hcells
  have hcover : IsCoveringMap f := isLocalHomeomorph_iff_isCoveringMap.mp <| by
    intro y
    exact hlocal y (hJ.apply_eq_of_compactSpace y x ▸ hx)
  obtain ⟨c, l, hc, hl, hequiv⟩ := hcells hcover
  have hcount (i : Fin 7) : l i = c i * d := by
    obtain ⟨e⟩ := hequiv i
    simpa using Fintype.card_congr e
  have halt : alt l = alt c * (d : ℤ) := by
    simp only [alt, hcount, Nat.cast_mul]
    ring
  have hEuler : bettiEuler h g = 2 * (h : ℤ) := by
    rw [hg]
    simp only [bettiEuler, Nat.cast_zero]
    ring
  have hne : alt c ≠ 0 := by
    rw [hc, hEuler]
    omega
  have hdegree : alt c * (d : ℤ) = alt c * 1 := by
    rw [← halt, mul_one, hl, hc]
  exact ⟨hcover, by exact_mod_cast mul_left_cancel₀ hne hdegree⟩
