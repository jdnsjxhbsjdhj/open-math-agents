import OMAStatements.S_mo_302649

/- Numerical obstruction for a partial flop. Given two curve degree functionals positive on one common class, the sign pattern after reversing one ray is feasible exactly when they are not positively proportional. No hyperkahler scheme or flop is constructed. -/
open OMA.S_mo_302649

theorem OMA.solution : type_of% @OMA.S_mo_302649.main := by
  intro V _ _ a b h ha hb
  constructor
  · rintro ⟨d,hd,he⟩ ⟨c,hc,eq⟩
    exact (not_lt_of_ge ((eq d).symm ▸ (mul_pos hc hd).le : 0 ≤ b d)) he
  · intro hn
    obtain ⟨x,hx⟩ : ∃ x, b x ≠ b h / a h * a x := by
      by_contra! e
      exact hn ⟨_,div_pos hb ha,e⟩
    let y := (a h) • x - (a x) • h
    have ay : a y = 0 := by simp [y, mul_comm]
    have byn : b y ≠ 0 := by
      simp only [y,map_sub,map_smul,smul_eq_mul]
      intro e
      apply hx
      field_simp
      linarith
    refine ⟨h - ((b h + 1) / b y) • y, ?_, ?_⟩
    · simpa [ay] using ha
    · rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ byn]
      linarith
