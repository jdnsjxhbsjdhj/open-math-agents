import OMAStatements.S_mo_210410

theorem OMA.solution : type_of% @OMA.S_mo_210410.main := by
  intro X _ χ
  classical
  let e : X → X → ℝ := fun x y => if x = y then 1 else 0
  have he : ∑ x, e x = 1 := by
    funext y
    simp [Finset.sum_apply,e]
  have h : ∃ x, χ (e x) ≠ 0 := by
    by_contra! h
    have hh := congrArg χ he
    simp [map_sum,h] at hh
  obtain ⟨x,hx⟩ := h
  have ev : ∀ f : X → ℝ, χ f = f x := by
    intro f
    have eq : f * e x = f x • e x := by
      funext y
      by_cases hy : x = y
      · subst y
        simp [e]
      · simp [e,hy]
    apply mul_right_cancel₀ hx
    rw [← map_mul,eq,map_smul,smul_eq_mul]
  refine ⟨x,ev,?_⟩
  intro y hy
  by_contra hne
  have hh := (ev (e y)).symm.trans (hy (e y))
  simp [e,hne] at hh
