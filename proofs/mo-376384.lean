import OMAStatements.S_mo_376384

theorem OMA.solution : type_of% @OMA.S_mo_376384.main := by
  intro G R _ _ _ _ φ
  classical
  let e (g : G) : G → ℤ := fun x => if x = g then 1 else 0
  have he : ∑ g, e g = (1 : G → ℤ) := by
    funext x
    simp [Finset.sum_apply, e]
  obtain ⟨g, hg⟩ : ∃ g, φ (e g) ≠ 0 := by
    by_contra! h
    have hh := congrArg φ he
    simp [map_sum, h] at hh
  have ev (f : G → ℤ) : φ f = (f g : R) := by
    have h : f * e g = (↑(f g) : G → ℤ) * e g := by
      funext x
      by_cases hx : x = g <;> simp [e, hx]
    apply mul_right_cancel₀ hg
    simpa using congrArg φ h
  refine ⟨g, ev, ?_⟩
  intro y hy
  by_contra h
  exact hg (by simpa [e, h] using hy (e g))
