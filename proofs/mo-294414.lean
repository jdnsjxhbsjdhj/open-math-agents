import OMAStatements.S_mo_294414

open OMA.S_mo_294414

theorem OMA.solution : type_of% @OMA.S_mo_294414.main := by
  intro a b c pos
  refine ⟨?_, ?_, ?_⟩
  · have inv : Function.LeftInverse (fun v : ℝ × ℝ => (v.1 - v.2, v.2)) shear := by
      intro u
      simp [shear]
    exact ⟨inv.injective, fun v => ⟨(v.1 - v.2, v.2), by simp [shear]⟩⟩
  · intro u v
    unfold area shear
    dsimp
    ring
  · by_contra! h
    have hp := pos (1, 0) (by simp)
    have h₀ := h (0, 1)
    have h₁ := h (1, 1)
    norm_num [metricSq, shear] at hp h₀ h₁
    linarith
