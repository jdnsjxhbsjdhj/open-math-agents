import OMAStatements.S_mo_416304
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416304.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G R _ _ _
    dsimp only
    refine ⟨fun g ↦ smul_zero g, fun g ↦ smul_one g, fun x hx y hy ↦
      ⟨fun g ↦ by rw [smul_add, hx g, hy g], fun g ↦ by rw [smul_mul', hx g, hy g]⟩,
      fun x hx g ↦ by rw [smul_neg, hx g]⟩
  · intro G F _ _ _ x hx hfix g
    have hm : g • x * g • x⁻¹ = 1 := by
      rw [← smul_mul', mul_inv_cancel₀ hx, smul_one]
    rw [hfix g] at hm
    exact eq_inv_of_mul_eq_one_right hm
  · intro G R F _ _ _ _ _ ι hinj heq x
    constructor
    · intro hx g; rw [← heq g x, hx g]
    · intro hx g; exact hinj (by rw [heq g x, hx g])
  · intro G K₀ R F _ _ _ _ _ _ α ι hinj hα heq hF
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := hF (ι x) fun g ↦ by rw [← heq g x, hx g]
      exact ⟨c, hinj hc⟩
    · rintro ⟨c, rfl⟩ g
      exact hα g c
