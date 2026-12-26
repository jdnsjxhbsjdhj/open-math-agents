import OMAStatements.S_mo_61466
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_61466.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M c t
    rw [smul_smul]
  · intro c m hm hc
    have hnorm : ‖c‖ ^ m = 1 := by rw [← norm_pow, hc, norm_one]
    have hnn : 0 ≤ ‖c‖ := norm_nonneg c
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖c‖ ^ m < 1 := pow_lt_one₀ hnn hlt (by omega)
      linarith
    · have : 1 < ‖c‖ ^ m := one_lt_pow₀ hgt (by omega)
      linarith
  · intro ι _ f
    constructor
    · intro hne
      by_contra hall
      push Not at hall
      apply hne
      simp [hall]
    · intro hpos
      by_contra hall
      push Not at hall
      have h0 : ∑ i : ι, ‖f i‖ ^ 2 = 0 := by simp [hall]
      linarith
  · intro G _ χ₁ χ₂ m₁ m₂ h1 h2
    apply MonoidHom.ext
    intro g
    simp only [MonoidHom.pow_apply, MonoidHom.mul_apply, MonoidHom.one_apply]
    have h1g : χ₁ g ^ m₁ = 1 := congrArg (fun f : G →* ℂˣ ↦ f g) h1
    have h2g : χ₂ g ^ m₂ = 1 := congrArg (fun f : G →* ℂˣ ↦ f g) h2
    rw [mul_pow, pow_mul, h1g, one_pow, one_mul, mul_comm m₁ m₂, pow_mul, h2g, one_pow]
