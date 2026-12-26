import OMAStatements.S_mo_241493
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_241493.main := by
  refine ⟨?_, ?_⟩
  · intro R B C B₁ B₂ C₁ C₂ C₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P P₁ P₂ e₁ e₂ r₁ r₂ z t₁ t₂ j
      _ hdet h₁ h₂ ht₁ ht₂ hex
    have h : r₁ t₁ - r₂ t₂ = 0 := by
      apply hdet
      rw [map_sub, LinearMap.sub_apply, h₁, h₂, ht₁, ht₂, sub_self]
    refine ⟨sub_eq_zero.mp h, ?_⟩
    exact (hex (t₁, t₂)).mp (by simpa using h)
  · rintro ⟨ε, h1, h2, h3⟩
    rw [h2, h1] at h3
    rcases Int.units_eq_one_or (ε 0) with h | h <;> rw [h] at h3 <;> exact absurd h3 (by decide)
