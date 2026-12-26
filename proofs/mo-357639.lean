import OMAStatements.S_mo_357639
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357639.main := by
  intro M m₁ m₂ e₁ e₂ l₁ r₁ l₂ r₂ h
  have he : e₁ = e₂ := by
    have := h e₁ e₂ e₂ e₁
    rwa [r₂, l₂, l₁, l₁, r₁, l₂] at this
  subst he
  have hm : ∀ a b, m₁ a b = m₂ a b := by
    intro a b
    have := h a e₁ e₁ b
    rwa [r₂, l₂, r₁, l₁] at this
  refine ⟨rfl, hm, ?_, ?_⟩
  · intro a b
    have := h e₁ a b e₁
    rw [l₂, r₂, l₁, r₁] at this
    rw [this, hm]
  · intro a b c
    have := h a b e₁ c
    rw [l₂, r₁] at this
    rw [hm a b, this, hm a]
