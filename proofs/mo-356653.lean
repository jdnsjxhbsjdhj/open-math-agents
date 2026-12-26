import OMAStatements.S_mo_356653
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356653.main := by
  intro L X π
  refine ⟨by constructor <;> aesop, ?_, ⟨by rintro ⟨⟨p⟩, h⟩ ⟨⟨q⟩, k⟩ e; exact Subtype.ext (Quot.sound (.inr ⟨h, k, Subtype.mk.inj e⟩)), by rintro ⟨x, a, rfl⟩; exact ⟨⟨⟦(a, 0)⟧, rfl⟩, rfl⟩⟩,
    fun l h => ⟨Quot.map (Prod.map id (⟨l, h⟩ * ·)) (by aesop), fun _ _ => rfl, ?_, ?_, ?_⟩, fun _ _ _ => rfl, ?_, fun _ _ => ?_, fun _ => ?_, fun _ => ?_, fun s => ?_⟩
  any_goals
    rintro ⟨a, t, _⟩
    first
      | exact Quot.sound (.inl (by simp [Real.exp_add, mul_assoc]))
      | rintro (rfl : t = 0)
        exact Quot.sound (.inr ⟨by simp, rfl, rfl⟩)
      | rfl
  all_goals
    refine ⟨fun a b h => by simpa using Quotient.eq.1 (Subtype.mk.inj h), ?_⟩
    rintro ⟨⟨a, t, _⟩, (rfl : t = _)⟩
    exact ⟨a, Subtype.ext (Quot.sound (.inl (by simp)))⟩
