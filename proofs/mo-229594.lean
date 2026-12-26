import OMAStatements.S_mo_229594
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229594.main := by
  intro Br H1 A0 CH0 B C _ _ _ _ _ _ π ι α P₁ P₂ hsq
  have hkL : ∀ b ∈ π.ker, ∀ a : A0, P₂ b (ι a) = 0 := fun b hb a ↦ by
    rw [hsq, show π b = 0 from hb, map_zero, AddMonoidHom.zero_apply]
  have hkR : ∀ a ∈ α.ker, ∀ b : Br, P₂ b (ι a) = 0 := fun a ha b ↦ by
    rw [hsq, show α a = 0 from ha, map_zero]
  refine ⟨fun b ↦ ⟨?_, ?_⟩, hkL, hkR, ?_⟩
  · rintro h x ⟨a, rfl⟩; rw [← hsq]; exact h a
  · intro h a; rw [hsq]; exact h (α a) ⟨a, rfl⟩
  · let inner : Br →+ ((A0 ⧸ α.ker) →+ C) :=
      { toFun := fun b ↦ QuotientAddGroup.lift α.ker ((P₂ b).comp ι) (fun a ha ↦ hkR a ha b)
        map_zero' := by ext a; change P₂ 0 (ι a) = 0; simp
        map_add' := fun b₁ b₂ ↦ by ext a; change P₂ (b₁ + b₂) (ι a) = P₂ b₁ (ι a) + P₂ b₂ (ι a); simp }
    let Q : (Br ⧸ π.ker) →+ ((A0 ⧸ α.ker) →+ C) :=
      QuotientAddGroup.lift π.ker inner (fun b hb ↦ by
        ext a; change P₂ b (ι a) = 0; exact hkL b hb a)
    refine ⟨Q, fun b a ↦ rfl, fun Q' hQ' ↦ ?_⟩
    ext b a
    exact hQ' b a
