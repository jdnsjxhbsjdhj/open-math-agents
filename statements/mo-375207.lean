import Mathlib

namespace OMA.S_mo_375207

/-- Set-level pushout obstruction. If a point outside the gluing subobject maps into the image of the other leg in C, the comparison to C cannot be injective. A Boolean separator follows from pushout existence of mediators. No claim about trivial cofibrations or the whole model structure. -/
theorem main : ∀ (S A W B C : Type) (i : S → A) (u : S → W)
    (l : A → B) (r : W → B) (j : B → C),
    (∀ (f : A → Bool) (g : W → Bool), (∀ s, f (i s) = g (u s)) →
      ∃ h : B → Bool, (∀ a, h (l a) = f a) ∧ (∀ w, h (r w) = g w)) →
    ∀ a w, a ∉ Set.range i → j (l a) = j (r w) → ¬ Function.Injective j := by sorry

end OMA.S_mo_375207
