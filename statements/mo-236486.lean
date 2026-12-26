import Mathlib

/-!
Source: https://mathoverflow.net/questions/236486
Credit: @Kay0k1

Strict two-vertex Segal comparison for a fixed grafting profile. For bijective Segal maps onto matching pairs, a color-compatible map on corollas extends uniquely to trees commuting with the inner face exactly when it preserves substitution. This is a local set-level criterion, without a Quillen equivalence.
-/

namespace OMA.S_mo_236486

theorem main :
  ∀ {A B C D T U : Type} (outA inA : A → C) (outB inB : B → D)
    (s : T ≃ {p : A × A // outA p.1 = inA p.2})
    (r : U ≃ {p : B × B // outB p.1 = inB p.2})
    (face : T → A) (other : U → B) (f : A → B) (g : C → D)
    (ho : ∀ a, outB (f a) = g (outA a)) (hi : ∀ a, inB (f a) = g (inA a)),
    (∀ a b (h : outA a = inA b),
      f (face (s.symm ⟨(a,b),h⟩)) =
        other (r.symm ⟨(f a,f b), (ho a).trans ((congrArg g h).trans (hi b).symm)⟩)) ↔
    ∃! F : T → U, ∀ t, (r (F t)).val = (f (s t).val.1,f (s t).val.2) ∧
      f (face t) = other (F t) := by
  sorry

end OMA.S_mo_236486
