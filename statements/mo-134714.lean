import Mathlib

/-!
Source: https://mathoverflow.net/questions/134714
Credit: @Kay0k1

Descent for compatible formal laws interpreted on test objects. For two commutative monoid operations written in formal-law coordinates over a common base, the fiber product inherits the unique projected operation and satisfies the unit, symmetry and associativity identities. Only the operation and unit are required. No spectrum construction or comparison with MU.
-/

namespace OMA.S_mo_134714

structure Law (A : Type) where
  e : A
  op : A → A → A
  unit : ∀ a, op e a = a
  symm : ∀ a b, op a b = op b a
  assoc : ∀ a b c, op (op a b) c = op a (op b c)

abbrev Fiber {A B C : Type} (f : A → C) (g : B → C) :=
  {p : A × B // f p.1 = g p.2}

theorem main :
  ∀ (A B C : Type) (L : Law A) (R : Law B) (S : Law C) (f : A → C) (g : B → C),
    f L.e = S.e → g R.e = S.e →
    (∀ a b, f (L.op a b) = S.op (f a) (f b)) →
    (∀ a b, g (R.op a b) = S.op (g a) (g b)) →
    ∃! T : Law (Fiber f g), T.e.val = (L.e, R.e) ∧
      ∀ x y, (T.op x y).val = (L.op x.val.1 y.val.1, R.op x.val.2 y.val.2) := by
  sorry

end OMA.S_mo_134714
