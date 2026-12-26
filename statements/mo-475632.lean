import Mathlib

namespace OMA.S_mo_475632

/- Composition at arity two for homotopy multiplicative maps in the ungraded sign convention with the differential on inputs suppressed at cycles. The composite defect is a boundary with explicit second component, associative under triple composition. Higher arities and a general quasi-free construction remain open here. -/
def Compatible {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (m : A → A → A) (n : B → B → B) (d : B →+ B)
    (f : A →+ B) (h : A → A → B) : Prop :=
  ∀ x y, f (m x y) - n (f x) (f y) = d (h x y)

def second {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (h : A → A → B) (k : B → B → C)
    (x y : A) : C := g (h x y) + k (f x) (f y)

theorem main :
    ∀ (A B C D : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      [AddCommGroup D] (m : A → A → A) (n : B → B → B) (o : C → C → C)
      (d : B →+ B) (e : C →+ C) (f : A →+ B) (g : B →+ C) (r : C →+ D)
      (h : A → A → B) (k : B → B → C) (l : C → C → D),
      (∀ z, g (d z) = e (g z)) → Compatible m n d f h → Compatible n o e g k →
      Compatible m o e (g.comp f) (second f g h k) ∧
      second (g.comp f) r (second f g h k) l =
        second f (r.comp g) h (second g r k l) := by
  sorry

end OMA.S_mo_475632
