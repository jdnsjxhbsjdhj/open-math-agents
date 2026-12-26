import Mathlib

namespace OMA.S_mo_159044

/- Two-open Mayer–Vietoris obstruction for integral cycle classes. Given local lifts on two base opens, global realization is equivalent to membership of their overlap discrepancy in the difference of the images of the fiber restriction kernels. Exactness and local cycle lifts are inputs. -/

theorem main :
    ∀ (G A B C D E : Type) [AddCommGroup G] [AddCommGroup A]
      [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
      (u : G →+ A) (v : G →+ B) (r : A →+ C) (s : B →+ C)
      (f : A →+ D) (g : B →+ E) (a : A) (b : B),
      (∀ x y, r x = s y ↔ ∃ z, u z = x ∧ v z = y) →
      ((∃ z, f (u z) = f a ∧ g (v z) = g b) ↔
       ∃ x y, f x = 0 ∧ g y = 0 ∧ r a - s b = r x - s y) := by
  sorry

end OMA.S_mo_159044
