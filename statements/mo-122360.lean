import Mathlib

namespace OMA.S_mo_122360

/- Additive cochain model of a fiber gerbe. Primitives of a fixed two-cocycle modulo zero-cochain gauge form, after choosing one primitive, a copy of first cohomology. The difference class detects gauge equivalence and realizes every class. No global descent or derived equivalence is asserted. -/

theorem main :
    ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      (d : A →+ B) (e : B →+ C), (∀ a, e (d a) = 0) →
      ∀ (c : C) (b : B), e b = c →
      (∀ x y : B, e x = c → e y = c →
        e (x - b) = 0 ∧
        ((∃ a, x = y + d a) ↔
          QuotientAddGroup.mk' d.range (x - b) = QuotientAddGroup.mk' d.range (y - b))) ∧
      (∀ z : B, e z = 0 → ∃ x, e x = c ∧ x - b = z) ∧
      (∀ a, e (b + d a) = c) := by
  sorry

end OMA.S_mo_122360
