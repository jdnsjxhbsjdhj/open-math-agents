import Mathlib

namespace OMA.S_mo_444137

/-- R modulo its nilradical: the ring at which the de Rham prestack evaluates a scheme. -/
abbrev Red (R : Type) [CommRing R] := R ⧸ nilradical R

theorem main : ∀ (k : Type) [Field k],
    (∀ (R : Type) [CommRing R] [Algebra k R] (y : Red R), y ^ 2 = 0 →
      y = 0 ∧ ∃ x : R, x ^ 2 = 0 ∧ Ideal.Quotient.mk (nilradical R) x = y) ∧
    (∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (I : Ideal R), I ^ 2 = ⊥ ∧
      ∃ y : R ⧸ I, y ^ 2 = 0 ∧ ¬ ∃ x : R, x ^ 2 = 0 ∧ Ideal.Quotient.mk I x = y) ∧
    (∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (a b : Red R), a * b = 0 ∧
      ¬ ∃ x y : R, x * y = 0 ∧ Ideal.Quotient.mk (nilradical R) x = a ∧
        Ideal.Quotient.mk (nilradical R) y = b) := by
  sorry

end OMA.S_mo_444137
