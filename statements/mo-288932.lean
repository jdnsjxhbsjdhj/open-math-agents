import Mathlib

/-!
Source: https://mathoverflow.net/questions/288932
Credit: @Kay0k1

Homological core of the six-term computation in the question: in a cyclic six-term exact sequence of abelian groups with K1 of the quotient zero and zero index map out of a free abelian K0 of the quotient, the map K1(J) to K1(F) is an isomorphism, K0(J) to K0(F) is injective, and K0(F) to K0(F/J) has a group section, so K0(F) is K0(J) plus the free group. This reduces K(F) to K(J) but does not compute K(J); no C*-algebras, inverse semigroups or K-functors are formalized, the exact sequence and vanishing are hypotheses.
-/

namespace OMA.S_mo_288932

theorem main :
  ∀ (J0 F0 Q0 J1 F1 Q1 : Type) [AddCommGroup J0] [AddCommGroup F0] [AddCommGroup Q0]
    [AddCommGroup J1] [AddCommGroup F1] [AddCommGroup Q1]
    (a : J0 →+ F0) (b : F0 →+ Q0) (d0 : Q0 →+ J1)
    (c : J1 →+ F1) (e : F1 →+ Q1) (d1 : Q1 →+ J0),
    (∀ x, b x = 0 ↔ ∃ y, a y = x) → (∀ x, d0 x = 0 ↔ ∃ y, b y = x) →
    (∀ x, c x = 0 ↔ ∃ y, d0 y = x) → (∀ x, e x = 0 ↔ ∃ y, c y = x) →
    (∀ x, d1 x = 0 ↔ ∃ y, e y = x) → (∀ x, a x = 0 ↔ ∃ y, d1 y = x) →
    (∀ x, d0 x = 0) → (∀ x : Q1, x = 0) →
    ∀ (ι : Type) (_φ : Q0 ≃+ (ι →₀ ℤ)),
      Function.Bijective c ∧ Function.Injective a ∧
        ∃ s : Q0 →+ F0, ∀ x, b (s x) = x := by
  sorry

end OMA.S_mo_288932
