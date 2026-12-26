import Mathlib

namespace OMA.S_mo_324566

/-!
# Corks and Stein twists on 4-manifolds: Euler invariants, involution, and extension criterion

Source: https://mathoverflow.net/q/324566 (question body recalls the definition of a cork (C, t)
as a contractible 4-manifold C with boundary diffeomorphism t : dC -> dC that does not extend to
a diffeomorphism of C, cork twists M1(C, t) = M2 between exotic 4-manifolds, and Stein corks
where t^2 = id).

Formalized here are the exact algebraic-topology and gluing-equivalence identities:
(1) exact Euler-characteristic identities for contractible 4-manifolds and Poincare-dual closed
    3-manifolds: for b(0) = 1, b(1) = b(2) = b(3) = b(4) = 0, chi_4(b) = 1; for any closed
    orientable 3-manifold satisfying Poincare duality b_k = b_{3-k}, chi_3(b) = 0; and under
    Mayer-Vietoris gluing along an integer homology 3-sphere boundary (chi_3 = 0),
    chi(X union_M C) = chi(X) + chi(C) - chi(M) = chi(X) + 1 (independent of the twist t!);
(2) exact involution property of a Stein cork twist: if t : B ~= B satisfies t o t = id, then
    t.symm = t, and two consecutive twists return the identity gluing map;
(3) exact gluing-equivalence theorem explaining why a cork requires non-extendability of t:
    modeling M_id = X +_id C and M_t = X +_t C as pushouts of an inclusion i : B -> X and a
    boundary inclusion j : B -> C twisted by a bijection t : B ~= B, any extension T : C ~= C
    satisfying T(j(b)) = j(t(b)) induces an explicit bijection between the glued spaces
    preserving X pointwise (so a twist that extends produces no exotic pair!).

Not formalized: smooth 4-manifold structures, Stein fillings, Donaldson/Seiberg-Witten invariants,
or Akbulut's concrete cork (W_1, tau).

Credit: @yhay81
-/

universe u v w

def chi4 (b : Fin 5 → ℤ) : ℤ := b 0 - b 1 + b 2 - b 3 + b 4
def chi3 (b : Fin 4 → ℤ) : ℤ := b 0 - b 1 + b 2 - b 3

def glueRel {X : Type u} {C : Type v} {B : Type w}
    (i : B → X) (j : B → C) (t : B ≃ B) : Setoid (X ⊕ C) :=
  Relation.EqvGen.setoid fun p q =>
    ∃ b : B, (p = Sum.inl (i b) ∧ q = Sum.inr (j (t b)))

theorem main : (chi4 ![1, 0, 0, 0, 0] = 1 ∧ (∀ b : Fin 4 → ℤ, b 0 = b 3 → b 1 = b 2 → chi3 b = 0) ∧ (∀ (χX χC χM : ℤ), χC = 1 → χM = 0 → χX + χC - χM = χX + 1)) ∧ (∀ (B : Type u) (t : B ≃ B), (∀ b, t (t b) = b) → t.symm = t ∧ ∀ b, (t.trans t) b = b) ∧ (∀ (X : Type u) (C : Type v) (B : Type w) (i : B → X) (j : B → C) (t : B ≃ B) (T : C ≃ C), (∀ b, T (j b) = j (t b)) → ∃ e : Quotient (glueRel i j (Equiv.refl B)) ≃ Quotient (glueRel i j t), ∀ x : X, e (Quotient.mk _ (Sum.inl x)) = Quotient.mk _ (Sum.inl x)) := by sorry

end OMA.S_mo_324566
