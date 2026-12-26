import Mathlib

/-!
# The invariants of the Wiles defect on the basic Hecke algebras of congruent eigenforms

Source: https://mathoverflow.net/questions/440545
Credit: @Kay0k1

The post recalls the numerical invariants behind Wiles defect and the numerical criterion: for a
surjection lambda_A : A to O with kernel p_A, the cotangent module Phi_A = p_A / p_A^2, and the
congruence module, which for M = A is A / (A[p_A] + A[A[p_A]]), measured by the congruence
ideal eta_A = lambda_A(A[p_A]) where A[p_A] is the annihilator of p_A. It asks for context:
why the Hecke algebra matters and why R to T being an isomorphism (of complete intersections)
is the key point.

This file computes these invariants exactly in the two basic models of a Hecke algebra over a
coefficient ring O, with m a nonzerodivisor (for a DVR, m = varpi^n).
1. Two eigenforms congruent modulo m: A is the ring of pairs (a, b) in O x O with a = b mod m,
   and lambda_A is the first coordinate. Then p_A consists of the (0, b) with m dividing b,
   p_A^2 consists of the (0, b) with m^2 dividing b (so Phi_A is O / m), and the congruence
   ideal is (m). So Phi_A and O / eta_A agree, which is the equality case of the criterion.
2. Three eigenforms pairwise congruent modulo m: A is the ring of triples congruent modulo m.
   Then p_A consists of the (0, b, c) with m dividing b and c, p_A^2 of those with m^2
   dividing b and c (so Phi_A is (O / m)^2), while the congruence ideal is still (m). So
   Phi_A is strictly larger than O / eta_A when m is not a unit.

Scope: only these ring theoretic computations are formalized. Modular curves, Hecke operators,
Galois representations, deformation rings, patching and the numerical criterion itself
(equality iff complete intersection) are not.
-/

namespace OMA.S_mo_440545

/-- Pairs of elements of `O` congruent modulo `m`: the Hecke algebra of two eigenforms with
coefficients in `O` that are congruent modulo `m`. -/
def heckePair {O : Type} [CommRing O] (m : O) : Subring (O × O) :=
  ((Ideal.Quotient.mk (Ideal.span {m})).comp (RingHom.fst O O)).eqLocus
    ((Ideal.Quotient.mk (Ideal.span {m})).comp (RingHom.snd O O))

/-- Triples of elements of `O` pairwise congruent modulo `m`. -/
def heckeTriple {O : Type} [CommRing O] (m : O) : Subring (O × O × O) :=
  ((Ideal.Quotient.mk (Ideal.span {m})).comp (RingHom.fst O (O × O))).eqLocus
      ((Ideal.Quotient.mk (Ideal.span {m})).comp
        ((RingHom.fst O O).comp (RingHom.snd O (O × O)))) ⊓
    ((Ideal.Quotient.mk (Ideal.span {m})).comp (RingHom.fst O (O × O))).eqLocus
      ((Ideal.Quotient.mk (Ideal.span {m})).comp
        ((RingHom.snd O O).comp (RingHom.snd O (O × O))))

/-- The augmentation `lambda_A` of the pair algebra: the first eigenform. -/
def lam2 {O : Type} [CommRing O] (m : O) : heckePair m →+* O :=
  (RingHom.fst O O).comp (heckePair m).subtype

/-- The augmentation `lambda_A` of the triple algebra: the first eigenform. -/
def lam3 {O : Type} [CommRing O] (m : O) : heckeTriple m →+* O :=
  (RingHom.fst O (O × O)).comp (heckeTriple m).subtype

theorem main :
    ∀ (O : Type) [CommRing O] (m : O), (∀ c : O, m * c = 0 → c = 0) →
      (∀ x : heckePair m, x ∈ RingHom.ker (lam2 m) ↔ x.val.1 = 0 ∧ m ∣ x.val.2) ∧
      (∀ x : heckePair m, x ∈ RingHom.ker (lam2 m) ^ 2 ↔ x.val.1 = 0 ∧ m ^ 2 ∣ x.val.2) ∧
      (∀ a : O, (∃ y : heckePair m,
          (∀ z ∈ RingHom.ker (lam2 m), y * z = 0) ∧ lam2 m y = a) ↔ m ∣ a) ∧
      (∀ x : heckeTriple m, x ∈ RingHom.ker (lam3 m) ↔
          x.val.1 = 0 ∧ m ∣ x.val.2.1 ∧ m ∣ x.val.2.2) ∧
      (∀ x : heckeTriple m, x ∈ RingHom.ker (lam3 m) ^ 2 ↔
          x.val.1 = 0 ∧ m ^ 2 ∣ x.val.2.1 ∧ m ^ 2 ∣ x.val.2.2) ∧
      (∀ a : O, (∃ y : heckeTriple m,
          (∀ z ∈ RingHom.ker (lam3 m), y * z = 0) ∧ lam3 m y = a) ↔ m ∣ a) := by
  sorry

end OMA.S_mo_440545
