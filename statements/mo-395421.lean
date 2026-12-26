/-
Adequate equivalence relations on algebraic cycles and quotient exact sequences

Source: https://mathoverflow.net/questions/395421
Motivic cohomology H^{2i}(X, Z(i)) computes the Chow group CH^i(X) (cycles
modulo rational equivalence). The question asks about analogous complexes
computing cycles modulo coarser adequate equivalence relations such as
algebraic, homological, or numerical equivalence.

We formalize the exact lattice, exact-sequence, and coarseness theory of
adequate equivalence relations modeled as subgroups E_rat <= E_alg <= E_hom <= E_num
of a cycle group Z:
1. Canonical quotient tower and short exact sequences: for any abelian group Z
   and subgroups E1 <= E2 <= Z, there is a canonical surjective homomorphism
     q : (Z / E1) ->+ (Z / E2)
   satisfying:
   - the inclusion E2 / E1 (modeled as E2.comap ...) maps injectively into
     Z / E1 with image equal to ker q (exact sequence 0 -> E2/E1 -> Z/E1 -> Z/E2 -> 0);
   - Third Isomorphism Theorem: (Z / E1) / ker q ~=+ Z / E2.
2. Numerical equivalence as the coarsest relation respecting an intersection
   pairing: given any bi-additive pairing pair : Z ->+ (W ->+ Z), its left
   kernel numKer pair = { z : Z | pair z = 0 } is an AddSubgroup of Z, the
   pairing descends to a left-nondegenerate pairing on Z / numKer pair, and
   every subgroup E <= Z on which pair vanishes satisfies E <= numKer pair.
3. Strict separation of the quotient tower: on Z = Z x Z with pairing
   pair (a, b) c = a * c, the subgroups E_rat = bot, E_alg = {0} x (2Z), and
   E_num = {0} x Z satisfy E_rat < E_alg < E_num, with nontrivial kernels on
   both quotient maps Z / E_rat -> Z / E_alg -> Z / E_num.

Not formalized: motivic complexes / Lawson homology realizing H^{2i}(X, Z(i))
for algebraic equivalence over C.

Conventions: Cycle groups Z and dual cycle groups W live in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_395421

/-- Left kernel of a bi-additive intersection pairing (numerical equivalence). -/
def numKer {Z W : Type u} [AddCommGroup Z] [AddCommGroup W]
    (pair : Z →+ (W →+ ℤ)) : AddSubgroup Z :=
  pair.ker

theorem main : (∀ (Z : Type u) [AddCommGroup Z] (E1 E2 : AddSubgroup Z), ∀ (h : E1 ≤ E2), ∃ (q : (Z ⧸ E1) →+ (Z ⧸ E2)), Function.Surjective q ∧ (∀ z : Z, q (QuotientAddGroup.mk z) = QuotientAddGroup.mk z) ∧ q.ker = E2.map (QuotientAddGroup.mk' E1) ∧ Nonempty (((Z ⧸ E1) ⧸ q.ker) ≃+ (Z ⧸ E2)) ∧ (let i : E2 →+ (Z ⧸ E1) := (QuotientAddGroup.mk' E1).comp E2.subtype; i.range = q.ker ∧ i.ker = E1.comap E2.subtype ∧ Nonempty ((E2 ⧸ E1.comap E2.subtype) ≃+ q.ker))) ∧ (∀ (Z W : Type u) [AddCommGroup Z] [AddCommGroup W] (pair : Z →+ (W →+ ℤ)), (∃ pbar : (Z ⧸ numKer pair) →+ (W →+ ℤ), (∀ z : Z, pbar (QuotientAddGroup.mk z) = pair z) ∧ ∀ x : Z ⧸ numKer pair, pbar x = 0 → x = 0) ∧ (∀ E : AddSubgroup Z, (∀ z ∈ E, pair z = 0) → E ≤ numKer pair)) ∧ (∃ (E1 E2 : AddSubgroup (ℤ × ℤ)) (pair : (ℤ × ℤ) →+ (ℤ →+ ℤ)), E1 < E2 ∧ E2 < numKer pair ∧ (∀ p ∈ E1, pair p = 0) ∧ (∀ p ∈ E2, pair p = 0)) := by sorry

end OMA.S_mo_395421
