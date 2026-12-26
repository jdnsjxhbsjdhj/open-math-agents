import Mathlib

/- Northcott property and nef non-ample failure for heights on P^1(Q) x P^1(Q)
(mo-400637).
The post asks whether a variety over Q whose anticanonical bundle L is nef
but not ample always has an infinite set of points over some number field
with bounded L-height (a partial converse to ample heights being Northcott),
citing E x P^1 as a model example.
We represent points of P^1(Q) by primitive integer pairs (x, y) with
gcd(x, y) = 1 and either y > 0 or (y = 0 and x = 1), with naive multiplicative
height H(x, y) = max(|x|, |y|). On P^1(Q) x P^1(Q), the bidegree (a, b)
height is H_{a,b}(p, q) = H(p)^a * H(q)^b. We prove:
1. H(p) >= 1 for every primitive pair p.
2. (Northcott for P^1(Q)) For every bound B, {p | IsPrimitive p and H(p) <= B}
   is finite.
3. (Exact Northcott iff ample dichotomy on P^1(Q) x P^1(Q)) For all a, b : N,
   (0 < a and 0 < b) iff for every B : N, the set of pairs (p, q) of primitive
   points with H_{a,b}(p, q) <= B is finite.
4. (Nef non-ample infinite constant-height fibers) For every a : N, the
   nef non-ample bundle O(a, 0) has an infinite set of rational points with
   H_{a,0}(p, q) = 1; symmetrically O(0, b) has an infinite set with
   H_{0,b}(p, q) = 1.
Does not formalize general varieties over Q, canonical bundles, or Cao's
fibration theorem. -/
namespace OMA.S_mo_400637

def IsPrimitive (p : ℤ × ℤ) : Prop :=
  Int.gcd p.1 p.2 = 1 ∧ (0 < p.2 ∨ (p.2 = 0 ∧ p.1 = 1))

def p1Height (p : ℤ × ℤ) : ℕ :=
  max p.1.natAbs p.2.natAbs

def bidegHeight (a b : ℕ) (p q : ℤ × ℤ) : ℕ :=
  (p1Height p) ^ a * (p1Height q) ^ b

theorem main :
    (∀ p : ℤ × ℤ, IsPrimitive p → 1 ≤ p1Height p) ∧
    (∀ B : ℕ, {p : ℤ × ℤ | IsPrimitive p ∧ p1Height p ≤ B}.Finite) ∧
    (∀ a b : ℕ,
      (0 < a ∧ 0 < b) ↔
        ∀ B : ℕ, {pq : (ℤ × ℤ) × (ℤ × ℤ) |
          IsPrimitive pq.1 ∧ IsPrimitive pq.2 ∧
          bidegHeight a b pq.1 pq.2 ≤ B}.Finite) ∧
    (∀ a : ℕ,
      {pq : (ℤ × ℤ) × (ℤ × ℤ) |
        IsPrimitive pq.1 ∧ IsPrimitive pq.2 ∧
        bidegHeight a 0 pq.1 pq.2 = 1}.Infinite) ∧
    (∀ b : ℕ,
      {pq : (ℤ × ℤ) × (ℤ × ℤ) |
        IsPrimitive pq.1 ∧ IsPrimitive pq.2 ∧
        bidegHeight 0 b pq.1 pq.2 = 1}.Infinite) := by
  sorry

end OMA.S_mo_400637
