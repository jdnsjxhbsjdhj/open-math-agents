/-
Binary forms under SL₂: transitivity on linear forms and discriminant invariance for quadrics

Source: https://mathoverflow.net/questions/279312
The question recalls classical invariant theory for binary forms — polynomial
invariants of the SL₂(ℂ)-action on Sym^d(ℂ²) — and asks how the equivariant
derived category of ℙ(Sym^d(ℂ²)) behaves in low degrees where all invariants
and GIT quotients are known explicitly.

We formalize the exact low-degree (d = 1, 2) SL₂ invariant theory over arbitrary
commutative rings and fields (working even in characteristic 2 without dividing by 2!):
1. Degree d = 1 (linear forms Sym¹(k²) = k²):
   SL₂(k) acts transitively on ALL nonzero vectors v ∈ k² \ {0} (there exists
   g ∈ SL₂(k) with g.mulVec ![1, 0] = v!). Consequently, EVERY SL₂(k)-invariant
   function f : (Fin 2 → k) → k is constant on k² \ {0} (giving trivial GIT
   quotient — only constant polynomial invariants!).
2. Degree d = 2 (binary quadratic forms q(x, y) = a x² + b x y + c y²):
   Defining the pullback action actQuad g q induced by substituting (x, y) ↦ g (x, y)
   and the discriminant disc(a, b, c) = b² - 4 a c:
   - Exact polynomial pullback identity: evalQuad (actQuad g q) v = evalQuad q (g.mulVec v);
   - Exact right-action laws: actQuad 1 q = q and actQuad (g * h) q = actQuad h (actQuad g q);
   - Exact relative-invariant law for ALL g ∈ M₂(R):
     disc (actQuad g q) = g.det ^ 2 * disc q!
   - In particular, for ALL g ∈ SL₂(R) (g.det = 1), disc (actQuad g q) = disc q
     (so disc generates the classical 1-dimensional invariant ring k[a, b, c]^{SL₂} = k[Δ]!).
3. Discriminant nondegeneracy on split vs double forms:
   disc (1, 0, -1) = 4, disc (0, 1, 0) = 1 (unit over EVERY ring!), and
   disc (1, 0, 0) = 0 (unstable double root x²!).

Not formalized: computing the equivariant derived category D^b_{SL₂}(ℙ(Sym^d ℂ²))
or higher-degree (d ≥ 3) classical covariant rings.

Conventions: Explicit universe u; matrices via Matrix (Fin 2) (Fin 2) R;
quadratic forms as triples R × R × R (avoiding division by 2).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_279312

universe u

/-- Evaluation of a binary quadratic form q = (a, b, c) at v = (x, y). -/
def evalQuad {R : Type u} [CommRing R] (q : R × R × R) (v : Fin 2 → R) : R :=
  q.1 * v 0 ^ 2 + q.2.1 * v 0 * v 1 + q.2.2 * v 1 ^ 2

/-- Discriminant Δ(a, b, c) = b² - 4 a c of a binary quadratic form. -/
def discQuad {R : Type u} [CommRing R] (q : R × R × R) : R :=
  q.2.1 ^ 2 - 4 * q.1 * q.2.2

/-- Pullback action of M₂(R) on binary quadratic forms: q ↦ q ∘ g. -/
def actQuad {R : Type u} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) (q : R × R × R) :
    R × R × R :=
  (q.1 * g 0 0 ^ 2 + q.2.1 * g 0 0 * g 1 0 + q.2.2 * g 1 0 ^ 2,
   2 * q.1 * g 0 0 * g 0 1 + q.2.1 * (g 0 0 * g 1 1 + g 0 1 * g 1 0) + 2 * q.2.2 * g 1 0 * g 1 1,
   q.1 * g 0 1 ^ 2 + q.2.1 * g 0 1 * g 1 1 + q.2.2 * g 1 1 ^ 2)

theorem main : (∀ (k : Type u) [Field k] (v : Fin 2 → k), v ≠ 0 → ∃ g : Matrix (Fin 2) (Fin 2) k, g.det = 1 ∧ g.mulVec ![1, 0] = v) ∧ (∀ (k : Type u) [Field k] (f : (Fin 2 → k) → k), (∀ g : Matrix (Fin 2) (Fin 2) k, g.det = 1 → ∀ v, f (g.mulVec v) = f v) → ∀ v : Fin 2 → k, v ≠ 0 → f v = f ![1, 0]) ∧ (∀ (R : Type u) [CommRing R] (g h : Matrix (Fin 2) (Fin 2) R) (q : R × R × R) (v : Fin 2 → R), evalQuad (actQuad g q) v = evalQuad q (g.mulVec v) ∧ actQuad 1 q = q ∧ actQuad (g * h) q = actQuad h (actQuad g q) ∧ discQuad (actQuad g q) = g.det ^ 2 * discQuad q ∧ (g.det = 1 → discQuad (actQuad g q) = discQuad q)) ∧ (∀ (R : Type u) [CommRing R], discQuad ((0 : R), (1 : R), (0 : R)) = 1 ∧ discQuad ((1 : R), (0 : R), (0 : R)) = 0 ∧ discQuad ((1 : R), (0 : R), (-1 : R)) = 4) := by sorry

end OMA.S_mo_279312
