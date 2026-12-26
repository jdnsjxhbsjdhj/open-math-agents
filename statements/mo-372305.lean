/-
Equivariant Gysin sequence on BG_m: Euler class multiplication on k[t] and cokernel rank

Source: https://mathoverflow.net/questions/372305
The question considers a rank-r vector bundle V over BG_m (i.e., an r-dim
vector space with G_m-action of weights w_1, ..., w_r ∈ Z), writes the Gysin
distinguished triangle i^! k --e--> i^* k --> i^* j_* j^* k where
H^*(BG_m, k) = k[t] (|t| = 2) and i^! k ≃ k[-2r], and notes that e is
multiplication by the equivariant Euler class (∏ w_i) t^r.

We formalize the complete exact algebra of the equivariant Gysin map on k[t]:
1. Equivariant Euler class e(V) = (∏_{i=1}^r w_i) t^r ∈ k[t]:
   - Under direct sum of G_m-representations (concatenation of weight tuples),
     the Euler class is strictly multiplicative: e(V ⊕ W) = e(V) * e(W).
   - Over any integral domain k, the multiplication map
     mulEuler : k[t] ->ₗ[k[t]] k[t], p ↦ e(V) * p, is injective if and only if
     every weight w_i is nonzero in k (e.g. char 0 and all w_i ≠ 0, resolving
     the confusion in the positive-characteristic / zero-weight cases!).
2. Exact computation of the cohomology of the complement (i^* j_* j^* k):
   - When the leading coefficient c = ∏ w_i is a unit in k (in particular over
     any field k of char 0 whenever all weights w_i ≠ 0), the image of mulEuler
     is the principal ideal (t^r) ⊂ k[t], the connecting map produces the
     short exact sequence 0 -> k[t] --(· e(V))--> k[t] -> k[t]/(t^r) -> 0,
     and the cokernel H^*(S(V) / G_m, k) ≅ k[t]/(t^r) is a free k-module of
     exact rank r (matching H^*(P(w_1, ..., w_r), k) = k[t]/(t^r) for weighted
     projective space of dimension r - 1!).
   - In particular, for r = 1 and w = 1 (the standard representation of G_m
     on A^1, whose punctured quotient is [A^1 \ {0} / G_m] = pt!), the cokernel
     k[t]/(t) has rank 1 and is isomorphic as a k-algebra to k = H^*(pt, k)!
   - By contrast, if some weight w_i = 0 (e.g. the trivial line bundle over
     BG_m, so V \ {0} = G_m ×_? with trivial factor), then e(V) = 0, so the
     Gysin map is identically 0, its kernel is all of k[t] (NOT zero!), and its
     cokernel is k[t] (infinite-dimensional, NOT of rank r — matching
     [A^1 \ {0} / G_m] = (A^1 \ {0}) × BG_m when the action is trivial!).
3. Grading shift check:
   With |t| = 2, the Euler class e(V) has cohomological degree 2r, so
   deg(e(V) * t^n) = 2r + 2n, matching i^! k ≃ k[-2r] -> i^* k = k.

Not formalized: the derived/∞-categorical Koszul duality Sh(BG_m) ≃ B-mod
for B = H^*(G_m, k)^∨ = k[u]/(u^2) (|u| = -1) or l-adic six-functor formalism.

Conventions: Explicit universe u; cohomology ring H^*(BG_m, k) = Polynomial k.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_372305

universe u

/-- Equivariant Euler class e(V) = (∏ w_i) * X^r in H^*(BG_m, k) = k[X]. -/
noncomputable def eulerClass (k : Type u) [CommRing k] {r : ℕ} (w : Fin r → ℤ) : Polynomial k :=
  Polynomial.C (∏ i : Fin r, (w i : k)) * Polynomial.X ^ r

/-- The Gysin multiplication map p ↦ e(V) * p on k[X]. -/
noncomputable def gysinMap (k : Type u) [CommRing k] {r : ℕ} (w : Fin r → ℤ) :
    Polynomial k →ₗ[Polynomial k] Polynomial k :=
  LinearMap.mulLeft (Polynomial k) (eulerClass k w)

theorem main : (∀ (k : Type u) [CommRing k] (r₁ r₂ : ℕ) (w₁ : Fin r₁ → ℤ) (w₂ : Fin r₂ → ℤ), eulerClass k (Fin.append w₁ w₂) = eulerClass k w₁ * eulerClass k w₂) ∧ (∀ (k : Type u) [CommRing k] [IsDomain k] (r : ℕ) (w : Fin r → ℤ), Function.Injective (gysinMap k w) ↔ ∀ i : Fin r, (w i : k) ≠ 0) ∧ (∀ (k : Type u) [Field k] (r : ℕ) (w : Fin r → ℤ), (∀ i : Fin r, (w i : k) ≠ 0) → LinearMap.range (gysinMap k w) = Ideal.span {Polynomial.X ^ r} ∧ (eulerClass k w).natDegree = r ∧ 2 * (eulerClass k w).natDegree = 2 * r ∧ Nonempty ((Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ r}) ≃ₗ[k] (Fin r → k)) ∧ Module.finrank k (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ r}) = r) ∧ (∀ (k : Type u) [Field k], Module.finrank k (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 1}) = 1 ∧ Nonempty ((Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k)}) ≃ₐ[k] k)) ∧ (∀ (k : Type u) [CommRing k] (r : ℕ) (w : Fin r → ℤ), (∃ i : Fin r, (w i : k) = 0) → eulerClass k w = 0 ∧ gysinMap k w = 0 ∧ LinearMap.ker (gysinMap k w) = ⊤ ∧ LinearMap.range (gysinMap k w) = ⊥) := by sorry

end OMA.S_mo_372305
