/-
Genus-0 2-point Gromov-Witten invariants with c_1(L)([A]) = 1: P^n lines and blow-up catch

Source: https://mathoverflow.net/questions/178168
The question asks whether there exist projective algebraic varieties with
nonzero two-point genus-0 Gromov-Witten invariant GW<pt, pt>_{0, [A]} and an
ample line bundle L satisfying c_1(L)([A]) = 1, mentioning projective space
(and perhaps some blow-up) as examples.

We formalize the exact geometric, Mori-theoretic, and intersection-theoretic
core (including a sharp catch on the blow-up Bl_p(P^n)!):
1. Unique line through 2 distinct points in P^n (GW_{0, [line]}(pt, pt) = 1):
   Over ANY field k and ANY n >= 1, for any two distinct points x, y ∈ P^n(k)
   (Projectivization k (Fin (n+1) -> k)), there is a UNIQUE 2-dimensional
   linear subspace W ⊂ k^{n+1} (projective line) containing both lines!
2. Virtual dimension condition for GW_{0, [A]}(pt, pt) ≠ 0:
   On a smooth projective variety X of complex dimension n,
   virDim M_{0,2}(X, [A]) = n + c_1(T_X)([A]) + 2 - 3 = n + c_1(T_X)([A]) - 1.
   Matching the point-constraint codimension n + n = 2n gives the exact equivalence:
   virDim = 2n ↔ c_1(T_X)([A]) = n + 1!
   - For P^n, c_1(T_{P^n})([line]) = n + 1 (exact match!).
   - For a smooth degree-d hypersurface X_d ⊂ P^{n+1} with d >= 2,
     c_1(T_{X_d})([line]) = n + 2 - d < n + 1, so virDim < 2n strictly!
3. Catch on the blow-up Bl_p(P^n) (n >= 2):
   In NS(Bl_p(P^n)) = ℤ H ⊕ ℤ E, any divisor L = a H - b E is ample only if
   L · E = b > 0 and L · (H - E) = a - b > 0. For ANY such ample divisor, its
   intersection with a general line [ℓ] (H · [ℓ] = 1, E · [ℓ] = 0) satisfies
   L · [ℓ] = a >= 2 ≠ 1! (So the blow-up does NOT keep L · [ℓ] = 1!)
4. Product check P^a × P^b (a, b >= 1):
   L = H_1 + H_2 satisfies L · [line × pt] = 1, yet c_1(T) · [line × pt] = a + 1
   < a + b + 1, so virDim < 2(a + b) strictly!

Not formalized: proving the Kobayashi-Ochiai / Cho-Miyaoka-Shepherd-Barron
characterization that X ≅ P^n under the full pseudoeffective/Mori hypotheses.

Conventions: Explicit universe u; projective points via Projectivization;
Picard/Neron-Severi degree calculations over ℤ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_178168

universe u

/-- Virtual dimension of M̄_{0,2}(X, [A]) on an n-dimensional smooth projective variety. -/
def virDim02 (n c1A : ℤ) : ℤ := n + c1A + 2 - 3

theorem main : (∀ (k : Type u) [Field k] (n : ℕ) (x y : Projectivization k (Fin (n + 1) → k)), x ≠ y → ∃! W : Submodule k (Fin (n + 1) → k), Module.finrank k W = 2 ∧ x.rep ∈ W ∧ y.rep ∈ W) ∧ (∀ (n c1A : ℤ), (virDim02 n c1A = 2 * n) ↔ c1A = n + 1) ∧ (∀ (n d : ℤ), 2 ≤ d → virDim02 n (n + 2 - d) < 2 * n) ∧ (∀ (a b : ℤ), 0 < b → 0 < a - b → 2 ≤ a ∧ a ≠ 1) ∧ (∀ (a b : ℤ), 1 ≤ a → 1 ≤ b → virDim02 (a + b) (a + 1) < 2 * (a + b)) := by sorry

end OMA.S_mo_178168
