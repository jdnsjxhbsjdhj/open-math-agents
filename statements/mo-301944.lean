/-
Tangent and cotangent bundle of a smooth algebraic stack M_G^s: dimensions and symplectic pairing

Source: https://mathoverflow.net/questions/301944
The question considers the tangent and cotangent bundles/stacks of the moduli
stack M_G^s of stable principal G-bundles over a smooth complex projective
curve X of genus g, and embedding T^* M_G^s into the moduli stack M_{G,Higgs}^s
of stable G-Higgs bundles.

We formalize the exact dimension formulas for M_G^s, its coarse moduli space,
and its cotangent (Higgs) bundle, plus the canonical symplectic structure on
T^* = V x V^*:
1. Moduli dimensions for a smooth curve X of genus g >= 2 and reductive group G
   (dim G = dG, dim Z(G) = dZ):
   - Stack dimension (from Riemann-Roch -chi(X, ad P) = (g - 1) * dG):
       dimStack g dG = (g - 1) * dG;
   - Coarse moduli dimension (rigidifying by center Z(G)):
       dimCoarse g dG dZ = (g - 1) * dG + dZ;
   - Cotangent / Higgs stack and coarse dimensions:
       2 * dimStack g dG = 2 * (g - 1) * dG  and  2 * dimCoarse g dG dZ = 2 * (g - 1) * dG + 2 * dZ;
   - Classical specializations:
     (a) G = GL_r (dG = r^2, dZ = 1): dimCoarse = r^2 * (g - 1) + 1 (and r = 1 gives g = dim Pic(X)!);
     (b) G = SL_r (dG = r^2 - 1, dZ = 0): dimCoarse = (r^2 - 1) * (g - 1) = dimStack!
2. Canonical holomorphic symplectic form on V x V^* (Serre duality T^* = H^1 x H^0):
   For ANY field K and finite-dimensional K-vector space V, define
     cotSymp ((v1, f1), (v2, f2)) = f2 v1 - f1 v2
   on V x Module.Dual K V. Prove:
   - Alternating: cotSymp x x = 0 for all x;
   - Skew-symmetric: cotSymp x y = -cotSymp y x for all x, y;
   - Nondegenerate: (forall y, cotSymp x y = 0) -> x = 0;
   - Exact cotangent dimension: finrank_K (V x Module.Dual K V) = 2 * finrank_K V.

Not formalized: codimension >= 2 complement of T^* M_G^s inside the moduli
stack M_{G,Higgs}^s of stable G-Higgs bundles.

Conventions: fields and vector spaces live in Type; dimensions live in Z and N.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_301944

/-- Canonical symplectic pairing ((v1, f1), (v2, f2)) |-> f2 v1 - f1 v2 on V x V^*. -/
def cotSymp {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (x y : V × Module.Dual K V) : K :=
  y.2 x.1 - x.2 y.1

theorem main : (∀ (g dG dZ r : ℕ), 2 ≤ g → 1 ≤ r → let dimSt : ℤ := ((g : ℤ) - 1) * (dG : ℤ); let dimC : ℤ := dimSt + (dZ : ℤ); 2 * dimC = 2 * ((g : ℤ) - 1) * (dG : ℤ) + 2 * (dZ : ℤ) ∧ (((g : ℤ) - 1) * (1 : ℤ) ^ 2 + 1 = (g : ℤ)) ∧ (((g : ℤ) - 1) * ((r : ℤ) ^ 2 - 1) + 0 = ((r : ℤ) ^ 2 - 1) * ((g : ℤ) - 1))) ∧ (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V], (∀ x : V × Module.Dual K V, cotSymp x x = 0) ∧ (∀ x y : V × Module.Dual K V, cotSymp x y = -cotSymp y x) ∧ (∀ x : V × Module.Dual K V, (∀ y : V × Module.Dual K V, cotSymp x y = 0) → x = 0) ∧ Module.finrank K (V × Module.Dual K V) = 2 * Module.finrank K V) := by sorry

end OMA.S_mo_301944
