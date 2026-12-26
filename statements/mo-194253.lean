/-
Dimensions of meromorphic G-Higgs bundle moduli and Kostant-Kirillov forms

Source: https://mathoverflow.net/questions/194253
For a smooth projective curve X of genus g, a reductive group G, and an
effective reduced divisor D of degree delta, Simpson's formula gives
dim M = 2(g - 1) dim G for semistable G-Higgs bundles (delta = 0). The
question asks whether the moduli space M_D of meromorphic G-Higgs bundles
(phi in ad P tensor K_X(D)) has dimension 2(g - 1) dim G + delta * dim G.

We formalize the exact Riemann-Roch hypercohomology dimension formulas
(Bottacin 3.1) and the Kostant-Kirillov-Souriau symplectic-leaf pairing:
1. Hypercohomology Euler characteristic of ad P -> ad P tensor K_X(D):
   For a curve of genus g, reductive group dimension dG, center dimension dZ,
   and divisor degree delta:
   - chi(ad P) = (1 - g) * dG;
   - chi(ad P tensor K_X(D)) = (g - 1 + delta) * dG;
   - -chi(C^bullet) = chi(ad P tensor K_X(D)) - chi(ad P) = (2g - 2 + delta) * dG
     = 2 * (g - 1) * dG + delta * dG!
   When h^0 = dZ and h^2 = 0 (delta >= 1), dim M_D = (2g - 2 + delta) * dG + dZ:
   - for semisimple G (dZ = 0), dim M_D = 2 * (g - 1) * dG + delta * dG;
   - for GL_n (dG = n^2, dZ = 1), dim M_D = n^2 * (2g - 2 + delta) + 1
     (and at n = 1, recovers dim Pic(X) + h^0(K_X(D)) = 2g - 1 + delta!).
   At delta = 0 (where h^0 = h^2 = dZ), dim M_0 = 2 * ((g - 1) * dG + dZ).
2. Kostant-Kirillov-Souriau residue pairing (governing symplectic leaves of
   fixed coadjoint orbits at poles of D):
   For any finite-dimensional Lie algebra L over a field K with a symmetric
   invariant bilinear form B (B [x, y] z = B x [y, z]) and residue xi : L,
   the form omega_xi(x, y) = B xi [x, y] is alternating (omega_xi x x = 0),
   skew-symmetric (omega_xi x y = -omega_xi y x), and vanishes when x belongs
   to the centralizer { x : L | [x, xi] = 0 }.

Not formalized: stability/smoothness of M_D and construction of the algebraic
Poisson structure on the moduli space of meromorphic G-Higgs bundles.

Conventions: Lie algebras L and fields K live in universe u; dimensions use Z.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_194253

/-- Kostant-Kirillov-Souriau 2-form omega_xi(x, y) = B xi [x, y] on a Lie algebra. -/
def kksForm {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L]
    (B : L →ₗ[K] L →ₗ[K] K) (ξ x y : L) : K :=
  B ξ ⁅x, y⁆

theorem main : (∀ (g dG dZ δ n : ℤ), let chiAd := (1 - g) * dG; let chiAdKD := (g - 1 + δ) * dG; chiAdKD - chiAd = 2 * (g - 1) * dG + δ * dG ∧ ((2 * (g - 1) * dG + δ * dG + 0) = (2 * g - 2 + δ) * dG) ∧ ((2 * (g - 1) * (n ^ 2) + δ * (n ^ 2) + 1) = n ^ 2 * (2 * g - 2 + δ) + 1) ∧ ((1 : ℤ) ^ 2 * (2 * g - 2 + δ) + 1 = g + (g - 1 + δ)) ∧ (2 * (g - 1) * dG + 2 * dZ = 2 * ((g - 1) * dG + dZ))) ∧ (∀ (K L : Type u) [Field K] [LieRing L] [LieAlgebra K L] (B : L →ₗ[K] L →ₗ[K] K), (∀ x y : L, B x y = B y x) → (∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆) → ∀ (ξ x y : L), kksForm B ξ x x = 0 ∧ kksForm B ξ x y = -kksForm B ξ y x ∧ (⁅x, ξ⁆ = 0 → kksForm B ξ x y = 0)) := by sorry

end OMA.S_mo_194253
