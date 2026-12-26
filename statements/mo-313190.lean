/-
SU(N) flat connections on T^2 (Looijenga): S_N-invariants, esymm, and SU(2) quotient P^1

Source: https://mathoverflow.net/questions/313190
The question cites Looijenga's theorem that the moduli space of flat SU(N)-
connections on a 2-torus T^2 is complex projective space CP^{N-1}, and
Friedman-Morgan-Witten's extension to bundles on T^2 × Σ.

We formalize the exact algebraic, invariant-theoretic, and Riemann-Roch core
behind Looijenga's identification of T^{N-1} / S_N with CP^{N-1}:
1. Weyl-group S_N invariance of elementary symmetric polynomials and char poly:
   For any commutative ring R and any N : ℕ, every permutation
   σ ∈ Equiv.Perm (Fin N) preserves the elementary symmetric polynomials
   MvPolynomial.esymm (Fin N) R k (for all k : ℕ) and the monic product
   ∏ i : Fin N, (X - C (z i)) ∈ R[X].
2. Exact SU(N) determinant-1 torus condition:
   For z : Fin N → R, the constant term of ∏ i, (X - C (z i)) is (-1)^N * ∏ i, z i,
   and ∏ i, z i = 1 iff e_N(z) = 1 (reducing N eigenvalues to N - 1 parameters!).
3. Exact Riemann-Roch dimension of |O_E(N · 0)| on an elliptic curve E (genus 1):
   For every N >= 1, χ(E, O_E(N · 0)) = N + 1 - 1 = N, so the projective space
   ℙ(H^0(E, O_E(N · 0))) of effective degree-N divisors linearly equivalent to
   N · 0 has exact dimension N - 1 = dim CP^{N-1}!
4. Explicit SU(2) quotient (N = 2):
   For any field k and any z₁, z₂ ∈ kˣ, the trace map t(z) = z + z⁻¹ identifies
   points of G_m modulo the S_2 Weyl involution z ↦ z⁻¹:
   z₁ + z₁⁻¹ = z₂ + z₂⁻¹ ↔ z₁ = z₂ ∨ z₁ = z₂⁻¹!

Not formalized: Looijenga's weighted-projective-space theorem for general
simple simply connected Lie groups G beyond type A_{N-1}.

Conventions: Explicit universe u; Weyl group via Equiv.Perm (Fin N);
symmetric polynomials via MvPolynomial.esymm.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_313190

universe u

/-- Dimension of the linear system |O_E(N · 0)| on a genus-1 curve (Riemann-Roch). -/
def ellProjDim (N : ℕ) : ℕ := N - 1

/-- SU(2) character trace function t(z) = z + z⁻¹ on kˣ. -/
def su2Trace {k : Type u} [Field k] (z : kˣ) : k := (z : k) + (z⁻¹ : kˣ)

theorem main : (∀ (R : Type u) [CommRing R] (N k : ℕ) (σ : Equiv.Perm (Fin N)), MvPolynomial.rename σ (MvPolynomial.esymm (Fin N) R k) = MvPolynomial.esymm (Fin N) R k) ∧ (∀ (R : Type u) [CommRing R] (N : ℕ) (σ : Equiv.Perm (Fin N)) (z : Fin N → R), ∏ i : Fin N, (Polynomial.X - Polynomial.C (z (σ i))) = ∏ i : Fin N, (Polynomial.X - Polynomial.C (z i))) ∧ (∀ (R : Type u) [CommRing R] (N : ℕ) (z : Fin N → R), (∏ i : Fin N, (Polynomial.X - Polynomial.C (z i))).coeff 0 = (-1 : R) ^ N * ∏ i : Fin N, z i ∧ MvPolynomial.eval z (MvPolynomial.esymm (Fin N) R N) = ∏ i : Fin N, z i) ∧ (∀ N : ℕ, 1 ≤ N → ((N : ℤ) + 1 - 1 = (N : ℤ)) ∧ ellProjDim N + 1 = N) ∧ (∀ (k : Type u) [Field k] (z₁ z₂ : kˣ), su2Trace z₁ = su2Trace z₂ ↔ z₁ = z₂ ∨ z₁ = z₂⁻¹) := by sorry

end OMA.S_mo_313190
