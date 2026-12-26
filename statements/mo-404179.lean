import Mathlib

/-!
# Hyodo–Kato `(φ, N)`-Modules: Commutation, Eigenspace Shift, and Nilpotency

Source: https://mathoverflow.net/questions/404179 (question body recalling
that Hyodo–Kato cohomology carries a `(φ, N)`-module structure giving a
Galois representation via Fontaine–Colmez).

For a commutative ring `R`, `R`-module `D`, scalar `p : R`, and `R`-linear
endomorphisms `φ, N : D →ₗ[R] D` satisfying the `(φ, N)`-module relation
`N.comp φ = p • (φ.comp N)`, this statement formalizes:
1. **Power commutation:** for every `k : ℕ`,
   `N ^ k * φ = p ^ k • (φ * N ^ k)` and `N * φ ^ k = p ^ k • (φ ^ k * N)`
   in `Module.End R D`.
2. **Kernel invariance:** `∀ v : D, N v = 0 → N (φ v) = 0`, and whenever
   `p` acts injectively on `D` (`∀ x : D, p • x = 0 → x = 0`),
   `∀ v : D, φ v = 0 → φ (N v) = 0`.
3. **Eigenspace shift and automatic nilpotency over a field:** if `K` is a
   field, `p ≠ 0`, `D` is finite-dimensional over `K`, and `N.comp φ = p • (φ.comp N)`,
   then `N` shifts `φ`-eigenvectors from eigenvalue `lam` to `lam / p`
   (`φ v = lam • v → φ (N v) = (lam / p) • N v`); and if `p` is not a root of
   unity (`∀ k : ℕ, 1 ≤ k → p ^ k ≠ 1`), then every `φ`-eigenvector with
   nonzero eigenvalue `lam ≠ 0` is annihilated by some power of `N`
   (`∃ k : ℕ, (N ^ k) v = 0`).

What is not formalized: Hyodo–Kato log-crystalline cohomology, Fontaine–Colmez
equivalence with semistable Galois representations, or rigid analytic groups.

Credit: @yhay81
-/

namespace OMA.S_mo_404179

theorem main : (∀ (R D : Type) [CommRing R] [AddCommGroup D] [Module R D] (p : R) (φ N : Module.End R D), N * φ = p • (φ * N) → (∀ k : ℕ, N ^ k * φ = p ^ k • (φ * N ^ k) ∧ N * φ ^ k = p ^ k • (φ ^ k * N)) ∧ (∀ v : D, N v = 0 → N (φ v) = 0) ∧ ((∀ x : D, p • x = 0 → x = 0) → ∀ v : D, φ v = 0 → φ (N v) = 0)) ∧ (∀ (K D : Type) [Field K] [AddCommGroup D] [Module K D] [Module.Finite K D] (p : K) (φ N : Module.End K D), p ≠ 0 → N * φ = p • (φ * N) → (∀ (lam : K) (v : D), φ v = lam • v → φ (N v) = (lam / p) • N v) ∧ ((∀ k : ℕ, 1 ≤ k → p ^ k ≠ 1) → ∀ (lam : K) (v : D), lam ≠ 0 → φ v = lam • v → ∃ k : ℕ, (N ^ k) v = 0)) := by sorry

end OMA.S_mo_404179
