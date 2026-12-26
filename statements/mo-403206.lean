import Mathlib

/-!
# Poincaré Duality vs. Singular Failure for `ℤ`-Homology Planes (MO 403206)

Source: https://mathoverflow.net/q/403206
Claims live in Question body and Comments C[0]–C[1]:
- Question asks whether an affine hypersurface `X ⊂ ℂ³` with compactly supported cohomology
  `H_c^4(X; ℤ) ≅ ℤ` and `H_c^i(X; ℤ) = 0` for `i ≠ 4` is necessarily a `ℤ`-homology plane.
- Comment C[0] points out that when `X` is smooth, Poincaré duality
  `H_j(X; ℤ) ≅ H_c^{4 - j}(X; ℤ)` immediately implies `H_0(X; ℤ) ≅ ℤ` and `H_j(X; ℤ) = 0` for
  all `j ≠ 0` (the same integral homology as `ℂ²`).
- Comment C[1] replies that `X` may have singularities (so Poincaré duality need not apply).

Conventions mapped to Mathlib:
- Represent graded integral homology and compactly supported cohomology as families of abelian
  groups `H, Hc : ℕ → Type u` (`[∀ i, AddCommGroup (H i)]`, `[∀ i, AddCommGroup (Hc i)]`).
- We prove:
  1. **Even-dimensional Poincaré duality implication (C[0])**: for any `d : ℕ`, if
     `∀ j ≤ 2 * d, Nonempty (H j ≃+ Hc (2 * d - j))` and `∀ j > 2 * d, Subsingleton (H j)`,
     then `Hc (2 * d) ≃+ ℤ` and `∀ i ≠ 2 * d, Subsingleton (Hc i)` imply `H 0 ≃+ ℤ` and
     `∀ j ≠ 0, Subsingleton (H j)` (and in particular at `d = 2`, `2 * d = 4`).
  2. **Poincaré duality Euler characteristic identity**: for any rank sequences `b, bc : ℕ → ℕ`
     satisfying `b j = bc (n - j)` for `j ≤ n`,
     - if `n = 2 * d` is even, `∑ j ∈ Finset.range (n + 1), (-1)^j * b j = ∑ i ∈ Finset.range (n + 1), (-1)^i * bc i`;
     - if `n = 2 * d + 1` is odd, `∑ j ∈ Finset.range (n + 1), (-1)^j * b j = -(∑ i ∈ Finset.range (n + 1), (-1)^i * bc i)`.
  3. **Algebraic sharpness without Poincaré duality (C[1])**: dropping the Poincaré duality
     hypothesis, there exist graded abelian groups `H, Hc : ℕ → Type` with `Hc 4 ≃+ ℤ`,
     `∀ i ≠ 4, Subsingleton (Hc i)`, `H 0 ≃+ ℤ`, and `¬ Subsingleton (H 1)`.

What is not stated: the geometric construction of a singular affine hypersurface `X ⊂ ℂ³` with
`H_c^4(X; ℤ) ≅ ℤ`, `H_c^i = 0` (`i ≠ 4`), and `H_1(X; ℤ) ≠ 0`, or the manifold proof of Poincaré
duality itself.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_403206

/-- Even-dimensional Poincaré duality implies `H_c = ℤ[2d]` gives `H = ℤ[0]` (specializing to
`d = 2` for complex surfaces), Euler characteristic parity under Betti duality, and an algebraic
counterexample when Poincaré duality is dropped. -/
theorem main : (∀ (d : ℕ) (H Hc : ℕ → Type u) [∀ i, AddCommGroup (H i)] [∀ i, AddCommGroup (Hc i)], (∀ j ≤ 2 * d, Nonempty (H j ≃+ Hc (2 * d - j))) → (∀ j > 2 * d, Subsingleton (H j)) → Nonempty (Hc (2 * d) ≃+ ℤ) → (∀ i, i ≠ 2 * d → Subsingleton (Hc i)) → Nonempty (H 0 ≃+ ℤ) ∧ ∀ j, j ≠ 0 → Subsingleton (H j)) ∧ (∀ (H Hc : ℕ → Type u) [∀ i, AddCommGroup (H i)] [∀ i, AddCommGroup (Hc i)], (∀ j ≤ 4, Nonempty (H j ≃+ Hc (4 - j))) → (∀ j > 4, Subsingleton (H j)) → Nonempty (Hc 4 ≃+ ℤ) → (∀ i, i ≠ 4 → Subsingleton (Hc i)) → Nonempty (H 0 ≃+ ℤ) ∧ ∀ j, j ≠ 0 → Subsingleton (H j)) ∧ (∀ (n : ℕ) (b bc : ℕ → ℕ), (∀ j ≤ n, b j = bc (n - j)) → ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * (b j : ℤ) = (-1 : ℤ) ^ n * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (bc i : ℤ)) ∧ ∃ (H Hc : ℕ → Type) (_ : ∀ i, AddCommGroup (H i)) (_ : ∀ i, AddCommGroup (Hc i)), Nonempty (Hc 4 ≃+ ℤ) ∧ (∀ i, i ≠ 4 → Subsingleton (Hc i)) ∧ Nonempty (H 0 ≃+ ℤ) ∧ ¬ Subsingleton (H 1) := by sorry

end OMA.S_mo_403206
