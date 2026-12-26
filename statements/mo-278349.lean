import Mathlib

/-!
# Complementary Bifoliation Obstructions on Spheres and `ℂℙ²` (MO 278349)

Source: https://mathoverflow.net/q/278349
Claims live in Question body (bullets 1–3) and Comment C[0]:
- Question defines a `(k, n - k)`-bifoliation on an `n`-manifold `M` as a pair of complementary
  foliations whose tangent bundles split `TM` as an internal direct sum `Tℰ ⊕ Tℱ`, and states:
  1. Every `n`-manifold admits a `(0, n)`-bifoliation.
  2. Symmetry: a `(k, n - k)`-bifoliation yields an `(n - k, k)`-bifoliation.
  3. If `S^n` admits a `(k, n - k)`-bifoliation with `1 ≤ k ≤ n - 1`, then `n` is odd (for even
     `n`, `TS^n` admits no nontrivial splitting).
- Comment C[0] proves that `ℂℙ²` admits no splitting `Tℂℙ² = E₀ ⊕ E₁` into rank-2 real vector
  bundles: since `c₁(Tℂℙ²) = 3` and `c₂(Tℂℙ²) = 3`, we have `w₂(Tℂℙ²) = 1` and `w₄(Tℂℙ²) = 1` in
  `H^*(ℂℙ²; ℤ/2ℤ) ≅ (ℤ/2ℤ)[x]/(x³)` (with `deg x = 2`), while `w(Eᵢ) = 1 + w₂(Eᵢ)` (using
  `H¹(ℂℙ²; ℤ/2ℤ) = 0`, so `w₁(Eᵢ) = 0`) and `w(Tℂℙ²) = w(E₀) w(E₁)` yield `1 = w₂(E₀) + w₂(E₁)`
  and `1 = w₂(E₀) w₂(E₁)` in `ℤ/2ℤ`, a contradiction.

Conventions mapped to Mathlib:
- Linear-algebraic splitting: an internal direct-sum splitting `IsCompl E F` of submodules of a
  finite-dimensional real vector space `V` (`(⊥, ⊤)`, symmetry `IsCompl.symm`, and rank additivity
  `finrank E + finrank F = finrank V`).
- Even-sphere Euler-class obstruction: in `SnInt := ℤ[X]/(X^2)` (modeling `H^*(S^n; ℤ)` with
  `u := mk X` in degree `n`), `χ(S^n) = 1 + (-1)^n` vanishes iff `n` is odd, equals `2` when `n`
  is even, and `e₀ * e₁ ≠ 2 • u` whenever `e₀ = 0 ∨ e₁ = 0` (reflecting `H^k(S^n; ℤ) = 0` for
  `0 < k < n`).
- `ℂℙ²` Stiefel–Whitney ring: `CP2Mod2 := (ZMod 2)[X]/(X^3)` with generator `x := mk X`
  (modeling `H^{2*}(ℂℙ²; ℤ/2ℤ)`). We prove `(3 : ZMod 2) = 1`, `∀ a₀ a₁ : ZMod 2,
  ¬(a₀ + a₁ = 1 ∧ a₀ * a₁ = 1)`, that `1 + x + x^2` admits no factorization `(1 + mk (C a₀) * x) *
  (1 + mk (C a₁) * x)` in `CP2Mod2`, and that `1 + X + X^2` is irreducible in `(ZMod 2)[X]`.

What is not stated: Thurston's theorem on codimension-one foliations, Adams' vector-field theorem
on spheres, or the formal construction of singular cohomology / Stiefel–Whitney classes of smooth
manifolds in Mathlib (in particular, `H¹(ℂℙ²; ℤ/2ℤ) = 0` is used as context for `w₁(Eᵢ) = 0`).

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_278349

/-- The even-degree mod-2 cohomology ring `H^{2*}(ℂℙ²; ℤ/2ℤ) ≅ (ℤ/2ℤ)[x]/(x³)`. -/
abbrev CP2Mod2 : Type := Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 3}

/-- The integral cohomology ring `H^*(S^n; ℤ) ≅ ℤ[u]/(u²)` for `n ≥ 1`. -/
abbrev SnInt : Type := Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2}

/-- Splitting symmetry, `(0, n)` existence, even-sphere Euler-characteristic obstruction, and the
`ℂℙ²` Stiefel–Whitney obstruction in `(ℤ/2ℤ)[x]/(x³)` (plus irreducibility of `1 + X + X²`). -/
theorem main : (∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V], IsCompl (⊥ : Submodule ℝ V) ⊤ ∧ (∀ E F : Submodule ℝ V, IsCompl E F → IsCompl F E ∧ Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ V)) ∧ (∀ (n : ℕ), ((1 : ℤ) + (-1 : ℤ) ^ n = 0 ↔ Odd n) ∧ (Even n → (1 : ℤ) + (-1 : ℤ) ^ n = 2 ∧ ∀ e₀ e₁ : SnInt, (e₀ = 0 ∨ e₁ = 0) → e₀ * e₁ ≠ ((1 : ℤ) + (-1 : ℤ) ^ n) • Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2}) Polynomial.X)) ∧ ((3 : ZMod 2) = 1 ∧ (∀ a₀ a₁ : ZMod 2, ¬ (a₀ + a₁ = 1 ∧ a₀ * a₁ = 1)) ∧ (let mk : Polynomial (ZMod 2) →+* CP2Mod2 := Ideal.Quotient.mk _; let x : CP2Mod2 := mk Polynomial.X; ∀ a₀ a₁ : ZMod 2, (1 + mk (Polynomial.C a₀) * x) * (1 + mk (Polynomial.C a₁) * x) ≠ 1 + x + x ^ 2) ∧ Irreducible (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial (ZMod 2))) := by sorry

end OMA.S_mo_278349
