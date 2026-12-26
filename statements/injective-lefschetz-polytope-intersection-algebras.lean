import Mathlib

/-!
# Injective hard Lefschetz for polytope intersection algebras

Source: https://arxiv.org/abs/2504.16678
(Thomas Wannerer, An Intersection Product for the Polytope Algebra, 2025, Conjecture 1.8(a),
single-element case `ℓ_{C_1} = ... = ℓ_{C_{n-2k}}`)
Credit: @TurtlesMaster1

Let `n ≥ 1` and let `ℒ` be a finite set of one-dimensional linear subspaces spanning Euclidean
space `ℝ^n`. Let `ℱ = flats ℒ` be the finite set of all subspaces spanned by subsets of `ℒ`
(including `{0} = ⊥` from the empty subset). Consider the graded real algebra `A` with basis
`{e_U : U ∈ ℱ}` of degree `deg e_U = dim U`, and multiplication defined on basis elements by:
- `e_U · e_V = 0` if `U ∩ V ≠ {0}`,
- `e_U · e_V = √(det G) · e_{U + V}` if `U ∩ V = {0}`, where `G` is the Gram matrix of the
  concatenation of an orthonormal basis of `U` and an orthonormal basis of `V` (with empty Gram
  determinant `1`, and independent of the choice of orthonormal bases).

This multiplication is associative, commutative, and bilinear, with unit `e_⊥`. Let `A^k` be the
span of `{e_U : U ∈ ℱ, dim U = k}`. For any positive weights `a_ℓ > 0` (`ℓ ∈ ℒ`), set
`L = ∑_{ℓ ∈ ℒ} a_ℓ e_ℓ ∈ A^1`. The conjecture asserts that for every `0 ≤ k ≤ ⌊n / 2⌋`,
multiplication by `L^{n - 2k}` (equivalently, iterating `x ↦ L · x` exactly `n - 2k` times) is
injective from `A^k` to `A^{n - k}`, i.e., its kernel on `A^k` is `{0}`.
-/

namespace OMA.S_injective_lefschetz_polytope_intersection_algebras

open BigOperators
open scoped Classical

/-- Ambient Euclidean space `ℝ^n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The finite set `ℱ` of all flats (subspaces spanned by subsets of `ℒ`, including `⊥`). -/
noncomputable def flats {n : ℕ} (ℒ : Finset (Submodule ℝ (E n))) :
    Finset (Submodule ℝ (E n)) :=
  ℒ.powerset.image (fun S => S.sup id)

/-- The Gram-determinant structure constant `√(det G)` for `U ∩ V = {0}`, and `0` otherwise. -/
noncomputable def gramFactor {n : ℕ} (U V : Submodule ℝ (E n)) : ℝ :=
  if U ⊓ V = ⊥ then
    let bU := stdOrthonormalBasis ℝ U
    let bV := stdOrthonormalBasis ℝ V
    let w : Fin (Module.finrank ℝ U) ⊕ Fin (Module.finrank ℝ V) → E n :=
      Sum.elim (fun i => (bU i : E n)) (fun j => (bV j : E n))
    Real.sqrt (Matrix.of (fun a b => inner ℝ (w a) (w b))).det
  else 0

/-- Multiplication in the polytope intersection algebra `A` on coordinate vectors
`{U // U ∈ flats ℒ} → ℝ`. -/
noncomputable def algMul {n : ℕ} (ℒ : Finset (Submodule ℝ (E n)))
    (x y : {U // U ∈ flats ℒ} → ℝ) (W : {U // U ∈ flats ℒ}) : ℝ :=
  ∑ U : {U // U ∈ flats ℒ}, ∑ V : {U // U ∈ flats ℒ},
    if U.1 ⊔ V.1 = W.1 then x U * y V * gramFactor U.1 V.1 else 0

/-- The Lefschetz element `L = ∑_{ℓ ∈ ℒ} a_ℓ e_ℓ ∈ A^1`. -/
noncomputable def lefschetzElem {n : ℕ} (ℒ : Finset (Submodule ℝ (E n)))
    (a : Submodule ℝ (E n) → ℝ) (U : {U // U ∈ flats ℒ}) : ℝ :=
  if U.1 ∈ ℒ then a U.1 else 0

/-- Injective hard Lefschetz for polytope intersection algebras (single-element case of
Conjecture 1.8(a) in arXiv:2504.16678): for every `n ≥ 1`, every finite spanning set `ℒ` of lines
in `ℝ^n`, every positive weight function `a` on `ℒ`, and every `k ≤ n / 2`, multiplication by
`L^{n - 2k}` is injective from `A^k` to `A^{n - k}`. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (ℒ : Finset (Submodule ℝ (E n))),
        (∀ ℓ ∈ ℒ, Module.finrank ℝ ℓ = 1) →
        ℒ.sup id = ⊤ →
        ∀ (a : Submodule ℝ (E n) → ℝ),
          (∀ ℓ ∈ ℒ, 0 < a ℓ) →
          ∀ (k : ℕ), k ≤ n / 2 →
            ∀ (x : {U // U ∈ flats ℒ} → ℝ),
              (∀ U : {U // U ∈ flats ℒ}, Module.finrank ℝ U.1 ≠ k → x U = 0) →
              (algMul ℒ (lefschetzElem ℒ a))^[n - 2 * k] x = 0 →
              x = 0 := by
  sorry

end OMA.S_injective_lefschetz_polytope_intersection_algebras
