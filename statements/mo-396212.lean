import Mathlib

/-!
# Unobstructed compact complex manifolds outside the three classes of the post

Source: https://mathoverflow.net/questions/396212

The post lists three classes of compact complex manifolds with unobstructed deformations
(`H²(X, T_X) = 0`, Calabi-Yau type, `∂∂̄`-manifolds with a holomorphic symplectic form), asks whether
there are others, and asks whether there is a manifold with `H²(X, T_X) = 0` on which the
`∂∂̄`-lemma fails.

Part 1 (Hopf surfaces, the second question). Let `X` be the quotient of `ℂ² \ {0}` by `p ↦ c p`,
`1 < |c|`.
* The exact sequence of the covering identifies `H²(X, T_X)` with the cokernel of `1 - c_*` on
  `H¹(ℂ² \ {0}, T)`, and `H¹(ℂ² \ {0}, O)` is the space of Laurent series
  `∑ a i j z ^ (-i-1) w ^ (-j-1)` converging for all `z, w ≠ 0`; on the coefficient of
  `z ^ (-i-1) w ^ (-j-1) ∂` the map `c_*` is multiplication by `c ^ (i + j + 3)`, or by its inverse
  for the opposite convention. Both versions of `1 - c_*` are bijective, so `H²(X, T_X) = 0`.
* For `ρ = log (|z|² + |w|²)` the real one-form `dρ`, hence also `∂ρ` and `∂̄ρ`, is invariant and
  descends to `X`. So `∂∂̄ρ` is a `d`-exact `(1,1)`-form on `X`. It is not `∂∂̄` of a function on `X`:
  there is no invariant `C²` function `u` on `ℂ² \ {0}` with the same complex Hessian as `ρ`. The
  complex Hessian is expressed by the Laplacians along all complex lines.

Part 2 (nilmanifolds, the first question). For a complex vector space `V` let `Free2 V` be the free
2-step nilpotent Lie algebra `V ⊕ Λ² V`. If `X = Γ \ N` is a compact quotient of the simply connected
group with this Lie algebra `L`, then the deformation theory of `X` is governed by the complex of
left invariant forms `Λ L̄* ⊗ L` (Sakane, Nakamura, Rollenske): `H¹(X, T_X)` is the space of linear
maps `ψ : L̄ → L` vanishing on brackets, and the Maurer-Cartan equation for `φ : L̄ → L` says that `φ`
preserves brackets. Here `L̄ = Free2 V'` with `V'` the conjugate of `V`; the statement holds for any
`V'`. Every class `ψ` is tangent to the family of solutions `t ψ + t² χ`, `t ∈ ℂ`, so the
deformations are unobstructed. If `dim V ≥ 2` there is an invariant holomorphic one-form `ω` with
`dω ≠ 0`, so the `∂∂̄`-lemma fails on `X`. The case `dim V = 2` is the Iwasawa manifold.
-/

namespace OMA.S_mo_396212

open scoped ExteriorAlgebra

/-! ### Hopf surfaces -/

/-- Convergent series `∑ a i j z ^ (-i-1) w ^ (-j-1)`, the elements of `H¹(ℂ² \ {0}, O)`. -/
def IsLocalClass (a : ℕ → ℕ → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → Summable fun p : ℕ × ℕ => ‖a p.1 p.2‖ * r ^ (p.1 + p.2)

/-- The Levi form of `u` at `p` in the direction `v` (up to the factor `4`): the Laplacian at `0` of
the restriction of `u` to the complex line `ζ ↦ p + ζ v`. These numbers determine `∂∂̄u` at `p`. -/
noncomputable def levi (u : ℂ × ℂ → ℂ) (p v : ℂ × ℂ) : ℂ :=
  Laplacian.laplacian (fun ζ : ℂ => u (p + ζ • v)) 0

/-- The function `log (|z|² + |w|²)`. -/
noncomputable def rho (p : ℂ × ℂ) : ℝ := Real.log (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)

/-! ### Free 2-step nilpotent Lie algebras -/

/-- The free 2-step nilpotent Lie algebra on `V`. -/
def Free2 (V : Type) [AddCommGroup V] [Module ℂ V] : Type := V × ⋀[ℂ]^2 V

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

instance : AddCommGroup (Free2 V) := inferInstanceAs (AddCommGroup (V × ⋀[ℂ]^2 V))

instance : Module ℂ (Free2 V) := inferInstanceAs (Module ℂ (V × ⋀[ℂ]^2 V))

/-- The bracket `[(v, a), (w, b)] = (0, v ∧ w)`. -/
noncomputable def Free2.br (x y : Free2 V) : Free2 V :=
  ((0 : V), exteriorPower.ιMulti ℂ 2 ![x.1, y.1])

/-- The Maurer-Cartan equation for a left invariant `(0,1)`-form with values in the holomorphic
tangent bundle. -/
def MaurerCartan (φ : Free2 V' →ₗ[ℂ] Free2 V) : Prop :=
  ∀ x y, φ (Free2.br x y) = Free2.br (φ x) (φ y)

/-- See the header of the file. -/
theorem main :
    (∀ c : ℂ, 1 < ‖c‖ →
      -- `H²(X, T_X) = 0`
      (∀ b, IsLocalClass b →
        (∃! a, IsLocalClass a ∧ ∀ i j, a i j - c ^ (i + j + 3) * a i j = b i j) ∧
        (∃! a, IsLocalClass a ∧ ∀ i j, a i j - (c ^ (i + j + 3))⁻¹ * a i j = b i j)) ∧
      -- the form `dρ` is invariant
      (∀ p : ℂ × ℂ, p ≠ 0 → ∀ v, fderiv ℝ rho (c • p) (c • v) = fderiv ℝ rho p v) ∧
      -- the `∂∂̄`-lemma fails
      ¬ ∃ u : ℂ × ℂ → ℂ, ContDiffOn ℝ 2 u {0}ᶜ ∧ (∀ p, p ≠ 0 → u (c • p) = u p) ∧
        ∀ p, p ≠ 0 → ∀ v, levi u p v = levi (fun q => (rho q : ℂ)) p v) ∧
    (∀ (V V' : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'],
      -- `Free2 V` is a 2-step nilpotent Lie algebra
      ((∀ x : Free2 V, Free2.br x x = 0) ∧ (∀ x y z : Free2 V, Free2.br (Free2.br x y) z = 0)) ∧
      -- unobstructedness
      (∀ ψ : Free2 V' →ₗ[ℂ] Free2 V, (∀ x y, ψ (Free2.br x y) = 0) →
        ∃ χ : Free2 V' →ₗ[ℂ] Free2 V, ∀ t : ℂ, MaurerCartan (t • ψ + t ^ 2 • χ)) ∧
      -- a holomorphic one-form which is not closed
      ((2 : Cardinal) ≤ Module.rank ℂ V →
        ∃ (ω : Free2 V →ₗ[ℂ] ℂ) (x y : Free2 V), ω (Free2.br x y) ≠ 0)) := by
  sorry

end OMA.S_mo_396212
