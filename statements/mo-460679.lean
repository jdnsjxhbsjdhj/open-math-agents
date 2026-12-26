import Mathlib

/-!
# Complex Lagrangians and hyperholomorphic branes under the T-duality of flat hyperkähler spaces

Source: https://mathoverflow.net/questions/460679

The post asks whether the algebraic Fukaya category of a hyperkähler `X`, with objects the
Lagrangians of the holomorphic symplectic form `Ω₁ = ω₂ + i ω₃`, should have a mirror, and suggests
that the mirror should consist of BBB branes, that is of objects that are holomorphic for the whole
twistor sphere of complex structures of the mirror.

This file proves the statement for the linear model of mirror symmetry by T-duality. Let `B` be a
euclidean space with an orthogonal complex structure `I₀`. The space `B × B` (base times fibre, the
universal cover of a hyperkähler torus with a holomorphic Lagrangian fibration over `B`) has the
hyperkähler structure
`I (b, f) = (I₀ b, - I₀ f)`, `J (b, f) = (- f, b)`, `K = I J`.
The mirror replaces the fibre by its dual, which is identified with `B` by the metric, and has the
same linear hyperkähler structure.

A linear brane is a subspace `L` of `B × B`. By fibrewise T-duality (the linear case of the
Fourier-Mukai or SYZ transform) its mirror is a line bundle with connection on the subspace
`dualSupport L`: the projection of `L` to the base times the annihilator of `L ∩ fibre`. If `(b, f)`
and `(b', f')` lie in `L`, the curvature of the connection on `(b, g)` and `(b', g')` is
`⟪f, g'⟫ - ⟪f', g⟫`.

The theorem: the curvature exists and is unique for each `L`, and `L` is a Lagrangian subspace for
`ω_J + i ω_K` (a BAA brane, an object of the algebraic Fukaya category) if and only if the mirror
brane is hyperholomorphic (a BBB brane): for every point `x I + y J + z K` of the twistor sphere the
support is a complex subspace and the curvature is of type `(1,1)`.
-/

namespace OMA.S_mo_460679

open Module

variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- The metric on `B × B`. -/
noncomputable def metric (u v : B × B) : ℝ := inner ℝ u.1 v.1 + inner ℝ u.2 v.2

/-- The complex structure `I`. -/
noncomputable def cI (I₀ : B →ₗ[ℝ] B) : (B × B) →ₗ[ℝ] B × B :=
  (I₀ ∘ₗ LinearMap.fst ℝ B B).prod (-(I₀ ∘ₗ LinearMap.snd ℝ B B))

/-- The complex structure `J`. -/
noncomputable def cJ : (B × B) →ₗ[ℝ] B × B := (-LinearMap.snd ℝ B B).prod (LinearMap.fst ℝ B B)

/-- The complex structure `K = I J`. -/
noncomputable def cK (I₀ : B →ₗ[ℝ] B) : (B × B) →ₗ[ℝ] B × B := cI I₀ ∘ₗ cJ

/-- The complex structures parametrized by the twistor sphere. -/
noncomputable def twistor (I₀ : B →ₗ[ℝ] B) (x y z : ℝ) : (B × B) →ₗ[ℝ] B × B := x • cI I₀ + y • cJ + z • cK I₀

/-- `L` is a Lagrangian subspace for the holomorphic symplectic form `ω_J + i ω_K`. -/
def IsComplexLagrangian (I₀ : B →ₗ[ℝ] B) (L : Submodule ℝ (B × B)) : Prop :=
  (∀ u ∈ L, ∀ v ∈ L, metric (cJ u) v = 0 ∧ metric (cK I₀ u) v = 0) ∧
    2 * finrank ℝ L = finrank ℝ (B × B)

/-- The support of the mirror brane. -/
noncomputable def dualSupport (L : Submodule ℝ (B × B)) : Submodule ℝ (B × B) :=
  (L.map (LinearMap.fst ℝ B B)).prod (L.comap (LinearMap.inr ℝ B B))ᗮ

/-- `F` is the curvature of the mirror brane. -/
def IsDualCurvature (L : Submodule ℝ (B × B))
    (F : dualSupport L →ₗ[ℝ] dualSupport L →ₗ[ℝ] ℝ) : Prop :=
  ∀ (u v : dualSupport L) (f f' : B), (u.1.1, f) ∈ L → (v.1.1, f') ∈ L →
    F u v = inner ℝ f v.1.2 - inner ℝ f' u.1.2

/-- The brane with support `W` and curvature `F` is holomorphic for all complex structures of the
twistor sphere: `W` is a complex subspace and `F` is of type `(1,1)`. -/
def IsHyperholomorphic (I₀ : B →ₗ[ℝ] B) (W : Submodule ℝ (B × B)) (F : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : Prop :=
  ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
    ∃ h : ∀ u ∈ W, twistor I₀ x y z u ∈ W,
      ∀ u v : W, F ⟨twistor I₀ x y z u, h u u.2⟩ ⟨twistor I₀ x y z v, h v v.2⟩ = F u v

/-- See the header of the file. -/
theorem main :
    ∀ (B : Type) [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    (I₀ : B →ₗ[ℝ] B), (∀ x, I₀ (I₀ x) = -x) →
    (∀ x y, inner ℝ (I₀ x) (I₀ y) = (inner ℝ x y : ℝ)) →
    -- the twistor sphere consists of orthogonal complex structures
    (∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 → ∀ u v : B × B,
      twistor I₀ x y z (twistor I₀ x y z u) = -u ∧
      metric (twistor I₀ x y z u) (twistor I₀ x y z v) = metric u v) ∧
    ∀ L : Submodule ℝ (B × B),
      (∃! F, IsDualCurvature L F) ∧
      ∀ F, IsDualCurvature L F →
        (IsComplexLagrangian I₀ L ↔ IsHyperholomorphic I₀ (dualSupport L) F) := by
  sorry

end OMA.S_mo_460679
