import Mathlib

/-!
# Diagonal Lagrangian in Symplectic Products and Graphs of Symplectomorphisms

Source: https://mathoverflow.net/q/268678 (question body and comment C2).

The question discusses categorifying Lagrangian Floer homology `HF*(L1, L2)`
and highlights the example of the diagonal `Delta ⊆ M × M^-` in a symplectic
product, together with the degree behavior of the Floer composition product
compared to the intersection product (comment C2).

We formalize the exact linear-symplectic foundations of `M × M^-` and `Delta`,
plus the degree shift arithmetic of the product:
1. For any alternating nondegenerate bilinear form `ω` on a module `V` over a
   commutative ring `R`, the twisted product form `ω⁻((v1, v2), (w1, w2)) =
   ω(v1, w1) - ω(v2, w2)` on `V × V` is alternating and nondegenerate.
2. The diagonal `Δ = { (v, v) | v ∈ V }` is Lagrangian in `(V × V, ω⁻)`:
   isotropic (`ω⁻(u, v) = 0` for `u, v ∈ Δ`), maximally isotropic
   (`(∀ v ∈ Δ, ω⁻ u v = 0) → u ∈ Δ`), and for finite-dimensional spaces over a
   field has `finrank Δ = finrank V` (half of `finrank (V × V)`).
3. For any linear map `f : V →ₗ[R] V`, its graph `Γ_f = { (v, f v) }` is
   isotropic in `(V × V, ω⁻)` iff `f` preserves `ω`; if `f` is a linear
   equivalence preserving `ω`, then `Γ_f` is maximally isotropic.
4. The factor-swap involution `(v, w) ↦ (w, v)` reverses `ω⁻` and fixes `Δ`
   pointwise.
5. Shifted-degree product arithmetic: if `deg (a * b) = deg a + deg b - d` on
   `ℤ`, then the shifted degree `sdeg x = x - d` is strictly additive and `d`
   is the unique degree satisfying `deg (u * x) = deg x` for all `x`.

Not stated: Floer homology `HF*(L1, L2)`, Fukaya categories, and Hochschild
homology categorifications, which are not currently in Mathlib.

Credit: @yhay81
-/

namespace OMA.S_mo_268678

universe u v

/-- Twisted product bilinear form `ω ⊕ (-ω)` on `V × V` (linear model of `M × M⁻`). -/
def sympProdForm {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]
    (ω : V →ₗ[R] V →ₗ[R] R) : (V × V) →ₗ[R] (V × V) →ₗ[R] R :=
  LinearMap.mk₂ R (fun u w => ω u.1 w.1 - ω u.2 w.2)
    (fun u₁ u₂ w => by simp [map_add]; ring)
    (fun c u w => by simp [map_smul, smul_eq_mul]; ring)
    (fun u w₁ w₂ => by simp [map_add]; ring)
    (fun c u w => by simp [map_smul, smul_eq_mul]; ring)

/-- Diagonal submodule `Δ ⊆ V × V`. -/
def diagSubmodule (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V] [Module R V] :
    Submodule R (V × V) :=
  LinearMap.range (LinearMap.id.prod LinearMap.id : V →ₗ[R] V × V)

/-- Graph submodule `Γ_f = { (v, f v) } ⊆ V × V`. -/
def graphSubmodule {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]
    (f : V →ₗ[R] V) : Submodule R (V × V) :=
  LinearMap.range (LinearMap.id.prod f : V →ₗ[R] V × V)

theorem main : (∀ (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V] [Module R V] (ω : V →ₗ[R] V →ₗ[R] R), (∀ x : V, ω x x = 0) → (∀ x : V, (∀ y : V, ω x y = 0) → x = 0) → (∀ u : V × V, sympProdForm ω u u = 0) ∧ (∀ u : V × V, (∀ w : V × V, sympProdForm ω u w = 0) → u = 0) ∧ (∀ u ∈ diagSubmodule R V, ∀ w ∈ diagSubmodule R V, sympProdForm ω u w = 0) ∧ (∀ u : V × V, (∀ w ∈ diagSubmodule R V, sympProdForm ω u w = 0) → u ∈ diagSubmodule R V)) ∧ (∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V], 2 * Module.finrank K (diagSubmodule K V) = Module.finrank K (V × V)) ∧ (∀ (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V] [Module R V] (ω : V →ₗ[R] V →ₗ[R] R) (f : V →ₗ[R] V), (∀ u ∈ graphSubmodule f, ∀ w ∈ graphSubmodule f, sympProdForm ω u w = 0) ↔ (∀ x y : V, ω (f x) (f y) = ω x y)) ∧ (∀ (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V] [Module R V] (ω : V →ₗ[R] V →ₗ[R] R), (∀ x : V, (∀ y : V, ω x y = 0) → x = 0) → ∀ (e : V ≃ₗ[R] V), (∀ x y : V, ω (e x) (e y) = ω x y) → ∀ u : V × V, (∀ w ∈ graphSubmodule e.toLinearMap, sympProdForm ω u w = 0) → u ∈ graphSubmodule e.toLinearMap) ∧ (∀ (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V] [Module R V] (ω : V →ₗ[R] V →ₗ[R] R) (u w : V × V), sympProdForm ω u.swap w.swap = - sympProdForm ω u w ∧ (u ∈ diagSubmodule R V → u.swap = u)) ∧ (∀ (d : ℤ) (x y u : ℤ), (x + y - d) - d = (x - d) + (y - d) ∧ ((∀ z : ℤ, u + z - d = z) ↔ u = d)) := by sorry

end OMA.S_mo_268678
