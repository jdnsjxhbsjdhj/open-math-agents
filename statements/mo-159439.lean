import Mathlib

/-!
# Null-Homologous Surfaces, Normal-Surface Equations, and Double-Curve Smoothing

Source: https://mathoverflow.net/q/159439 (question body and comments C0, C3).

The question asks how to explicitly construct a bounding 3-manifold for a
null-homologous surface in a triangulated ambient manifold; the comments
discuss normal surface matching equations (C0) and Kneser's elimination of
double-curve singularities (C3).

We formalize the three concrete mathematical building blocks behind these
ideas:
1. Null-homologous bounding quotient (chain complex `C₃ →[∂₃] C₂ →[∂₂] C₁`):
   if `∂₂ ∘ₗ ∂₃ = 0`, then `range ∂₃ ≤ ker ∂₂`, and the quotient homology
   `(ker ∂₂) ⧸ ((range ∂₃).comap (ker ∂₂).subtype)` is trivial (subsingleton)
   iff every 2-cycle `z ∈ ker ∂₂` is a boundary `z ∈ range ∂₃`.
2. Normal-surface matching & quadrilateral cone laws: for any finite linear
   homogeneous system of matching equations `A *ᵥ x = 0` (`A : Matrix (Fin m) (Fin n) ℤ`)
   together with pairwise quadrilateral incompatibility constraints `Q : Finset (Fin n × Fin n)`
   (`∀ (i, j) ∈ Q, x i * x j = 0`), the admissible solution set is a cone closed
   under nonnegative integer scaling `c • x` (`c : ℕ`), and the vertex-link
   solution `(t, 0)` (all quad coordinates zero) trivially satisfies all quad
   constraints and preserves any balanced triangle-matching equations
   (`∀ r, ∑_{j : Fin k} A r (inl j) = 0`).
3. Kneser's local singularity elimination (smoothing a transverse double curve
   `x * y = 0` to `x * y = ε` for `ε > 0`): on `{(x, y) ∈ ℝ² | x * y = ε}`, the
   gradient `(y, x)` never vanishes (so the smoothed surface is everywhere
   regular), while at `ε = 0` the singular point `(0, 0)` satisfies both
   `x * y = 0` and `(y, x) = (0, 0)`.

Not stated: algorithmic triangulated 3-manifold normal-surface enumeration
and global embedded Kneser surgery in 4-manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_159439

universe u v w z

/-- Normal-surface compatibility cone: `x ≥ 0`, `A *ᵥ x = 0`, and quad exclusion. -/
def IsNormalSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (Q : List (Fin n × Fin n))
    (x : Fin n → ℤ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ A.mulVec x = 0 ∧ ∀ p ∈ Q, x p.1 * x p.2 = 0

theorem main : (∀ (R : Type u) (C3 : Type v) (C2 : Type w) (C1 : Type z) [CommRing R] [AddCommGroup C3] [Module R C3] [AddCommGroup C2] [Module R C2] [AddCommGroup C1] [Module R C1] (d3 : C3 →ₗ[R] C2) (d2 : C2 →ₗ[R] C1), d2.comp d3 = 0 → LinearMap.range d3 ≤ LinearMap.ker d2 ∧ (Subsingleton ((LinearMap.ker d2) ⧸ ((LinearMap.range d3).comap (LinearMap.ker d2).subtype)) ↔ ∀ z ∈ LinearMap.ker d2, z ∈ LinearMap.range d3)) ∧ (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (Q : List (Fin n × Fin n)) (x : Fin n → ℤ) (c : ℕ), IsNormalSol A Q x → IsNormalSol A Q (fun j => (c : ℤ) * x j)) ∧ (∀ (m nt nq : ℕ) (A : Matrix (Fin m) (Fin nt ⊕ Fin nq) ℤ), (∀ r : Fin m, (∑ j : Fin nt, A r (Sum.inl j)) = 0) → A.mulVec (Sum.elim (fun _ => (1 : ℤ)) (fun _ => (0 : ℤ))) = 0) ∧ (∀ (ε x y : ℝ), (0 < ε → x * y = ε → (y, x) ≠ (0, 0)) ∧ (0 * 0 = (0 : ℝ) ∧ ((0 : ℝ), (0 : ℝ)) = (0, 0))) := by sorry

end OMA.S_mo_159439
