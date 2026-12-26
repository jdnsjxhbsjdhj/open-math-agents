import Mathlib

/-!
# The two actions of the complex gauge group on the determinant line

Source: https://mathoverflow.net/questions/322442

The complex gauge group acts in two ways: on the determinant line bundle over the space of unitary connections (an element of the line at A moves to an element of the line at g A, with the
metric h fixed), and on the metrics h (with A and the element fixed). The post asks why the effect on the norm should be the same a priori, without the moment map computation.

Reason: g is an isometric isomorphism from the complex (D, g^* h) to the complex (g D g^(-1), h). Every ingredient of the Quillen (Ray-Singer) norm is transported by it: the adjoint, harmonic
representatives, Gram determinants, and the full spectrum of the Laplacian with multiplicities, hence any regularised determinant.

Set-up. E0, E1 are complex vector spaces of any dimension (sections of E and E-valued (0,1)-forms), h0, h1 are the L^2 metrics, D : E0 -> E1 is the operator, and D' is its formal adjoint. An element of
det(ker D)^(-1) ⊗ det(coker D) is given by a basis e of ker D and representatives f of a basis of coker D. Its Quillen norm squared is
det Gram(f harmonic) / det Gram(e) times Z(spectrum), where Z is an arbitrary function of the multiplicities of the eigenvalues of D' D, for instance exp(-zeta'(0)) with any sign convention.

1. The norm is well defined. 2. The norm of (e, f) for (D, g^* h) equals the norm of (g e, g f) for (g D g^(-1), h). 3. In particular unitary gauge transformations preserve the norm.

4. In finite dimension with D invertible, where the norm of the canonical section is det(D' D), the change of the metric with D fixed multiplies the norm by
|det g1|^2 / |det g0|^2. This factor does not depend on D: it is the finite dimensional anomaly. In infinite dimension the determinants have to be regularised, and
the formula of Bismut, Gillet and Soule computes the factor. That computation is about its value only, not about the equality of the two actions, which is part 2.
-/

open Matrix ComplexConjugate

namespace OMA.S_mo_322442

/-- A Hermitian metric (positive definite, not necessarily complete). -/
structure HMetric (E : Type) [AddCommGroup E] [Module ℂ E] where
  /-- the form, conjugate linear in the first variable -/
  form : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ
  symm : ∀ x y, conj (form x y) = form y x
  pos : ∀ x, x ≠ 0 → 0 < (form x x).re

/-- The metric g^* h. -/
def HMetric.pull {E : Type} [AddCommGroup E] [Module ℂ E] (h : HMetric E) (g : E ≃ₗ[ℂ] E) : HMetric E where
  form := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y => h.form (g x) (g y)) (by simp) (by simp) (by simp) (by simp)
  symm x y := h.symm _ _
  pos x hx := h.pos _ (by simpa using hx)

/-- The Gram matrix. -/
def gramMx {E : Type} [AddCommGroup E] [Module ℂ E] (h : HMetric E) {ι : Type} (e : ι → E) : Matrix ι ι ℂ := Matrix.of fun i j => h.form (e i) (e j)

variable {E0 E1 : Type} [AddCommGroup E0] [Module ℂ E0] [AddCommGroup E1] [Module ℂ E1]

/-- D' is the formal adjoint of D. -/
def IsAdj (h0 : HMetric E0) (h1 : HMetric E1) (D : E0 →ₗ[ℂ] E1) (D' : E1 →ₗ[ℂ] E0) : Prop :=
  ∀ x y, h1.form (D x) y = h0.form x (D' y)

/-- e is a basis of ker D and f represents a basis of coker D. -/
def IsElt (D : E0 →ₗ[ℂ] E1) {p q : ℕ} (e : Fin p → E0) (f : Fin q → E1) : Prop :=
  (LinearIndependent ℂ e ∧ Submodule.span ℂ (Set.range e) = LinearMap.ker D) ∧
    LinearIndependent ℂ (fun j => (LinearMap.range D).mkQ (f j)) ∧ Submodule.span ℂ (Set.range f) ⊔ LinearMap.range D = ⊤

/-- v is the square of the Quillen norm of the element given by e and f. -/
def IsNorm (Z : (ℂ → ℕ) → ℝ) (h0 : HMetric E0) (h1 : HMetric E1) (D : E0 →ₗ[ℂ] E1) {p q : ℕ} (e : Fin p → E0) (f : Fin q → E1) (v : ℝ) : Prop :=
  ∃ (D' : E1 →ₗ[ℂ] E0) (f' : Fin q → E1), IsAdj h0 h1 D D' ∧ (∀ j, D' (f' j) = 0 ∧ f j - f' j ∈ LinearMap.range D) ∧
    v = (gramMx h1 f').det.re / (gramMx h0 e).det.re * Z fun μ => Module.finrank ℂ (Module.End.eigenspace (D' ∘ₗ D) μ)

/-- The action of g = (g0, g1) on operators. -/
def act (g0 : E0 ≃ₗ[ℂ] E0) (g1 : E1 ≃ₗ[ℂ] E1) (D : E0 →ₗ[ℂ] E1) : E0 →ₗ[ℂ] E1 := g1.toLinearMap ∘ₗ D ∘ₗ g0.symm.toLinearMap

theorem main :
    (∀ (E0 E1 : Type) [AddCommGroup E0] [Module ℂ E0] [AddCommGroup E1] [Module ℂ E1] (Z : (ℂ → ℕ) → ℝ) (h0 : HMetric E0) (h1 : HMetric E1)
      (D : E0 →ₗ[ℂ] E1) (p q : ℕ) (e : Fin p → E0) (f : Fin q → E1),
      (∀ v w, IsNorm Z h0 h1 D e f v → IsNorm Z h0 h1 D e f w → v = w) ∧
      ∀ (g0 : E0 ≃ₗ[ℂ] E0) (g1 : E1 ≃ₗ[ℂ] E1),
        (IsElt D e f ↔ IsElt (act g0 g1 D) (g0 ∘ e) (g1 ∘ f)) ∧
        (∀ v, IsNorm Z (h0.pull g0) (h1.pull g1) D e f v ↔ IsNorm Z h0 h1 (act g0 g1 D) (g0 ∘ e) (g1 ∘ f) v) ∧
        ((∀ x y, h0.form (g0 x) (g0 y) = h0.form x y) → (∀ x y, h1.form (g1 x) (g1 y) = h1.form x y) →
          ∀ v, IsNorm Z h0 h1 D e f v ↔ IsNorm Z h0 h1 (act g0 g1 D) (g0 ∘ e) (g1 ∘ f) v)) ∧
    ∀ (E0 E1 : Type) [AddCommGroup E0] [Module ℂ E0] [Module.Finite ℂ E0] [AddCommGroup E1] [Module ℂ E1] (h0 : HMetric E0) (h1 : HMetric E1)
      (D : E0 ≃ₗ[ℂ] E1) (g0 : E0 ≃ₗ[ℂ] E0) (g1 : E1 ≃ₗ[ℂ] E1) (D' D'' : E1 →ₗ[ℂ] E0),
      IsAdj h0 h1 D.toLinearMap D' → IsAdj (h0.pull g0) (h1.pull g1) D.toLinearMap D'' →
      LinearMap.det (D'' ∘ₗ D.toLinearMap) = (‖LinearMap.det g1.toLinearMap‖ ^ 2 / ‖LinearMap.det g0.toLinearMap‖ ^ 2 : ℝ) * LinearMap.det (D' ∘ₗ D.toLinearMap) := by
  sorry

end OMA.S_mo_322442
