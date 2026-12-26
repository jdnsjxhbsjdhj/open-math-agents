import Mathlib

/-!
# Transversality with R-invariant time-dependent contact-type almost complex structures

Source: https://mathoverflow.net/questions/161243

The post asks for the argument giving transversality in non-equivariant contact homology, where the
almost complex structures J_t on the symplectization R x Q are R-invariant and of contact type, so
that a variation of J_t only acts on the contact planes xi and only depends on (t, q) in S^1 x Q.
The statement `main` proves the two steps of the standard argument that are special to this setting.

1. Pointwise step.  Let J be a compatible complex structure on the Euclidean space xi.  A tangent
   vector to the compatible structures is a symmetric Y anticommuting with J, extended by zero to
   R^2 + xi (the first summand being spanned by the R-direction and the Reeb direction).  Applied to a
   vector w with nonzero xi-component these variations give exactly the summand xi, and applied to a
   vector with zero xi-component (a trivial cylinder direction) they give zero.  So the variation
   alone never covers the R^2 summand.
2. Global step.  Let f be the projection to Q of a map from the cylinder R x S^1 which is asymptotic
   to two loops, v the xi-component of its t-derivative and eta the xi-component of a cokernel
   element.  Suppose that at z0 = (s0,t0) both v and eta are nonzero and that f(s,t0) = f(z0) only for
   s = s0, also in the limit s to plus or minus infinity.  Then there are a variation Y0 and a
   neighbourhood of (t0, f(z0)) in S^1 x Q such that every cut-off chi supported there gives an
   R-invariant time-dependent variation chi Y0 pairing positively with eta.  Hence eta is not
   orthogonal to the image of the universal linearized operator.

Scope.  The bundle xi is taken trivial with constant J, which is what one has near f(z0).  Existence of
a point z0 as in step 2, unique continuation, the treatment of the R^2 summand of the cokernel, Fredholm
theory and compactness are not formalized.
-/

namespace OMA.S_mo_161243

open Filter Topology
open scoped RealInnerProductSpace

section Linear

variable {ξ : Type} [NormedAddCommGroup ξ] [InnerProductSpace ℝ ξ]

/-- `J` is an orthogonal complex structure. -/
def IsCompatible (J : ξ →L[ℝ] ξ) : Prop :=
  (∀ x, J (J x) = -x) ∧ ∀ x y, ⟪J x, J y⟫ = ⟪x, y⟫

/-- Tangent vectors at `J` to the space of compatible complex structures. -/
def IsVariation (J Y : ξ →L[ℝ] ξ) : Prop :=
  (∀ x, Y (J x) = -J (Y x)) ∧ ∀ x y, ⟪Y x, y⟫ = ⟪x, Y y⟫

/-- The contact-type extension of a variation: zero on the R-direction and on the Reeb direction. -/
def extend (Y : ξ →L[ℝ] ξ) (w : ℝ × ℝ × ξ) : ℝ × ℝ × ξ := (0, 0, Y w.2.2)

end Linear

theorem main :
    (∀ (ξ : Type) [NormedAddCommGroup ξ] [InnerProductSpace ℝ ξ] (J : ξ →L[ℝ] ξ),
      IsCompatible J → ∀ w : ℝ × ℝ × ξ,
        (w.2.2 ≠ 0 → {u | ∃ Y, IsVariation J Y ∧ extend Y w = u} = {u | u.1 = 0 ∧ u.2.1 = 0}) ∧
        (w.2.2 = 0 → {u | ∃ Y, IsVariation J Y ∧ extend Y w = u} = {0})) ∧
    (∀ (ξ Q : Type) [NormedAddCommGroup ξ] [InnerProductSpace ℝ ξ] [MetricSpace Q]
      (J : ξ →L[ℝ] ξ) (f : ℝ × UnitAddCircle → Q) (γp γm : UnitAddCircle → Q)
      (v η : ℝ × UnitAddCircle → ξ) (s₀ : ℝ) (t₀ : UnitAddCircle),
      IsCompatible J → Continuous f → Continuous v → Continuous η → Continuous γp → Continuous γm →
      TendstoUniformly (fun s t => f (s, t)) γp atTop →
      TendstoUniformly (fun s t => f (s, t)) γm atBot →
      v (s₀, t₀) ≠ 0 → η (s₀, t₀) ≠ 0 →
      (∀ s, s ≠ s₀ → f (s, t₀) ≠ f (s₀, t₀)) → γp t₀ ≠ f (s₀, t₀) → γm t₀ ≠ f (s₀, t₀) →
      ∃ (Y₀ : ξ →L[ℝ] ξ) (N : Set (UnitAddCircle × Q)),
        IsVariation J Y₀ ∧ N ∈ 𝓝 (t₀, f (s₀, t₀)) ∧
        (∃ χ : UnitAddCircle × Q → ℝ, Continuous χ ∧ (∀ q, 0 ≤ χ q) ∧
          Function.support χ ⊆ N ∧ 0 < χ (t₀, f (s₀, t₀))) ∧
        ∀ χ : UnitAddCircle × Q → ℝ, Continuous χ → (∀ q, 0 ≤ χ q) →
          Function.support χ ⊆ N → 0 < χ (t₀, f (s₀, t₀)) →
          0 < ∫ z : ℝ × UnitAddCircle, ⟪η z, (χ (z.2, f z) • Y₀) (v z)⟫) := by
  sorry

end OMA.S_mo_161243
