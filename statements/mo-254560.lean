import Mathlib

/-!
# Infinite-dimensional transversality and the universal moduli space

Source: https://mathoverflow.net/questions/254560

The post asks, about Proposition 3.2.1 of McDuff-Salamon, (1) for the precise statement of the
infinite-dimensional transversality theorem behind the claim that the universal moduli space is a
Banach submanifold, and (2) for the derivation of the vertical differential
D F(u,J)(xi,Y) = D_u xi + (1/2) Y(u) du j.  The statement `main` proves both in local form.

1. Let X, Z, Y be real Banach spaces (chart models for maps, almost complex structures, and the fibre
   of the bundle), F a C^n map (n at least 1) on an open subset of X x Z, and p a zero of F.  Assume
   that the X-derivative of F at p is Fredholm and that the full derivative at p is onto.  Then a C^n
   diffeomorphism from a neighbourhood of p to an open subset of Y x ker dF(p) has first component F,
   so it straightens the zero set to the slice 0 x ker dF(p).  No splitting hypothesis is needed.
   Moreover the projection from ker dF(p) to Z has the same kernel and cokernel, up to isomorphism, as
   the X-derivative; this is the input for the Sard-Smale step.
2. For maps u, xi between normed spaces, and fields J, Y of endomorphisms, the derivative at t = 0 of
   dbar_(J + tY)(u + t xi) is D_u xi + (1/2) Y(u) du j, where D_u is the usual first-order operator in
   a chart.  If u is J-holomorphic and Y anticommutes with J, the Y-term is J-antilinear.

Scope.  The results are local, in charts and in a trivialization.  The Sobolev manifolds of maps, the
Fredholm property of D_u, the surjectivity proof through unique continuation, and the passage from
charts to a global section are not formalized.
-/

namespace OMA.S_mo_254560

/-- The nonlinear Cauchy-Riemann operator in a chart: (1/2)(du + J(u) du j), at the point `z`. -/
noncomputable def dbar {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (j : E →L[ℝ] E)
    (J : V → V →L[ℝ] V) (u : E → V) (z : E) : E →L[ℝ] V :=
  (1 / 2 : ℝ) • (fderiv ℝ u z + (J (u z)).comp ((fderiv ℝ u z).comp j))

/-- The linearization in the direction of maps, in a chart:
(1/2)(d xi + J(u) d xi j + (dJ(u) xi) du j). -/
noncomputable def linD {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (j : E →L[ℝ] E)
    (J : V → V →L[ℝ] V) (u ξ : E → V) (z : E) : E →L[ℝ] V :=
  (1 / 2 : ℝ) • (fderiv ℝ ξ z + (J (u z)).comp ((fderiv ℝ ξ z).comp j)
    + (fderiv ℝ J (u z) (ξ z)).comp ((fderiv ℝ u z).comp j))

/-- The partial derivative of `F` in the first variable. -/
noncomputable def derivX {X Z Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X × Z → Y) (p : X × Z) : X →L[ℝ] Y :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ X Z)

/-- The projection of the tangent space `ker dF(p)` to the parameter directions. -/
noncomputable def paramProj {X Z Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X × Z → Y) (p : X × Z) : (fderiv ℝ F p).ker →ₗ[ℝ] Z :=
  (LinearMap.snd ℝ X Z).comp (fderiv ℝ F p).ker.subtype

theorem main :
    (∀ (X Z Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (n : WithTop ℕ∞) (U : Set (X × Z)) (F : X × Z → Y) (p : X × Z),
      1 ≤ n → IsOpen U → ContDiffOn ℝ n F U → p ∈ U → F p = 0 →
      (derivX F p).IsFredholm → Function.Surjective (fderiv ℝ F p) →
      (∃ Φ : OpenPartialHomeomorph (X × Z) (Y × (fderiv ℝ F p).ker),
        p ∈ Φ.source ∧ Φ.source ⊆ U ∧ Φ p = 0 ∧
        ContDiffOn ℝ n Φ Φ.source ∧ ContDiffOn ℝ n Φ.symm Φ.target ∧
        (∀ q ∈ Φ.source, (Φ q).1 = F q)) ∧
      Nonempty ((LinearMap.ker (paramProj F p)) ≃ₗ[ℝ] (derivX F p).ker) ∧
      Nonempty ((Z ⧸ LinearMap.range (paramProj F p)) ≃ₗ[ℝ] (Y ⧸ (derivX F p).range))) ∧
    (∀ (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup V] [NormedSpace ℝ V] (j : E →L[ℝ] E)
      (J Y : V → V →L[ℝ] V) (u ξ : E → V) (z : E),
      DifferentiableAt ℝ u z → DifferentiableAt ℝ ξ z → DifferentiableAt ℝ J (u z) →
      ContinuousAt Y (u z) →
      HasDerivAt (fun t : ℝ => dbar j (fun v => J v + t • Y v) (fun w => u w + t • ξ w) z)
        (linD j J u ξ z + (1 / 2 : ℝ) • (Y (u z)).comp ((fderiv ℝ u z).comp j)) 0 ∧
      (j.comp j = -ContinuousLinearMap.id ℝ E →
        (J (u z)).comp (Y (u z)) = -(Y (u z)).comp (J (u z)) → dbar j J u z = 0 →
        (J (u z)).comp ((Y (u z)).comp ((fderiv ℝ u z).comp j))
          = -((Y (u z)).comp ((fderiv ℝ u z).comp j)).comp j)) := by
  sorry

end OMA.S_mo_254560
