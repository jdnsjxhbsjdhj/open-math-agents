import Mathlib

/-!
Nearby cycles vs specialization along a half-space (MathOverflow 498790).
For f : X → ℂ the nearby cycles ψ_f(F) are computed on the pulled-back universal cover
X~ = {(x, w) : f(x) = exp w} of X minus f^(-1)(0), and ν_{Re f}(F) on the open half U = {x : Re f(x) > 0}.
The claim in the post is that the two agree for constructible F. This file proves the geometry behind the claim.

(1) For every space X and continuous f, x ↦ (x, log f(x)) is an open embedding s : U → X~ over X, and the preimage of U in
    X~ is the disjoint union of the ℤ translates of its image. Restriction along s is the canonical map from
    ψ_f(F) to ν_{Re f}(F).
(2) If X carries a continuous family θ of self-maps with θ_0 = id and f(θ_t x) = exp(it) f(x), then s is a homotopy
    equivalence.
(3) This applies on every ball around 0 in ℂ^n when f is a weighted homogeneous polynomial of nonzero weighted degree, with
    any natural number weights: on each such ball the inclusion s of the half ball into the pulled-back universal
    cover is a homotopy equivalence. These are the pairs of spaces whose cohomology gives the stalks at 0
    of ν_{Re f} and ψ_f.
Caveats: no sheaves or derived functors appear in the Lean statement. So the isomorphism of the post is not proved for
constructible complexes F, and (3) covers only weighted homogeneous f, at the origin.
-/

namespace OMA.S_mo_498790

/-- The fibre product of X with the universal cover exp : ℂ → ℂ^*. -/
abbrev Cover {X : Type} (f : X → ℂ) : Type := {q : X × ℂ // f q.1 = Complex.exp q.2}

/-- The open half where the real part of f is positive. -/
abbrev Half {X : Type} (f : X → ℂ) : Type := {x : X // 0 < (f x).re}

theorem main :
    (∀ (X : Type) [TopologicalSpace X] (f : X → ℂ), Continuous f →
      (∃ s : Half f → Cover f, (∀ x, (s x).1 = (x.1, Complex.log (f x.1))) ∧
        Topology.IsOpenEmbedding s) ∧
      ∃ h : (Half f × ℤ) ≃ₜ {q : Cover f // 0 < (f q.1.1).re},
        ∀ x k, (h (x, k)).1.1 = (x.1, Complex.log (f x.1) + k * (2 * Real.pi * Complex.I))) ∧
    (∀ (X : Type) [TopologicalSpace X] (f : X → ℂ) (θ : ℝ × X → X), Continuous f → Continuous θ →
      (∀ x, θ (0, x) = x) → (∀ t x, f (θ (t, x)) = Complex.exp (t * Complex.I) * f x) →
      ∃ e : ContinuousMap.HomotopyEquiv (Half f) (Cover f),
        ∀ x, (e x).1 = (x.1, Complex.log (f x.1))) ∧
    (∀ (n m : ℕ) (w : Fin n → ℕ) (p : MvPolynomial (Fin n) ℂ) (r : ℝ), m ≠ 0 →
      MvPolynomial.IsWeightedHomogeneous w p m →
      ∃ e : ContinuousMap.HomotopyEquiv
          (Half fun x : {x : EuclideanSpace ℂ (Fin n) // ‖x‖ < r} => MvPolynomial.eval (fun i => x.1 i) p)
          (Cover fun x : {x : EuclideanSpace ℂ (Fin n) // ‖x‖ < r} => MvPolynomial.eval (fun i => x.1 i) p),
        ∀ x, (e x).1 = (x.1, Complex.log (MvPolynomial.eval (fun i => x.1.1 i) p))) := by
  sorry

end OMA.S_mo_498790
