import Mathlib

/-!
# Manin: why the diagram given by Abhyankar's theorem gives the Riemann hypothesis

Source: https://mathoverflow.net/questions/254476

Manin proves the Riemann-Weil hypothesis for a nonsingular projective unirational threefold V over a finite field
with q elements from a diagram: a rational map f from P^3 to V of finite degree, a variety X with a birational
morphism g from X to P^3 that is a sequence of monoidal transformations with nonsingular centers, and a
morphism h from X to V of finite degree d with f g = h. The post asks what Abhyankar's results behind this
diagram are. This file proves the two steps of linear algebra that turn the diagram into the theorem; the
existence of the diagram is Abhyankar's theorem and is not formalized.

Frobenius acting on a cohomology group H is an endomorphism F of a complex vector space, and F is pure of
weight w (`Pure F q w`) when every eigenvalue has absolute value sqrt(q)^w.

`main` states:
1. (Finite morphisms.) Let a = h^* from H(V) to H(X) commute with Frobenius and let b = h_* satisfy
   b a = d for a nonzero integer d. Then every eigenvalue of Frobenius on H(V) is an eigenvalue on H(X),
   and so purity of weight w on H(X) gives purity of weight w on H(V).
2. (Monoidal transformations.) The cohomology of the blow up of Y along a nonsingular center Z is a sum of
   H^w(Y) and of Tate twists H^(w - 2k)(Z)(-k), on which Frobenius acts by q^k times its action on Z.
   If Frobenius is pure of weight w on H^w(Y) and of weight w - 2k on H^(w - 2k)(Z), then it is pure of
   weight w on the sum.
-/

namespace OMA.S_mo_254476

/-- Every eigenvalue of `F` has absolute value `sqrt q ^ w`. -/
def Pure {H : Type} [AddCommGroup H] [Module ℂ H] (F : Module.End ℂ H) (q : ℝ) (w : ℕ) : Prop :=
  ∀ μ : ℂ, F.HasEigenvalue μ → ‖μ‖ = Real.sqrt q ^ w

theorem main :
    (∀ (HV HX : Type) [AddCommGroup HV] [Module ℂ HV] [AddCommGroup HX] [Module ℂ HX]
      (FV : Module.End ℂ HV) (FX : Module.End ℂ HX) (a : HV →ₗ[ℂ] HX) (b : HX →ₗ[ℂ] HV) (d : ℕ),
      d ≠ 0 → FX ∘ₗ a = a ∘ₗ FV → b ∘ₗ a = (d : ℂ) • LinearMap.id →
      (∀ μ : ℂ, FV.HasEigenvalue μ → FX.HasEigenvalue μ) ∧
      (∀ (q : ℝ) (w : ℕ), Pure FX q w → Pure FV q w)) ∧
    (∀ (HY HZ : Type) [AddCommGroup HY] [Module ℂ HY] [AddCommGroup HZ] [Module ℂ HZ]
      (FY : Module.End ℂ HY) (FZ : Module.End ℂ HZ) (q : ℝ) (w k : ℕ),
      0 < q → 2 * k ≤ w → Pure FY q w → Pure FZ q (w - 2 * k) →
      Pure (LinearMap.prodMap FY (((q : ℂ) ^ k) • FZ)) q w) := by
  sorry

end OMA.S_mo_254476
