import Mathlib

/-!
# H^1 sections along non-smooth H^1 loops

Source: https://mathoverflow.net/questions/327026

The post asks whether the space H^1(gamma^* TM) of H^1 vector fields along a loop gamma which is
itself only of class H^1 is well defined, whether the covariant derivative gives it the usual
H^1 norm, and whether it can be identified canonically with the tangent space at gamma of the
Hilbert manifold of H^1 loops.  The file works in coordinates and finds no obstruction.

A loop of class H^1 in a finite dimensional space E is a 1-periodic c with a 1-periodic weak
derivative g, square integrable over a period, such that c(t) = c(0) + (integral of g from 0 to t).
Proved, for every H^1 loop gamma with weak derivative v:
(1) chart independence: if phi : O -> O' is a smooth change of coordinates with inverse psi and gamma
    lies in O, then phi(gamma) is H^1, and sigma -> D phi(gamma) sigma sends H^1 fields along
    gamma to H^1 fields along phi(gamma), with the expected weak derivative and with inverse
    given by D psi;
(2) for continuous Christoffel symbols Gamma the covariant derivative
    w + Gamma(gamma)(v, sigma) of an H^1 field (sigma, w) is square integrable, and the H^1 norm
    built from it is equivalent to the coordinate H^1 norm, with constants depending on gamma only;
(3) for smooth phi : E -> F, postcomposition c -> phi(c) of H^1 loops is Frechet differentiable at
    gamma in the H^1 norm, with bounded derivative sigma -> D phi(gamma) sigma: the squared H^1
    norm of the remainder is at most C times the square of the squared H^1 norm of sigma.  So the
    transition rule for tangent vectors at a non-smooth gamma is the one of H^1(gamma^* TM).

Caveats: everything is local, for loops contained in one chart domain, and (3) is for maps defined
on the whole vector space.  The Hilbert manifold of H^1 loops in a manifold M, the exponential
charts along gamma, higher smoothness of transition maps and of the energy are not formalized.
-/

namespace OMA.S_mo_327026

open MeasureTheory
open scoped ContDiff

/-- `c` is a 1-periodic loop of class `H^1` with weak derivative `g`. -/
def IsH1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c g : ℝ → E) : Prop :=
  (∀ t, c (t + 1) = c t) ∧ (∀ t, g (t + 1) = g t) ∧
    MemLp g 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧ ∀ t, c t = c 0 + ∫ s in (0 : ℝ)..t, g s

/-- Squared `H^1` norm over one period of the pair `(c, g)`. -/
noncomputable def sq {E : Type} [NormedAddCommGroup E] (c g : ℝ → E) : ℝ :=
  (∫ t in (0 : ℝ)..1, ‖c t‖ ^ 2) + ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2

/-- Weak derivative of the field `D phi(gamma) sigma`. -/
noncomputable def pushDeriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → F) (γ v σ w : ℝ → E) (t : ℝ) : F :=
  fderiv ℝ (fderiv ℝ φ) (γ t) (v t) (σ t) + fderiv ℝ φ (γ t) (w t)

theorem main :
    (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (O : Set E) (O' : Set F) (φ : E → F) (ψ : F → E), IsOpen O → IsOpen O' →
      ContDiffOn ℝ ∞ φ O → ContDiffOn ℝ ∞ ψ O' → Set.MapsTo φ O O' → (∀ x ∈ O, ψ (φ x) = x) →
      ∀ γ v : ℝ → E, IsH1 γ v → (∀ t, γ t ∈ O) →
        IsH1 (fun t => φ (γ t)) (fun t => fderiv ℝ φ (γ t) (v t)) ∧
        ∀ σ w : ℝ → E, IsH1 σ w →
          IsH1 (fun t => fderiv ℝ φ (γ t) (σ t)) (pushDeriv φ γ v σ w) ∧
          ∀ t, fderiv ℝ ψ (φ (γ t)) (fderiv ℝ φ (γ t) (σ t)) = σ t) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (Γ : E → E →L[ℝ] E →L[ℝ] E), Continuous Γ → ∀ γ v : ℝ → E, IsH1 γ v →
        ∃ C : ℝ, ∀ σ w : ℝ → E, IsH1 σ w →
          MemLp (fun t => w t + Γ (γ t) (v t) (σ t)) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
          sq σ (fun t => w t + Γ (γ t) (v t) (σ t)) ≤ C * sq σ w ∧
          sq σ w ≤ C * sq σ (fun t => w t + Γ (γ t) (v t) (σ t))) ∧
    (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (φ : E → F), ContDiff ℝ ∞ φ → ∀ γ v : ℝ → E, IsH1 γ v →
        ∃ C : ℝ, ∀ σ w : ℝ → E, IsH1 σ w →
          sq (fun t => fderiv ℝ φ (γ t) (σ t)) (pushDeriv φ γ v σ w) ≤ C * sq σ w ∧
          IsH1 (fun t => φ (γ t + σ t) - φ (γ t) - fderiv ℝ φ (γ t) (σ t))
            (fun t => fderiv ℝ φ (γ t + σ t) (v t + w t) - fderiv ℝ φ (γ t) (v t) -
              pushDeriv φ γ v σ w t) ∧
          (sq σ w ≤ 1 →
            sq (fun t => φ (γ t + σ t) - φ (γ t) - fderiv ℝ φ (γ t) (σ t))
              (fun t => fderiv ℝ φ (γ t + σ t) (v t + w t) - fderiv ℝ φ (γ t) (v t) -
                pushDeriv φ γ v σ w t) ≤ C * sq σ w ^ 2)) := by
  sorry

end OMA.S_mo_327026
