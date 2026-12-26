import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Conformal image of normally reflected Brownian motion
Source: https://mathoverflow.net/questions/328004
See also Mateusz Kwaśnicki's comment on the Dirichlet form approach.

We use the smooth local setting of the question. Work up to a
localizing stop so the martingales are true martingales. Identify the
target with the source by the given homeomorphism ψ. The test domain
consists of smooth local tests; use a regular boundary extension so
the chain rule holds up to the boundary. One cannot in general drop
the extension requirement at all finite points for unbounded domains:
z ↦ -1/z of the upper half plane has a pole at 0.

Write ψ'=a+ib. The normal of the image is the normalized pushforward
of the inward normal by the conformal differential. Thus its unnormalized
pushforward is |ψ'| times the new normal, and the regulator in the
Skorohod term is weighted by |ψ'(X)|. We prove preservation of the
Neumann condition and the localized martingale problem with generator
|ψ'∘ψ⁻¹|² Δ/2, from the ordinary chain rule for the harmonic coordinate
functions (hence no first derivative term in the pulled-back Laplacian).
This identifies the operator; uniqueness in law is a separate issue.
-/

open MeasureTheory ProbabilityTheory Set

namespace OMA.S_mo_328004

structure Jet where
  dx : ℝ
  dy : ℝ
  xx : ℝ
  xy : ℝ
  yx : ℝ
  yy : ℝ

noncomputable def axis (j : Jet) (p q : ℝ) :=
  j.xx*p^2 + (j.xy+j.yx)*p*q + j.yy*q^2

noncomputable def normal (j : Jet) (n : ℝ × ℝ) := j.dx*n.1 + j.dy*n.2

noncomputable def push (a b : ℝ) (n : ℝ × ℝ) := (a*n.1-b*n.2, b*n.1+a*n.2)

noncomputable def stopped {E Ω : Type} (X : ℝ → Ω → E) (τ : Ω → ℝ)
    (u Au : E → ℝ) (t : ℝ) (ω : Ω) :=
  u (X (min t (τ ω)) ω) - ∫ s in Ioc (0:ℝ) (min t (τ ω)), Au (X s ω)

theorem main : ∀ {E F Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℝ m) (X : ℝ → Ω → E) (τ : Ω → ℝ) (ψ : E ≃ F)
    (a b : E → ℝ) (S : Set E) (n : E → ℝ × ℝ) (N : F → ℝ × ℝ)
    (A dn : (E → ℝ) → E → ℝ) (tests : Set (E → ℝ)),
    (∀ x ∈ S, push (a x) (b x) (n x) = Real.sqrt ((a x)^2+(b x)^2) • N (ψ x)) →
    (∀ u ∈ tests, (∀ x ∈ S, dn u x = 0) → Martingale (stopped X τ u (A u)) ℱ P) →
    ∀ (f : F → ℝ) (j : F → Jet),
    f ∘ ψ ∈ tests →
    (∀ x, A (f ∘ ψ) x =
      (axis (j (ψ x)) (a x) (b x) + axis (j (ψ x)) (-(b x)) (a x))/2) →
    (∀ x ∈ S, dn (f ∘ ψ) x = normal (j (ψ x)) (push (a x) (b x) (n x))) →
    (∀ x ∈ S, dn (f ∘ ψ) x =
      Real.sqrt ((a x)^2+(b x)^2) * normal (j (ψ x)) (N (ψ x))) ∧
    ((∀ y ∈ ψ '' S, normal (j y) (N y) = 0) →
      Martingale (stopped (fun s ω => ψ (X s ω)) τ f
        (fun y => ((a (ψ.symm y))^2+(b (ψ.symm y))^2) * ((j y).xx+(j y).yy) / 2)) ℱ P) := by
  sorry

end OMA.S_mo_328004
