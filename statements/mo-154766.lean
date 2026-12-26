import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Rigidity vs super-rigidity of representations of surface groups

Source: https://mathoverflow.net/questions/154766 (Marco Spinaci, CC BY-SA)
Credit: @PianothShaveck

The counterexample alternative in the main question, direction (3) ⇒ (1).
The source explicitly allows a Riemann surface. Use the square elliptic curve
ℂ/(ℤ+iℤ), so its deck generators act by z ↦ z+1 and z ↦ z+i. Representations
into SL₂(ℝ) are exactly commuting pairs, in the analytic subspace topology.
The Hermitian symmetric space is the upper half-plane with its Möbius action.

For the example every equivariant map is doubly periodic with periods 2 and
2i. On this finite cover use the weak harmonic map equation, i.e. vanishing
of the full first variation of the hyperbolic Dirichlet energy
∫ (|∇u|² + |∇v|²)/(2v²), f = u + iv. The test pairs are arbitrary periodic
C¹ variations on the cover. This is a local equation, also tested over every
translate of the open fundamental square. Boundaries have measure zero.
-/

namespace OMA.S_mo_154766

open scoped MatrixGroups UpperHalfPlane Topology
open Filter MeasureTheory
noncomputable section

abbrev Pair := SL(2, ℝ) × SL(2, ℝ)

def Rigid (ρ : Pair) : Prop :=
  ∀ᶠ σ in 𝓝 ρ, Commute σ.1 σ.2 →
    ∃ g : SL(2, ℝ), σ.1 = g * ρ.1 * g⁻¹ ∧ σ.2 = g * ρ.2 * g⁻¹

def Equivariant (ρ : Pair) (f : ℂ → ℍ) : Prop :=
  ∀ z, f (z+1) = ρ.1 • f z ∧ f (z+Complex.I) = ρ.2 • f z

def Periods {Y : Type} (f : ℂ → Y) : Prop :=
  ∀ z, f (z+2) = f z ∧ f (z+2*Complex.I) = f z

def square (z : ℂ) : Set ℂ :=
  {w | |(w-z).re| < 1 ∧ |(w-z).im| < 1}

def gradPair (u v : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ u z 1 * fderiv ℝ v z 1 +
  fderiv ℝ u z Complex.I * fderiv ℝ v z Complex.I

def Harmonic (f : ℂ → ℍ) : Prop :=
  let u := fun z => (f z).re
  let v := fun z => (f z).im
  ContDiff ℝ 1 u ∧ ContDiff ℝ 1 v ∧
  ∀ a b : ℂ → ℝ, ContDiff ℝ 1 a → ContDiff ℝ 1 b → Periods a → Periods b →
  ∀ z : ℂ,
    (∫ w in square z, (gradPair u a w + gradPair v b w) / (v w)^2 -
        b w * (gradPair u u w + gradPair v v w) / (v w)^3) = 0

/-- A noncentral representation with a unique harmonic equivariant map,
which is holomorphic, but which is not locally rigid. -/
theorem main :
    ∃ ρ : Pair, Commute ρ.1 ρ.2 ∧ (∃ w : ℍ, ρ.1 • w ≠ w) ∧ ¬Rigid ρ ∧
      (∀ f, Equivariant ρ f → Periods f) ∧
      ∃ f : ℂ → ℍ, Equivariant ρ f ∧ Harmonic f ∧ Differentiable ℂ (fun z => (f z : ℂ)) ∧
        ∀ g : ℂ → ℍ, Equivariant ρ g → Harmonic g → g = f := by
  sorry

end
end OMA.S_mo_154766
