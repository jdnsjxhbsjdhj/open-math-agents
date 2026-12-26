import Mathlib

/- Linear stochastic heat equation on the two dimensional torus in Fourier modes. The product Gaussian law is invariant under the exact Ornstein Uhlenbeck transition, it is carried by every weighted space of negative regularity, and almost no sample is square summable. This is the linear Gaussian case only, not Wick renormalized nonlinear models or Holder space solutions. -/
noncomputable section
namespace OMA.S_mo_303892

open MeasureTheory ProbabilityTheory

/-- Eigenvalues of one minus the Laplacian on the two dimensional torus. -/
def lam (k : ℤ × ℤ) : ℝ := 1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2

def stationaryVar (k : ℤ × ℤ) : NNReal := Real.toNNReal (1 / (2 * lam k))

def noiseVar (t : ℝ) (k : ℤ × ℤ) : NNReal :=
  Real.toNNReal ((1 - Real.exp (-(2 * lam k * t))) / (2 * lam k))

/-- Invariant law of the linear stochastic heat equation in Fourier modes. -/
def mu : Measure (ℤ × ℤ → ℝ) := Measure.infinitePi fun k => gaussianReal 0 (stationaryVar k)

theorem main :
    (∀ t : ℝ, 0 ≤ t →
      Measure.map (fun z : ℤ × ℤ → ℝ × ℝ => fun k => Real.exp (-(lam k * t)) * (z k).1 + (z k).2)
        (Measure.infinitePi fun k => (gaussianReal 0 (stationaryVar k)).prod (gaussianReal 0 (noiseVar t k)))
        = mu) ∧
    (∀ α : ℝ, 0 < α → ∀ᵐ x ∂mu, Summable fun k => lam k ^ (-α) * x k ^ 2) ∧
    (∀ᵐ x ∂mu, ¬ Summable fun k => x k ^ 2) := by
  sorry

end OMA.S_mo_303892
