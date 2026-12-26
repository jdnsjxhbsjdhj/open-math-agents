import Mathlib

/- Path integral representation of a stochastic difference equation (Euler Maruyama discretization of dx = f(x) dt + noise). For independent Gaussian noise the expectation of any nonnegative measurable path observable equals an ordinary integral over paths against the product of Gaussian transition densities (the Onsager Machlup weight), and every Gaussian factor has the response field (Martin Siggia Rose) Fourier representation. The time grid is finite; no continuum limit is taken. -/
namespace OMA.S_mo_142815
open MeasureTheory ProbabilityTheory

/-- The path x₁, …, xₙ solving x_{k+1} = g x_k + ξ_k from the initial point x. -/
def path (g : ℝ → ℝ) : (n : ℕ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, _, _ => Fin.elim0
  | n + 1, x, ξ => Fin.cons (g x + ξ 0) (path g n (g x + ξ 0) (Fin.tail ξ))

/-- Product of the transition densities along a path. -/
noncomputable def weight (g : ℝ → ℝ) (v : NNReal) : (n : ℕ) → ℝ → (Fin n → ℝ) → ENNReal
  | 0, _, _ => 1
  | n + 1, x, p => gaussianPDF (g x) v (p 0) * weight g v n (p 0) (Fin.tail p)

theorem main : (∀ (g : ℝ → ℝ), Measurable g → ∀ (v : NNReal), v ≠ 0 → ∀ (n : ℕ) (x₀ : ℝ) (F : (Fin n → ℝ) → ENNReal), Measurable F →
      ∫⁻ ξ, F (path g n x₀ ξ) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 v)
        = ∫⁻ p, weight g v n x₀ p * F p) ∧
    (∀ (m y : ℝ) (v : NNReal), v ≠ 0 →
      (gaussianPDFReal m v y : ℂ) = (2 * Real.pi : ℂ)⁻¹ *
        ∫ q : ℝ, Complex.exp (Complex.I * q * (y - m)) * Complex.exp (-(v / 2 : ℂ) * q ^ 2)) := by
  sorry

end OMA.S_mo_142815
