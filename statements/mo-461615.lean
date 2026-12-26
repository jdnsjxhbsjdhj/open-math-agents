import Mathlib

/-!
# From a quadratic Lagrangian to the one particle inner product, mode by mode

Source: https://mathoverflow.net/questions/461615
Credit: @Kay0k1

One mode of a free field has Lagrangian (q' ^ 2 - omega ^ 2 q ^ 2) / 2. Its smeared two point
functions have the form a exp(-i omega (s - t)) + b exp(i omega (s - t)). The canonical
commutation relation fixes a - b = 1 / (2 omega). The statement computes the form, its
commutator, its positivity, the role of the equation of motion, and the freedom left in b.
-/

namespace OMA.S_mo_461615

open MeasureTheory Complex

/-- Fourier transform of a test function at frequency omega. -/
noncomputable def hat (ω : ℝ) (f : ℝ → ℝ) : ℂ :=
  ∫ s : ℝ, (f s : ℂ) * Complex.exp (I * ω * s)

/-- Smeared two point function with positive and negative frequency weights a and b. -/
noncomputable def W (ω a b : ℝ) (f g : ℝ → ℝ) : ℂ :=
  ∫ s : ℝ, ∫ t : ℝ, (f s : ℂ) * (g t : ℂ) *
    (a * Complex.exp (-(I * ω * (s - t))) + b * Complex.exp (I * ω * (s - t)))

/-- Test functions: smooth with compact support. -/
def Test (f : ℝ → ℝ) : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f

theorem main :
    ∀ (ω : ℝ), 0 < ω →
      -- (1) the form factorises through the on shell Fourier transform
      (∀ a b : ℝ, ∀ f g, Test f → Test g →
        W ω a b f g = a * (starRingEnd ℂ (hat ω f) * hat ω g)
          + b * (hat ω f * starRingEnd ℂ (hat ω g))) ∧
      -- (2) the commutator is fixed by the CCR alone: it is the Pauli Jordan function
      (∀ b : ℝ, ∀ f g, Test f → Test g →
        W ω (1 / (2 * ω) + b) b f g - W ω (1 / (2 * ω) + b) b g f
          = I * ∫ s : ℝ, ∫ t : ℝ, ((f s * g t * (Real.sin (ω * (t - s)) / ω) : ℝ) : ℂ)) ∧
      -- (3) positivity
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ f, Test f →
        W ω a b f f = (((a + b) * Complex.normSq (hat ω f) : ℝ) : ℂ)) ∧
      -- (4) the equation of motion spans null vectors
      (∀ a b : ℝ, ∀ f h, Test f → Test h →
        W ω a b f (fun t => deriv (deriv h) t + ω ^ 2 * h t) = 0) ∧
      -- (5) the Lagrangian and CCR do not determine the inner product: b is a free choice
      (∃ f, Test f ∧ ∀ b b' : ℝ,
        W ω (1 / (2 * ω) + b) b f f = W ω (1 / (2 * ω) + b') b' f f → b = b') := by
  sorry

end OMA.S_mo_461615
