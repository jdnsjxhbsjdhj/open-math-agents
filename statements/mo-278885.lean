import Mathlib

/-!
# The nonvanishing Fourier transform hypothesis in the Wiener Tauberian theorem is necessary

Source: https://mathoverflow.net/questions/278885

The post quotes Theorem 220 of Hardy, Divergent Series (the Wiener Tauberian theorem): if g is
integrable with nowhere vanishing Fourier transform, h is integrable and f is bounded, then
convergence of the g-average of f to l times the integral of g forces convergence of the h-average
of f to l times the integral of h. The post asks what this hypothesis on g is doing.

main proves the converse obstruction: if the Fourier transform of an integrable g vanishes at some
real frequency s, the Tauberian implication fails. There are a bounded continuous f, an integrable h
and a constant l such that the g-average of f tends to l times the integral of g while the h-average
of f does not tend to l times the integral of h. So the Wiener condition cannot be weakened.
Functions are complex valued and averages are convolutions over the real line.
-/

namespace OMA.S_mo_278885

open MeasureTheory Filter

theorem main :
    ∀ g : ℝ → ℂ, Integrable g →
      (∃ s : ℝ, ∫ u : ℝ, Complex.exp (-(Complex.I * s * u)) * g u = 0) →
      ∃ (f h : ℝ → ℂ) (l : ℂ),
        Continuous f ∧ (∃ M : ℝ, ∀ t : ℝ, ‖f t‖ ≤ M) ∧ Integrable h ∧
        Tendsto (fun x : ℝ => ∫ t : ℝ, g (x - t) * f t) atTop (nhds (l * ∫ t : ℝ, g t)) ∧
        ¬ Tendsto (fun x : ℝ => ∫ t : ℝ, h (x - t) * f t) atTop (nhds (l * ∫ t : ℝ, h t)) := by
  sorry

end OMA.S_mo_278885
