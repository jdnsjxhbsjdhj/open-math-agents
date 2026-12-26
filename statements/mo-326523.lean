import Mathlib

/- The transcendental curve y^2 = 3^x - 2^x + x^2/6 from the post, viewed over the complex numbers as a double cover of the x line. Its branch points are the zeros of odd order of the right hand side. The theorem says there are infinitely many simple zeros, so the cover has infinitely many branch points, and all but finitely many zeros are simple. The passage to infinite genus (Riemann Hurwitz on an exhaustion) is classical and not formalised here. -/
namespace OMA.S_mo_326523

noncomputable def f (z : ℂ) : ℂ :=
  Complex.exp (z * Real.log 3) - Complex.exp (z * Real.log 2) + z ^ 2 / 6

theorem main :
    (∀ x : ℝ, f x = (((3 : ℝ) ^ x - (2 : ℝ) ^ x + x ^ 2 / 6 : ℝ) : ℂ)) ∧
    {z : ℂ | f z = 0 ∧ deriv f z ≠ 0}.Infinite ∧
    {z : ℂ | f z = 0 ∧ deriv f z = 0}.Finite := by
  sorry

end OMA.S_mo_326523
