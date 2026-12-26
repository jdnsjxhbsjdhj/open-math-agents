import Mathlib

/- Local model of Kahler metrics on the Hilbert scheme of two points on a surface. The relative factor is the resolution of C^2 modulo sign, with chart (a,t), w^2 = a(1, t, t^2), and flat potential |a|(1+|t|^2) = K 0. Levi is the Laplacian at the origin of the potential restricted to a complex line (four times the Levi form). The naive pulled back potential vanishes on the exceptional curve a = 0 and has unbounded Levi form nearby, so it does not extend to a Kahler metric. For every e > 0 the explicit Eguchi Hanson potential K e is strictly plurisubharmonic at every point of the chart. Chart level statement only, no gluing over a compact surface and no n > 2. -/
namespace OMA.S_mo_405102

noncomputable def K (e : ℝ) (a t : ℂ) : ℝ :=
  Real.sqrt (Complex.normSq a * (1 + Complex.normSq t) ^ 2 + e ^ 2)
    - e * Real.log (Real.sqrt (Complex.normSq a * (1 + Complex.normSq t) ^ 2 + e ^ 2) + e)
    + e * Real.log (1 + Complex.normSq t)

noncomputable def Levi (e : ℝ) (a t u v : ℂ) : ℝ :=
  deriv (deriv fun x : ℝ => K e (a + x * u) (t + x * v)) 0
    + deriv (deriv fun x : ℝ => K e (a + x * (Complex.I * u)) (t + x * (Complex.I * v))) 0

theorem main :
    (∀ a t : ℂ, K 0 a t = ‖a‖ * (1 + Complex.normSq t)) ∧
    (∀ t v : ℂ, Levi 0 0 t 0 v = 0) ∧
    (∀ C : ℝ, ∃ a : ℂ, a ≠ 0 ∧ C < Levi 0 a 0 1 0) ∧
    (∀ e : ℝ, 0 < e → ∀ a t u v : ℂ, (u ≠ 0 ∨ v ≠ 0) → 0 < Levi e a t u v) := by
  sorry

end OMA.S_mo_405102
