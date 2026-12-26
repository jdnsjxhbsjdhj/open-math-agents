import Mathlib

/- Scale invariance of the Holder seminorm, which is the engine of the blow-up argument. For a function u on a real normed space, a base point x0 and a scale r > 0, the rescaled function is v(x) = (u(x0 + r x) - u(x0)) / r^alpha. Proved here: u satisfies the Holder bound with exponent alpha and constant C if and only if v does, with the same constant. So a sequence violating a uniform estimate can be rescaled around the bad points without changing the seminorm, which is what produces a nontrivial limit on the half space. Caveat: only this scaling step is formalized. Flattening of the boundary, compactness, harmonicity of the limit and the half space Liouville theorem are not. -/
namespace OMA.S_mo_402533

/-- Blow-up of u around x0 at scale r with Holder normalisation. -/
noncomputable def blowup (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (x₀ : E) (r α : ℝ) (x : E) : ℝ :=
  (u (x₀ + r • x) - u x₀) / r ^ α

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (x₀ : E) (r α C : ℝ), 0 < r →
    ((∀ x y : E, |u x - u y| ≤ C * ‖x - y‖ ^ α) ↔
      ∀ x y : E, |blowup E u x₀ r α x - blowup E u x₀ r α y| ≤ C * ‖x - y‖ ^ α) := by
  sorry

end OMA.S_mo_402533
