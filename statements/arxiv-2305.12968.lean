import Mathlib

/-!
# Exterior jump matrix factorizations

Deng-Shan Wang and Peng Yan, *Rigorous asymptotic analysis for the Riemann
problem of the defocusing nonlinear Schrödinger hydrodynamics*, equations
(3.2a) and (3.2b).
https://arxiv.org/abs/2305.12968

Outside both spectral intervals, the reflection coefficient and its complex
conjugate enter the jump matrix. The two factorizations reverse the order
of the triangular factors by inserting the diagonal factor used for lens opening.
-/

namespace OMA.S_arxiv_2305_12968

open scoped Matrix

theorem main : ∀ (r : ℂ),
    let s := star r
    let d := 1 - r * s
    !![d, -s; r, 1] = !![1, -s; 0, 1] * !![1, 0; r, 1] ∧
    (d ≠ 0 → !![d, -s; r, 1] =
      !![1, 0; r / d, 1] * !![d, 0; 0, d⁻¹] * !![1, -s / d; 0, 1]) := by
  sorry

end OMA.S_arxiv_2305_12968
