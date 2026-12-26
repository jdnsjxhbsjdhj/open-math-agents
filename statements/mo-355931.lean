import Mathlib

/-!
Source: https://mathoverflow.net/questions/355931
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the question asks about well-posedness of the Benjamin-Ono equation below L^2 (s < 0). Formalized: the scaling computation that fixes how far below s = 0 one can hope to go. Benjamin-Ono is invariant under u_lam(t,x) = lam u(lam^2 t, lam x), whose spatial Fourier transform at a fixed time is uhat(xi / lam). With g = |uhat|^2, the homogeneous Sobolev norm squared, the integral of |xi|^(2s) g(xi), is multiplied by exactly lam^(2s+1) under this scaling, and this factor is identically 1 for a nontrivial dilation if and only if s = -1/2. So H^(-1/2) is scaling critical and the open range for well-posedness is -1/2 < s < 0. Not formalized: the equation, the Hilbert transform, or any well-posedness result in that range (the literature survey part of the question is not a formal statement).
-/

namespace OMA.S_mo_355931

theorem main :
  (∀ (s lam : ℝ) (g : ℝ → ℝ), 0 < lam →
    ∫ ξ : ℝ, |ξ| ^ (2 * s) * g (ξ / lam) = lam ^ (2 * s + 1) * ∫ ξ : ℝ, |ξ| ^ (2 * s) * g ξ) ∧
  (∀ s lam : ℝ, 0 < lam → lam ≠ 1 → (lam ^ (2 * s + 1) = 1 ↔ s = -1 / 2)) := by
  sorry

end OMA.S_mo_355931
