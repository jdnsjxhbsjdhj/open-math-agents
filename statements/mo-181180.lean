import Mathlib

/-!
Source: https://mathoverflow.net/questions/181180
Credit: @Kay0k1

Exact product-rule and local-time-support generalization of the Ito-Tanaka
formula for u(s, l) = a(l) * max(s, 0) evaluated at (B_t, L_t), where L_t is
a local-time process supported on {B_t = 0} and B_t^+ satisfies the Tanaka
decomposition max(B_t, 0) = max(B_0, 0) + M_t + (1/2) * L_t:
1. Pointwise support cancellation: a'(L_s) * L'(s) * max(B_s, 0) = 0.
2. Exact chain/product derivative:
     d/ds [a(L_s) * max(B_s, 0)] = a(L_s) * M'(s) + (1/2) * a(L_s) * L'(s).
3. Exact integral identity for every t : R:
     a(L_t) * max(B_t, 0) - a(L_0) * max(B_0, 0)
       = int_0^t a(L_s) * M'(s) ds + (1/2) * int_0^t a(L_s) * L'(s) ds.
4. Generalization: for any f : R -> R with f(0) = 0, the dL_t term
   a'(L_s) * L'(s) * f(B_s) cancels identically on the support of dL_t.
Formalizes the exact differentiable/mollified semimartingale calculus identity
using intervalIntegral (not the stochastic integral construction of Brownian
motion itself).
-/

namespace OMA.S_mo_181180

theorem main :
  ∀ (a a' B L L' M M' : ℝ → ℝ) (t : ℝ),
    (∀ s, HasDerivAt a (a' s) s) →
    (∀ s, HasDerivAt L (L' s) s) →
    (∀ s, HasDerivAt M (M' s) s) →
    (∀ s, max (B s) 0 = max (B 0) 0 + M s + (1 / 2 : ℝ) * L s) →
    (∀ s, L' s = 0 ∨ B s = 0) →
    Continuous a →
    Continuous L →
    Continuous M' →
    Continuous L' →
    (∀ s, a' (L s) * L' s * max (B s) 0 = 0) ∧
    (∀ s, HasDerivAt (fun r => a (L r) * max (B r) 0)
      (a (L s) * M' s + (1 / 2 : ℝ) * a (L s) * L' s) s) ∧
    (a (L t) * max (B t) 0 - a (L 0) * max (B 0) 0 =
      (∫ s in (0 : ℝ)..t, a (L s) * M' s) +
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, a (L s) * L' s)) ∧
    (∀ f : ℝ → ℝ, f 0 = 0 → ∀ s, a' (L s) * L' s * f (B s) = 0) := by
  sorry

end OMA.S_mo_181180
