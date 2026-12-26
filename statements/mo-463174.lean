import Mathlib

/-!
Source: https://mathoverflow.net/questions/463174
Credit: @Kay0k1

First two columns for a coinduced coefficient module in the proposed
second-stage group cohomology. With translation on the G argument and
arbitrary additive coefficients, invariants are exactly constant functions
and every inhomogeneous 1-cocycle has an explicit primitive. A commuting
action on a second coordinate is allowed via arbitrary function coefficients.
No identification of Morava coefficients or spectral sequence convergence.
-/

namespace OMA.S_mo_463174

theorem main :
  ∀ (G : Type) [Group G] [Finite G] (A : Type) [AddCommGroup A],
    (∀ f : G → A, (∀ g x, f (x*g) = f x) ↔ ∃ a, ∀ x, f x = a) ∧
    (∀ c : G → G → A,
      (∀ g h x, c (g*h) x = c g x + c h (x*g)) ↔
      ∃ b : G → A, b 1 = 0 ∧ (∀ g x, c g x = b (x*g) - b x) ∧
        ∀ d : G → A, (∀ g x, c g x = d (x*g) - d x) → ∀ x, d x = b x + d 1) := by
  sorry

end OMA.S_mo_463174
