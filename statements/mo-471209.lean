import Mathlib

/-!
Source: https://mathoverflow.net/questions/471209
Credit: @Kay0k1

Sub-criticality homogeneity analysis for the quadratic stochastic wave equation
d_tt u = Delta u + u^2 + xi driven by space-time white noise in spatial dimension d.

Each binary tree T in the Picard expansion of u = Box^{-1}(u^2 + xi) with n >= 1
leaves (copies of white noise xi) has scaling homogeneity
  hom(d, n) = (n - 1) * ((7 - d) / 2) + (3 - d) / 2
under wave scaling (order 2, effective spacetime dimension d + 1, white noise
regularity -(d + 1)/2, convolution gain +2).

We prove:
1. Exact recursion: merging two subtrees of sizes n1, n2 via u^2 and applying
   Box^{-1} yields hom(d, n1 + n2) = hom(d, n1) + hom(d, n2) + 2.
2. Sub-criticality iff d <= 6: for natural d, hom(d, n) is strictly increasing
   in n iff d <= 6 (with d = 7 critical and d >= 8 supercritical).
3. Local sub-criticality (finiteness of negative-homogeneity trees): for d <= 6
   and any regularity threshold gamma : Q, there is an explicit finite bound N
   such that every tree with n > N leaves satisfies hom(d, n) >= gamma.
4. For d = 4, 5, 6 the base noise convolution has strictly negative regularity
   hom(d, 1) < 0 (requiring renormalization beyond the d = 2, 3 regime), while
   d <= 6 remains strictly sub-critical.
-/

namespace OMA.S_mo_471209

def hom (d : ℕ) (n : ℕ) : ℚ :=
  ((n : ℚ) - 1) * ((7 - (d : ℚ)) / 2) + (3 - (d : ℚ)) / 2

theorem main :
  (∀ (d n1 n2 : ℕ), hom d (n1 + n2) = hom d n1 + hom d n2 + 2) ∧
  (∀ (d : ℕ), (∀ n : ℕ, hom d n < hom d (n + 1)) ↔ d ≤ 6) ∧
  (∀ (d : ℕ), d = 7 → ∀ n : ℕ, hom d n = -2) ∧
  (∀ (d : ℕ), d ≤ 6 → ∀ γ : ℚ, ∃ N : ℕ, ∀ n : ℕ, N < n → γ ≤ hom d n) ∧
  (∀ (d : ℕ), 4 ≤ d → d ≤ 6 → hom d 1 < 0 ∧ hom d 1 < hom d 2) := by
  sorry

end OMA.S_mo_471209
