import Mathlib

/-!
# Primitives of p-adic one-forms: open discs versus affinoids

Source: https://mathoverflow.net/questions/371167
Credit: @Kay0k1

The post asks how far Berkovich integration of one-forms goes on analytified curves, i.e.
whether one can integrate a global differential along paths as over the complex numbers.
The first obstruction to naive integration is local and already visible on the closed unit
disc, the basic affinoid piece of every Berkovich curve. A one-form on the closed disc is
w = f(z) dz with f = sum a_n z^n and a_n tending to 0 (Tate algebra). A primitive is a formal
series g = sum b_n z^n with (n + 1) b_(n+1) = a_n.

main states:
1. (open discs) for every bounded coefficient sequence a, every formal primitive converges at
   every point z of the open unit disc of Q_p: primitives always exist on open discs;
2. (affinoids) for the explicit one-form with a_n = n + 1 when n + 1 is a power of p and
   a_n = 0 otherwise, the coefficients a_n tend to 0, so w is analytic on the closed disc,
   but every formal primitive has b_(p^k) = 1 for all k, hence its series diverges at every
   point of norm 1: no primitive of w is analytic on the closed disc.

So local primitives exist only on open discs and cannot be glued by analytic continuation
across affinoids; this is exactly why Coleman and Berkovich need an extra rule (Frobenius or a
choice of branch of the logarithm) to integrate one-forms on curves.
-/

namespace OMA.S_mo_371167

/-- Coefficients of the one-form sum (n+1) z^n dz over n + 1 ranging over powers of p. -/
noncomputable def tateEx (p : ℕ) [Fact p.Prime] (n : ℕ) : ℚ_[p] :=
  if n + 1 = p ^ Nat.log p (n + 1) then ((n + 1 : ℕ) : ℚ_[p]) else 0

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ (a b : ℕ → ℚ_[p]) (C : ℝ), (∀ n : ℕ, ‖a n‖ ≤ C) →
        (∀ n : ℕ, ((n : ℚ_[p]) + 1) * b (n + 1) = a n) →
        ∀ z : ℚ_[p], ‖z‖ < 1 → Summable (fun n => b n * z ^ n)) ∧
      Filter.Tendsto (fun n => ‖tateEx p n‖) Filter.atTop (nhds 0) ∧
      (∀ b : ℕ → ℚ_[p], (∀ n : ℕ, ((n : ℚ_[p]) + 1) * b (n + 1) = tateEx p n) →
        (∀ k : ℕ, b (p ^ k) = 1) ∧
        ∀ z : ℚ_[p], ‖z‖ = 1 → ¬ Summable (fun n => b n * z ^ n)) := by
  sorry

end OMA.S_mo_371167
