import OMAReductions.R_oeis_a087670_R1_H1_R1
import Mathlib.Analysis.SpecificLimits.Basic

/-!
For every odd prime p, the original inputs n = p*2^a whose iterates
never reach an integer form a set of exponents of natural density zero.
An integer can never be followed by a nonintegral fraction. Therefore
any fraction appearing on a trajectory that reaches an integer either
already has a canceling factor or must encounter one in the future.
-/

namespace OMA.R_oeis_a087670_R1_H1_R1_H2_R1

open OMA.S_oeis_a087670 Filter Topology

/-- Prove cancellation on all resolved dyadic-prime trajectories and
bound the exceptional exponents for every prime. -/
def H1 : Prop :=
  (∀ p u : ℕ, p.Prime → ¬ p ∣ u →
    (∃ a k j m : ℕ, b (p*2^a) k = (u : ℚ)/p ∧ b (p*2^a) j = (m : ℚ)) →
    ∃ t : ℕ, (((fun v : ℕ => v*(v/p))^[t] u)/p)%p = 0) ∧
  (∀ p : ℕ, p.Prime → 2 < p →
    Tendsto (fun N =>
      (Nat.card {a : Fin N // ∀ j m : ℕ, b (p*2^a.val) j ≠ (m : ℚ)} : ℝ)/N)
      atTop (𝓝 0))

/-- The remaining reachable fractions have no resolved dyadic-prime origin. -/
def H2 : Prop :=
  ∀ d u : ℕ, 5 ≤ d → Odd d → d.Prime → ¬ d ∣ u →
    (∃ n k : ℕ, 0 < n ∧ b n k = (u : ℚ)/d) →
    (¬ ∃ a k j m : ℕ, b (d*2^a) k = (u : ℚ)/d ∧ b (d*2^a) j = (m : ℚ)) →
    ∃ t : ℕ, (((fun v : ℕ => v*(v/d))^[t] u)/d)%d = 0

theorem main : H1 → H2 → OMA.R_oeis_a087670_R1_H1_R1.H2 := by
  intro resolved remaining d u hd ho hp hu hr
  by_cases hs : ∃ a k j m : ℕ, b (d*2^a) k = (u : ℚ)/d ∧ b (d*2^a) j = (m : ℚ)
  · exact resolved.1 d u hp hu hs
  · exact remaining d u hd ho hp hu hr hs

end OMA.R_oeis_a087670_R1_H1_R1_H2_R1
