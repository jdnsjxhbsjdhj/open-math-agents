import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R1

/-!
# The large-error branch follows from the small-error branch

This reduces the branch `ε > 1 / 1000` of the average `5 ^ rank` bound to the
branch `ε ≤ 1 / 1000`: applying that branch at `ε = 1 / 1000` is enough because
`6 + 1 / 1000 ≤ 6 + ε`.

Credit: @rhadbangto
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R1_H2_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter
open scoped BigOperators

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 1000 → ∀ᶠ H : ℕ in atTop,
    (∑ᶠ E : heightLE H, (5 : ℝ) ^ E.1.rank) / (heightLE H).ncard ≤ 6 + ε

def H2 : Prop :=
  ∀ ε : ℝ, 1 / 1000 < ε → 0 < ε

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R1.H2 := by
  intro h1 _h2 ε hε
  filter_upwards [h1 (1 / 1000) (by norm_num) (le_rfl)] with H hH
  linarith

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R1_H2_R1
