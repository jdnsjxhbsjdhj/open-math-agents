import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H2_R1

/-!
# The large-error rank-zero density branch follows from the small-error branch

Reduces the branch `ε > 1 / 1000` of the rank-zero density bound to the branch
`ε ≤ 1 / 1000`: applying the latter at `ε = 1 / 1000` is enough because
`16503 / 80000 - ε ≤ 16503 / 80000 - 1 / 1000`.

Credit: @rhadbangto
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H2_R1_H2_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 1000 → ∀ᶠ H : ℕ in Filter.atTop,
    (16503 / 80000 : ℝ) - ε ≤
      ({E ∈ heightLE H | E.rank = 0}.ncard : ℝ) / (heightLE H).ncard

def H2 : Prop :=
  ∀ ε : ℝ, 1 / 1000 < ε → 0 < ε

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H2_R1.H2 := by
  intro h1 _h2 ε hε
  filter_upwards [h1 (1 / 1000) (by norm_num) (le_rfl)] with H hH
  linarith

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H2_R1_H2_R1
