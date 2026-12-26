import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_twentyone_le_rank_height_count_asymptotic_R1

/-!
Split H2 at j = 300.
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_twentyone_le_rank_height_count_asymptotic_R1_H2_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve
open scoped Topology
open Filter (atTop)

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 300 → ∃ H₀ : ℕ, ∀ H ≥ H₀, {E ∈ heightLE H | 21 ≤ E.rank}.ncard ^ (j + 1) ≤ H

def H2 : Prop :=
  ∀ j : ℕ, 300 < j → ∃ H₀ : ℕ, ∀ H ≥ H₀, {E ∈ heightLE H | 21 ≤ E.rank}.ncard ^ (j + 1) ≤ H

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_twentyone_le_rank_height_count_asymptotic_R1.H2 := by
  intro h1 h2 j
  by_cases hle : j ≤ 300
  · exact h1 j hle
  · exact h2 j (by omega)

end OMA.R_EllipticCurveRank_RatEllipticCurve_twentyone_le_rank_height_count_asymptotic_R1_H2_R1
