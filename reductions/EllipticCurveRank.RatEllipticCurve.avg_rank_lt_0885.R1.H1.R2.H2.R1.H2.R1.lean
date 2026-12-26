import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R2_H2_R1

/-!
# Reduction of the average 5-quotient bound

Splits the error tolerance `ε` at `1 / 1000` in the average bound for
`|E(ℚ)/5E(ℚ)|`.  The two hypotheses are the small-error and large-error
branches of the same target, and `main` proves the target by case splitting.

Credit: @rhadbangto
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R2_H2_R1_H2_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter
open scoped BigOperators

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 1000 → ∀ᶠ H : ℕ in atTop,
    (∑ᶠ E : heightLE H, (Nat.card (E.1.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id : E.1.toWeierstrass.Point →ₗ[ℤ] E.1.toWeierstrass.Point)) : ℝ)) /
      (heightLE H).ncard ≤ 6 + ε

def H2 : Prop :=
  ∀ ε : ℝ, 1 / 1000 < ε → ∀ᶠ H : ℕ in atTop,
    (∑ᶠ E : heightLE H, (Nat.card (E.1.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id : E.1.toWeierstrass.Point →ₗ[ℤ] E.1.toWeierstrass.Point)) : ℝ)) /
      (heightLE H).ncard ≤ 6 + ε

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 ε hε
  by_cases h : ε ≤ 1 / 1000
  · exact h1 ε hε h
  · exact h2 ε (by linarith)

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R2_H2_R1_H2_R1
