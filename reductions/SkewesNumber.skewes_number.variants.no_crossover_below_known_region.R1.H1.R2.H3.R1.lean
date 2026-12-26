import OMAReductions.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2

/-!
Split H3 at p = 300.
-/

namespace OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2_H3_R1

open Real Set MeasureTheory
open scoped Interval

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 10 ^ 10 < p → p ≤ 10 ^ 19 → Chebyshev.theta p ≤ p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 10 ^ 10 < p → p ≤ 10 ^ 19 → Chebyshev.theta p ≤ p

theorem main : H1 → H2 → OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2.H3 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2_H3_R1
