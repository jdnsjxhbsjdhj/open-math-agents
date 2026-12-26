import OMAReductions.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H1_R1

open StableMarriage IrvingLeather

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 0 < n → ∀ p : Profile n,
    (∀ m w, p.manRank m w = (p.womanRank w m).rev) →
    (numStableMatchings p : ℝ) ^ (1/(n : ℝ)) ≤
      ⨆ j : ℕ, (irvingLeatherCount j : ℝ) ^ (1/(2 : ℝ)^j)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 0 < n → ∀ p : Profile n,
    (∀ m w, p.manRank m w = (p.womanRank w m).rev) →
    (numStableMatchings p : ℝ) ^ (1/(n : ℝ)) ≤
      ⨆ j : ℕ, (irvingLeatherCount j : ℝ) ^ (1/(2 : ℝ)^j)

theorem main : H1 → H2 → OMA.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H1_R1
