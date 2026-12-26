import OMAReductions.R_oeis_a065713_R1

namespace OMA.R_oeis_a065713_R1_H2_R1

open OMA.S_oeis_a065713

/-- Since `4^n mod 10 ∈ {4, 6}` for every `n ≥ 1`, `a n ≥ 4` holds universally, discharging `2 * n < 4 ^ a n` for `1 ≤ n ≤ 127`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 127 → 2 * n < 4 ^ a n

/-- Remaining integer lower bound for `n ≥ 128` together with the asymptotic digit-sum law. -/
def H2 : Prop :=
  (∀ n : ℕ, 128 ≤ n → 2 * n < 4 ^ a n) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 9 * Real.logb 10 2 * (n : ℝ))

theorem main : H1 → H2 → OMA.R_oeis_a065713_R1.H2 := by
  intro h1 h2
  refine ⟨fun n hn => ?_, h2.2⟩
  by_cases hle : n ≤ 127
  · exact h1 n hn hle
  · exact h2.1 n (by omega)

end OMA.R_oeis_a065713_R1_H2_R1
