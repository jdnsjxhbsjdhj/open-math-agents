import OMAReductions.R_oeis_a294730_R1

namespace OMA.R_oeis_a294730_R1_H2_R1

open OMA.S_oeis_a294730

/-- Unconditional discharge of the infinite prime progressions `n % 5 = 4` (via `11 ∣ 2 * 3^(n - 1) + 1`) and `n % 24 = 19` (via `17 ∣ 2 * 3^(n - 1) ± 1`) among primes `n % 6 = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Prime → n % 6 = 1 → (n % 5 = 4 ∨ n % 24 = 19) →
    twavg (2 * 3 ^ (n - 1)) → twavg (3 * 2 ^ (n - 1))

/-- Remaining primes `n % 6 = 1` outside `n % 5 = 4` and `n % 24 = 19`. -/
def H2 : Prop :=
  ∀ n : ℕ, n.Prime → n % 6 = 1 → ¬ (n % 5 = 4 ∨ n % 24 = 19) →
    twavg (2 * 3 ^ (n - 1)) → twavg (3 * 2 ^ (n - 1))

theorem main : H1 → H2 → OMA.R_oeis_a294730_R1.H2 := by
  intro h1 h2 n hp h6 htw
  by_cases hres : n % 5 = 4 ∨ n % 24 = 19
  · exact h1 n hp h6 hres htw
  · exact h2 n hp h6 hres htw

end OMA.R_oeis_a294730_R1_H2_R1
