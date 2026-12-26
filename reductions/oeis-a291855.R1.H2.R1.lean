import OMAReductions.R_oeis_a291855_R1

namespace OMA.R_oeis_a291855_R1_H2_R1

open Polynomial

/-- Discharges all exceptional trinomial degrees `7 ≤ n ≤ 106` with `n % 3 = 2` and `n % 8 ∈ {3, 5}`: the prime candidates `11, 29, 53, 59, 83` have composite `2^n - 1`, and `n = 101` satisfies `809 ∣ 2^101 + 2^51 + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 106 → n % 3 = 2 → (n % 8 = 3 ∨ n % 8 = 5) →
    (2 ^ n - 1).Prime → Irreducible (X ^ n + X ^ 2 + 1 : Polynomial (ZMod 2)) →
    ¬ (2 ^ n + 2 ^ ((n + 1) / 2) + 1).Prime

/-- Remaining exceptional trinomial degrees `107 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 107 ≤ n → n % 3 = 2 → (n % 8 = 3 ∨ n % 8 = 5) →
    (2 ^ n - 1).Prime → Irreducible (X ^ n + X ^ 2 + 1 : Polynomial (ZMod 2)) →
    ¬ (2 ^ n + 2 ^ ((n + 1) / 2) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a291855_R1.H2 := by
  intro h1 h2 n hn7 h3 h8 hM hirr
  by_cases hle : n ≤ 106
  · exact h1 n hn7 hle h3 h8 hM hirr
  · exact h2 n (by omega) h3 h8 hM hirr

end OMA.R_oeis_a291855_R1_H2_R1
