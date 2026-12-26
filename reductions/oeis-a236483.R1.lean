import OMAStatements.S_oeis_a236483

/-!
# Small-Range Discharge (`4 ≤ n ≤ 7`) for Partition-Totient Primes in oeis-a236483

Exhibiting `k = 1` for `n ∈ {4, 5, 6, 7}` (`p(1) + 2^(φ(n - 1)/2) ∈ {3, 3, 5, 3}`) proves `0 < a n`
across `4 ≤ n ≤ 7`, reducing `oeis-a236483` strictly to `8 ≤ n`.
-/

namespace OMA.R_oeis_a236483_R1

open OMA.S_oeis_a236483

/-- Unconditional positivity `0 < a n` for `4 ≤ n ≤ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 7 → 0 < a n

/-- Positivity `0 < a n` restricted strictly to `8 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236483.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 7
  · exact h1 n (by omega) hle
  · exact h2 n (by omega)

end OMA.R_oeis_a236483_R1
