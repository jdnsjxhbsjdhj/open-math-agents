import OMAReductions.R_oeis_a392548_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a392548_R1_H2_R1

open OMA.S_oeis_a392548

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 1 < n → ∀ (k : ℕ), 1000 < k →
    IsLeast {m : ℕ | 0 < m ∧ (solutions m).ncard = n} k → Even k

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 1 < n → ∀ (k : ℕ), 1000 < k →
    IsLeast {m : ℕ | 0 < m ∧ (solutions m).ncard = n} k → Even k

theorem main : H1 → H2 → OMA.R_oeis_a392548_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a392548_R1_H2_R1
