import OMAReductions.R_oeis_a077716_R1

/-!
Split H1 interval 5 ≤ n at n = 52.
-/

namespace OMA.R_oeis_a077716_R1_H1_R1

open OMA.S_oeis_a077716

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 52 → n ≤ 100 →
    ∃ d k : ℕ, 1 ≤ d ∧ d ≤ 9 ∧
      (Nat.digits 10 (a n)).length ≤ k ∧ (d * 10 ^ k + a n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 52 < n → n ≤ 100 →
    ∃ d k : ℕ, 1 ≤ d ∧ d ≤ 9 ∧
      (Nat.digits 10 (a n)).length ≤ k ∧ (d * 10 ^ k + a n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a077716_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 52
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a077716_R1_H1_R1
