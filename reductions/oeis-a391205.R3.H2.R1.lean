import OMAReductions.R_oeis_a391205_R3

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a391205_R3_H2_R1

open OMA.S_oeis_a391205

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → 10 ^ 8 ≤ m → m % 10 ≠ 0 →
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m ^ k)

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → 10 ^ 8 ≤ m → m % 10 ≠ 0 →
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a391205_R3.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a391205_R3_H2_R1
