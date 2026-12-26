import OMAReductions.R_oeis_a391205_R1_H2_R1_H1_R1

/-!
Split H1 interval 781250000000000 ≤ m at m = 781250000001000.
-/

namespace OMA.R_oeis_a391205_R1_H2_R1_H1_R1_H1_R1

open OMA.R_oeis_a391205_R1

def H1 : Prop :=
  ∀ m : ℕ, 781250000000000 ≤ m → m ≤ 781250000001000 → m % 78125000 = 52419252 →
    (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m^k / 10^i % 10 ≠ 7) →
    ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)

def H2 : Prop :=
  ∀ m : ℕ, 781250000001000 < m → m % 78125000 = 52419252 →
    (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m^k / 10^i % 10 ≠ 7) →
    ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)

theorem main : H1 → H2 → OMA.R_oeis_a391205_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 781250000001000
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a391205_R1_H2_R1_H1_R1_H1_R1
