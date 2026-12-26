import OMAReductions.R_oeis_a252984_R1_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a252984_R1_H2_R1_H2_R1

open OMA.S_oeis_a252984

def H1 : Prop :=
  ∀ m K : ℕ, m ≤ 300 → 1 ≤ m → (∀ j : ℕ, 1 ≤ j → j < m → j ∈ tab K) →
    ∃ k : ℕ, K ≤ k ∧ ((tab k).sum + m) ∣ (tab k).prod * (tab k).sum

def H2 : Prop :=
  ∀ m K : ℕ, 300 < m → 1 ≤ m → (∀ j : ℕ, 1 ≤ j → j < m → j ∈ tab K) →
    ∃ k : ℕ, K ≤ k ∧ ((tab k).sum + m) ∣ (tab k).prod * (tab k).sum

theorem main : H1 → H2 → OMA.R_oeis_a252984_R1_H2_R1.H2 := by
  intro h1 h2 m K
  by_cases hle : m ≤ 300
  · exact h1 m K hle
  · exact h2 m K (by omega)

end OMA.R_oeis_a252984_R1_H2_R1_H2_R1
