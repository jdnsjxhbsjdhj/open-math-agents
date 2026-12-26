import OMAReductions.R_oeis_a292570_R1_H2_R2_H4_R1_H2_R1

/-!
Split H4 at N = 300.
-/

namespace OMA.R_oeis_a292570_R1_H2_R2_H4_R1_H2_R1_H4_R1

open OMA.S_oeis_a292570

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → 10^10 ≤ N → N < 10^22 → IsPandigital N →
    (((Finset.range 10).image (fun i => N / 10 ^ i % 10)).card = 8) →
    ((N / 10 ^ 9 % 10 + 3 * ∑ d ∈ (Finset.range 10).image (fun i => N / 10 ^ i % 10), d) % 4 = 3) →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → 10^10 ≤ N → N < 10^22 → IsPandigital N →
    (((Finset.range 10).image (fun i => N / 10 ^ i % 10)).card = 8) →
    ((N / 10 ^ 9 % 10 + 3 * ∑ d ∈ (Finset.range 10).image (fun i => N / 10 ^ i % 10), d) % 4 = 3) →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

theorem main : H1 → H2 → OMA.R_oeis_a292570_R1_H2_R2_H4_R1_H2_R1.H4 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_oeis_a292570_R1_H2_R2_H4_R1_H2_R1_H4_R1
