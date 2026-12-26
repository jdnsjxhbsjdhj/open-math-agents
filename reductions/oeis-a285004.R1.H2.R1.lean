import OMAReductions.R_oeis_a285004_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a285004_R1_H2_R1

open OMA.S_oeis_a285004

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 2 < d (n + d n) → d (n + d n) < d n →
    ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s n (k + p) = s n k

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 2 < d (n + d n) → d (n + d n) < d n →
    ∃ N p : ℕ, 0 < p ∧ ∀ k, N ≤ k → s n (k + p) = s n k

theorem main : H1 → H2 → OMA.R_oeis_a285004_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a285004_R1_H2_R1
