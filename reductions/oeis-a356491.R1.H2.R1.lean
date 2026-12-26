import OMAReductions.R_oeis_a356491_R1

/-!
Split tail 6 ≤ n at n = 50.
-/

namespace OMA.R_oeis_a356491_R1_H2_R1

open OMA.S_oeis_a356491 Matrix

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 50 → n % 4 = 2 → ¬ (M n).permanent.natAbs.Prime

def H2 : Prop :=
  ∀ n : ℕ, 50 < n → n % 4 = 2 → ¬ (M n).permanent.natAbs.Prime

theorem main : H1 → H2 → OMA.R_oeis_a356491_R1.H2 := by
  intro h1 h2 n hn hm
  by_cases hle : n ≤ 50
  · exact h1 n hn hle hm
  · exact h2 n (by omega) hm

end OMA.R_oeis_a356491_R1_H2_R1
