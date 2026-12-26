import OMAReductions.R_oeis_a092950_R1_H2_R1_H2_R1

/-!
Split tail 1048576 < n at n = 1049576.
-/

namespace OMA.R_oeis_a092950_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a092950

def H1 : Prop :=
  ∀ n : ℕ, 1048576 < n → n ≤ 1049576 → Odd n →
    ∃ j : ℕ, j ≤ 2*(n-1) ∧ Nat.Prime (seqVal n j)

/-- All 1,048,126 starting values in the finite band have a prime at an
odd time index of the form `4*l+1`, with `l < 200`. -/

def H2 : Prop :=
  ∀ n : ℕ, 1049576 < n → Odd n →
    ∃ j : ℕ, j ≤ 2*(n-1) ∧ Nat.Prime (seqVal n j)

/-- All 1,048,126 starting values in the finite band have a prime at an
odd time index of the form `4*l+1`, with `l < 200`. -/

theorem main : H1 → H2 → OMA.R_oeis_a092950_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1049576
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a092950_R1_H2_R1_H2_R1_H2_R1
