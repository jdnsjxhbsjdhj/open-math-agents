import OMAReductions.R_oeis_a092950_R1_H2_R1_H2_R1

/-!
Split H1 interval 1048576 < n at n = 1049576.
-/

namespace OMA.R_oeis_a092950_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a092950

def H1 : Prop :=
  ∀ n : ℕ, 1048576 < n → n ≤ 1049576 → Even n →
    ∃ j : ℕ, j ≤ 2*(n-1) ∧ Nat.Prime (seqVal n j)

def H2 : Prop :=
  ∀ n : ℕ, 1049576 < n → Even n →
    ∃ j : ℕ, j ≤ 2*(n-1) ∧ Nat.Prime (seqVal n j)

theorem main : H1 → H2 → OMA.R_oeis_a092950_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1049576
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a092950_R1_H2_R1_H2_R1_H1_R1
