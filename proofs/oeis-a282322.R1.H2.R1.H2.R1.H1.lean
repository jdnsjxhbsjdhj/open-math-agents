import OMAReductions.R_oeis_a282322_R1_H2_R1_H2_R1

/-!
Prove `OMA.R_oeis_a282322_R1_H2_R1_H2_R1.H1` vacuously:
`p ≤ 300`, `7 < p`, and `¬ (p - 2).Prime` imply `(p - 2).minFac ^ 2 ≤ p - 2 ≤ 298`,
contradicting `97 < (p - 2).minFac`.
-/

theorem OMA.solution : OMA.R_oeis_a282322_R1_H2_R1_H2_R1.H1 := by
  intro p hle _ hp7 _ _ hnp hmf _
  have hsq : (p - 2).minFac ^ 2 ≤ p - 2 := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hlb : 98 ^ 2 ≤ (p - 2).minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega
