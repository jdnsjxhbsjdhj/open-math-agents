import OMAReductions.R_mse_3534503_R1_H2_R1_H1_R1

/-
Proof of mse-3534503.R1.H2.R1.H1.R1.H1:
For k <= 300 we have 2 * k + 1 <= 601, which cannot have 3169 as a prime factor.
-/

theorem OMA.solution : OMA.R_mse_3534503_R1_H2_R1_H1_R1.H1 := by
  intro k m hk _ _ _ _ _ _ h3169
  have hdvd : 3169 ∣ 2 * k + 1 := Nat.dvd_of_mem_primeFactors h3169
  have hle : 3169 ≤ 2 * k + 1 := Nat.le_of_dvd (by omega) hdvd
  omega
