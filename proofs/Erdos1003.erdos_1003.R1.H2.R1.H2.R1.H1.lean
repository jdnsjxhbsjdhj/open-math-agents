import OMAReductions.R_Erdos1003_erdos_1003_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R1_H2_R1_H2_R1.H1 := by
  intro a p hp hpa
  rw [← Nat.totient_mul_prod_primeFactors (p * a),
    Nat.totient_mul_of_prime_of_not_dvd hp hpa]
