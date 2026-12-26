import OMAReductions.R_oeis_a234504_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a234504_R1_H2_R1.H1 := by
  intro n m hm5 hmn hdvd hp
  rcases hdvd with ⟨q, hq⟩
  refine ⟨n - m, m, Nat.totient (n - m) + Nat.totient m / 4, by omega, by omega, by omega, ?_, hp⟩
  have hdiv : Nat.totient m / 4 = q := by omega
  omega
