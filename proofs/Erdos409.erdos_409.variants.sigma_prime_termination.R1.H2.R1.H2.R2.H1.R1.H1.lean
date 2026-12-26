import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2_H1_R1

-- Step Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H2.R2.H1.R1
-- Credit: @Survex
-- The only even squares in (512, 812] are 576, 676, 784; the map m ↦ σ(m) - 1 reaches
-- the primes 4463, 5039, 2903 after 2, 6, 3 steps respectively.

set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro n hlo hhi hev _ hm
  obtain ⟨m, rfl⟩ := hm
  have hm1 : 22 < m := by nlinarith
  have hm2 : m < 29 := by nlinarith
  have hme : Even m := (Nat.even_pow' (by norm_num)).mp hev
  obtain ⟨k, rfl⟩ := hme
  have hk1 : 12 ≤ k := by omega
  have hk2 : k ≤ 14 := by omega
  interval_cases k
  · exact ⟨2, by decide +kernel⟩
  · exact ⟨6, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
