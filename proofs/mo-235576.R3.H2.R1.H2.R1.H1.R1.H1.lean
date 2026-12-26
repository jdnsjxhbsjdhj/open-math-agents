import OMAReductions.R_mo_235576_R3_H2_R1_H2_R1_H1_R1

-- Step mo-235576.R3.H2.R1.H2.R1.H1.R1.H1
-- Credit: @TurtlesMaster1

open ArithmeticFunction

private lemma sigma1_prime_sq (p : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ 2) = 1 + p + p ^ 2 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]

private lemma sigma1_prime_four (p : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ 4) = 1 + p + p ^ 2 + p ^ 3 + p ^ 4 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]

private lemma sigma1_prime_six (p : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ 6) = 1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 + p ^ 6 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]

private lemma sigma1_five_mul_prime (q : ℕ) (hq : q.Prime) (hc : Nat.Coprime (5 ^ 2) (q ^ 2)) :
    sigma 1 ((5 * q) ^ 2) = 31 * (1 + q + q ^ 2) := by
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime hc,
      sigma1_prime_sq 5 (by decide), sigma1_prime_sq q hq]
  ring

private lemma sigma1_25_mul_prime (q : ℕ) (hq : q.Prime) (hc : Nat.Coprime (5 ^ 4) (q ^ 2)) :
    sigma 1 ((25 * q) ^ 2) = 781 * (1 + q + q ^ 2) := by
  rw [show (25 * q) ^ 2 = 5 ^ 4 * q ^ 2 by ring,
      isMultiplicative_sigma.map_mul_of_coprime hc,
      sigma1_prime_four 5 (by decide), sigma1_prime_sq q hq]
  ring

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro b hle hodd _ hge5 hno5 _
  have hb0 : 0 < b := by rcases hodd with ⟨k, rfl⟩; omega
  have hb2 : b % 2 = 1 := Nat.odd_iff.mp hodd
  have hb3 : b % 3 ≠ 0 := by
    intro h3
    have := hge5 3 (by decide) (Nat.dvd_iff_mod_eq_zero.mpr h3)
    omega
  have hb5 : b % 5 = 0 := by
    by_contra h5
    have hnd5 : ¬ 5 ∣ b := fun hd => h5 (Nat.dvd_iff_mod_eq_zero.mp hd)
    have hcard : 3 ≤ b.primeFactors.card := hno5 hnd5
    have hge7 : ∀ p ∈ b.primeFactors, 7 ≤ p := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      have h5p := hge5 p hp.1 hp.2.1
      have hp5 : p ≠ 5 := fun heq => hnd5 (heq ▸ hp.2.1)
      have hp6 : p ≠ 6 := fun heq => absurd (heq ▸ hp.1) (by decide)
      omega
    have hprod_ge : 7 ^ 3 ≤ ∏ p ∈ b.primeFactors, p := by
      calc 7 ^ 3 ≤ 7 ^ b.primeFactors.card := Nat.pow_le_pow_right (by omega) hcard
        _ = ∏ _ ∈ b.primeFactors, 7 := by simp
        _ ≤ ∏ p ∈ b.primeFactors, p := Finset.prod_le_prod' hge7
    have hprod_le : ∏ p ∈ b.primeFactors, p ≤ b :=
      Nat.le_of_dvd hb0 (Nat.prod_primeFactors_dvd b)
    omega
  have hcases :
      b = 5 ∨ b = 25 ∨ b = 35 ∨ b = 55 ∨ b = 65 ∨ b = 85 ∨ b = 95 ∨ b = 115 ∨
      b = 125 ∨ b = 145 ∨ b = 155 ∨ b = 175 ∨ b = 185 ∨ b = 205 ∨ b = 215 ∨
      b = 235 ∨ b = 245 ∨ b = 265 ∨ b = 275 ∨ b = 295 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [sigma1_prime_sq 5 (by decide)]; omega
  · rw [show (25 : ℕ) ^ 2 = 5 ^ 4 by decide, sigma1_prime_four 5 (by decide)]; omega
  · rw [show (35 : ℕ) = 5 * 7 by rfl, sigma1_five_mul_prime 7 (by decide) (by decide)]; omega
  · rw [show (55 : ℕ) = 5 * 11 by rfl, sigma1_five_mul_prime 11 (by decide) (by decide)]; omega
  · rw [show (65 : ℕ) = 5 * 13 by rfl, sigma1_five_mul_prime 13 (by decide) (by decide)]; omega
  · rw [show (85 : ℕ) = 5 * 17 by rfl, sigma1_five_mul_prime 17 (by decide) (by decide)]; omega
  · rw [show (95 : ℕ) = 5 * 19 by rfl, sigma1_five_mul_prime 19 (by decide) (by decide)]; omega
  · rw [show (115 : ℕ) = 5 * 23 by rfl, sigma1_five_mul_prime 23 (by decide) (by decide)]; omega
  · rw [show (125 : ℕ) ^ 2 = 5 ^ 6 by decide, sigma1_prime_six 5 (by decide)]; omega
  · rw [show (145 : ℕ) = 5 * 29 by rfl, sigma1_five_mul_prime 29 (by decide) (by decide)]; omega
  · rw [show (155 : ℕ) = 5 * 31 by rfl, sigma1_five_mul_prime 31 (by decide) (by decide)]; omega
  · rw [show (175 : ℕ) = 25 * 7 by rfl, sigma1_25_mul_prime 7 (by decide) (by decide)]; omega
  · rw [show (185 : ℕ) = 5 * 37 by rfl, sigma1_five_mul_prime 37 (by decide) (by decide)]; omega
  · rw [show (205 : ℕ) = 5 * 41 by rfl, sigma1_five_mul_prime 41 (by decide) (by decide)]; omega
  · rw [show (215 : ℕ) = 5 * 43 by rfl, sigma1_five_mul_prime 43 (by decide) (by decide)]; omega
  · rw [show (235 : ℕ) = 5 * 47 by rfl, sigma1_five_mul_prime 47 (by decide) (by decide)]; omega
  · rw [show (245 : ℕ) ^ 2 = 5 ^ 2 * 7 ^ 4 by decide,
        isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 2) (7 ^ 4)),
        sigma1_prime_sq 5 (by decide), sigma1_prime_four 7 (by decide)]; omega
  · rw [show (265 : ℕ) = 5 * 53 by rfl, sigma1_five_mul_prime 53 (by decide) (by decide)]; omega
  · rw [show (275 : ℕ) = 25 * 11 by rfl, sigma1_25_mul_prime 11 (by decide) (by decide)]; omega
  · rw [show (295 : ℕ) = 5 * 59 by rfl, sigma1_five_mul_prime 59 (by decide) (by decide)]; omega
