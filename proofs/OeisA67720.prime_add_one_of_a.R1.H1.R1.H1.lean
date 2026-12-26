import OMAReductions.R_OeisA67720_prime_add_one_of_a_R1_H1_R1

/-!
Finite case elimination for `OeisA67720.prime_add_one_of_a.R1.H1.R1.H1`.
Every odd `k` with `1 < k ≤ 301` either fails `hpf` (via a prime factor
exceeding the square of its cofactor), falls into `k + 1 ∈ {2p, 4p, 8p}`,
fails `16 ∣ (k + 1).totient`, has `k ^ 2 + 1 = 2 * q` semiprime, or fails
`(k ^ 2 + 1).totient = k * (k + 1).totient`.
-/

private lemma prime_of_no_dvd_7 {m : ℕ} (h1 : 1 < m) (hle : m ≤ 100)
    (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) (h5 : ¬ 5 ∣ m) (h7 : ¬ 7 ∣ m) : m.Prime := by
  by_contra hnp
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hd : m.minFac ∣ m := Nat.minFac_dvd m
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : m.minFac ≤ 10 := by nlinarith
  have hge : 2 ≤ m.minFac := hp.two_le
  interval_cases h : m.minFac
  · exact h2 hd
  · exact h3 hd
  · norm_num at hp
  · exact h5 hd
  · norm_num at hp
  · exact h7 hd
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp

private lemma prime_of_no_dvd_17 {m : ℕ} (h1 : 1 < m) (hle : m ≤ 301)
    (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) (h5 : ¬ 5 ∣ m) (h7 : ¬ 7 ∣ m)
    (h11 : ¬ 11 ∣ m) (h13 : ¬ 13 ∣ m) (h17 : ¬ 17 ∣ m) : m.Prime := by
  by_contra hnp
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hd : m.minFac ∣ m := Nat.minFac_dvd m
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : m.minFac ≤ 17 := by nlinarith
  have hge : 2 ≤ m.minFac := hp.two_le
  interval_cases h : m.minFac
  · exact h2 hd
  · exact h3 hd
  · norm_num at hp
  · exact h5 hd
  · norm_num at hp
  · exact h7 hd
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact h11 hd
  · norm_num at hp
  · exact h13 hd
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact h17 hd

private lemma refute_k {k : ℕ}
    (hphi : (k ^ 2 + 1).totient = k * (k + 1).totient)
    (hns : ∀ p q : ℕ, p.Prime → q.Prime → k ^ 2 + 1 ≠ p * q)
    (h16 : 16 ∣ (k + 1).totient)
    (h248 : ∀ p : ℕ, p.Prime → k + 1 ≠ 2 * p ∧ k + 1 ≠ 4 * p ∧ k + 1 ≠ 8 * p)
    (hk : k = 9 ∨ k = 15 ∨ k = 21 ∨ k = 25 ∨ k = 27 ∨ k = 35 ∨ k = 45 ∨ k = 49 ∨
      k = 55 ∨ k = 63 ∨ k = 65 ∨ k = 75 ∨ k = 77 ∨ k = 81 ∨ k = 85 ∨ k = 91 ∨
      k = 95 ∨ k = 99 ∨ k = 105 ∨ k = 115 ∨ k = 117 ∨ k = 119 ∨ k = 121 ∨ k = 125 ∨
      k = 133 ∨ k = 135 ∨ k = 143 ∨ k = 147 ∨ k = 153 ∨ k = 161 ∨ k = 165 ∨ k = 169 ∨
      k = 171 ∨ k = 175 ∨ k = 187 ∨ k = 189 ∨ k = 195 ∨ k = 203 ∨ k = 207 ∨ k = 209 ∨
      k = 217 ∨ k = 221 ∨ k = 225 ∨ k = 231 ∨ k = 243 ∨ k = 245 ∨ k = 247 ∨ k = 253 ∨
      k = 255 ∨ k = 259 ∨ k = 261 ∨ k = 273 ∨ k = 275 ∨ k = 279 ∨ k = 285 ∨ k = 287 ∨
      k = 289 ∨ k = 297 ∨ k = 299 ∨ k = 301) : False := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h248 5 (by norm_num)).1 (by norm_num)
  · exact (h248 2 (by norm_num)).2.2 (by norm_num)
  · exact (h248 11 (by norm_num)).1 (by norm_num)
  · exact (h248 13 (by norm_num)).1 (by norm_num)
  · exact (h248 7 (by norm_num)).2.1 (by norm_num)
  · have h1 : (36 : ℕ).totient = 12 := by
      rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) (3 ^ 2)), Nat.totient_prime_pow_succ Nat.prime_two 1, Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3) 1]
      norm_num
    norm_num at h16; rw [h1] at h16; norm_num at h16
  · exact (h248 23 (by norm_num)).1 (by norm_num)
  · have h1 : (50 : ℕ).totient = 20 := by
      rw [show (50 : ℕ) = 2 * 5 ^ 2 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 (5 ^ 2)), Nat.totient_two, Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 5) 1]
      norm_num
    norm_num at h16; rw [h1] at h16; norm_num at h16
  · exact (h248 7 (by norm_num)).2.2 (by norm_num)
  · have h1 : (64 : ℕ).totient = 32 := by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num, Nat.totient_prime_pow_succ Nat.prime_two 5]
      norm_num
    have h2 : (3970 : ℕ).totient ≤ 1588 := by
      rw [show (3970 : ℕ) = 2 * 5 * 397 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 * 5) 397),
        Nat.totient_mul (by norm_num : Nat.Coprime 2 5),
        Nat.totient_two, Nat.totient_prime (by norm_num : Nat.Prime 5)]
      have := Nat.totient_le 397; omega
    norm_num at hphi; rw [h1] at hphi; omega
  · have h1 : (66 : ℕ).totient = 20 := by
      rw [show (66 : ℕ) = 2 * 3 * 11 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 * 3) 11), Nat.totient_mul (by norm_num : Nat.Coprime 2 3), Nat.totient_two, Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 11)]
    norm_num at h16; rw [h1] at h16; norm_num at h16
  · exact (h248 19 (by norm_num)).2.1 (by norm_num)
  · have h1 : (78 : ℕ).totient = 24 := by
      rw [show (78 : ℕ) = 2 * 3 * 13 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 * 3) 13), Nat.totient_mul (by norm_num : Nat.Coprime 2 3), Nat.totient_two, Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 13)]
    norm_num at h16; rw [h1] at h16; norm_num at h16
  · exact (h248 41 (by norm_num)).1 (by norm_num)
  · exact (h248 43 (by norm_num)).1 (by norm_num)
  · exact (h248 23 (by norm_num)).2.1 (by norm_num)
  · exact hns 2 4513 Nat.prime_two (by norm_num) (by norm_num)
  · have h1 : (100 : ℕ).totient = 40 := by
      rw [show (100 : ℕ) = 2 ^ 2 * 5 ^ 2 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) (5 ^ 2)), Nat.totient_prime_pow_succ Nat.prime_two 1, Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 5) 1]
      norm_num
    norm_num at h16; rw [h1] at h16; norm_num at h16
  · exact (h248 53 (by norm_num)).1 (by norm_num)
  · exact (h248 29 (by norm_num)).2.1 (by norm_num)
  · exact (h248 59 (by norm_num)).1 (by norm_num)
  · have h1 : (120 : ℕ).totient = 32 := by
      rw [show (120 : ℕ) = 2 ^ 3 * 3 * 5 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 3 * 3) 5), Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 3) 3), Nat.totient_prime_pow_succ Nat.prime_two 2, Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 5)]
      norm_num
    have h2 : (14162 : ℕ).totient = 6912 := by
      rw [show (14162 : ℕ) = 2 * 73 * 97 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 * 73) 97), Nat.totient_mul (by norm_num : Nat.Coprime 2 73), Nat.totient_two, Nat.totient_prime (by norm_num : Nat.Prime 73), Nat.totient_prime (by norm_num : Nat.Prime 97)]
    norm_num at hphi; rw [h1, h2] at hphi; norm_num at hphi
  · exact (h248 61 (by norm_num)).1 (by norm_num)
  · have h1 : (126 : ℕ).totient = 36 := by
      rw [show (126 : ℕ) = 2 * 3 ^ 2 * 7 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 * 3 ^ 2) 7), Nat.totient_mul (by norm_num : Nat.Coprime 2 (3 ^ 2)), Nat.totient_two, Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3) 1, Nat.totient_prime (by norm_num : Nat.Prime 7)]
      norm_num
    norm_num at h16; rw [h1] at h16; norm_num at h16
  · exact (h248 67 (by norm_num)).1 (by norm_num)
  · exact (h248 17 (by norm_num)).2.2 (by norm_num)
  · have h1 : (144 : ℕ).totient = 48 := by
      rw [show (144 : ℕ) = 2 ^ 4 * 3 ^ 2 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 4) (3 ^ 2)), Nat.totient_prime_pow_succ Nat.prime_two 3, Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3) 1]
      norm_num
    have h2 : (20450 : ℕ).totient = 8160 := by
      rw [show (20450 : ℕ) = 2 * 5 ^ 2 * 409 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 * 5 ^ 2) 409), Nat.totient_mul (by norm_num : Nat.Coprime 2 (5 ^ 2)), Nat.totient_two, Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 5) 1, Nat.totient_prime (by norm_num : Nat.Prime 409)]
      norm_num
    norm_num at hphi; rw [h1, h2] at hphi; norm_num at hphi
  · exact (h248 37 (by norm_num)).2.1 (by norm_num)
  · have h1 : (154 : ℕ).totient = 60 := by
      rw [show (154 : ℕ) = 2 * 7 * 11 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 * 7) 11), Nat.totient_mul (by norm_num : Nat.Coprime 2 7), Nat.totient_two, Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 11)]
    norm_num at h16; rw [h1] at h16; norm_num at h16
  · have h1 : (162 : ℕ).totient = 54 := by
      rw [show (162 : ℕ) = 2 * 3 ^ 4 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime 2 (3 ^ 4)), Nat.totient_two, Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3) 3]
      norm_num
    norm_num at h16; rw [h1] at h16; norm_num at h16
  · exact (h248 83 (by norm_num)).1 (by norm_num)
  · exact hns 2 14281 Nat.prime_two (by norm_num) (by norm_num)
  · exact (h248 43 (by norm_num)).2.1 (by norm_num)
  · exact hns 2 15313 Nat.prime_two (by norm_num) (by norm_num)
  · exact (h248 47 (by norm_num)).2.1 (by norm_num)
  · have h1 : (190 : ℕ).totient = 72 := by
      rw [show (190 : ℕ) = 2 * 5 * 19 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 * 5) 19), Nat.totient_mul (by norm_num : Nat.Coprime 2 5), Nat.totient_two, Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 19)]
    norm_num at h16; rw [h1] at h16; norm_num at h16
  · have h1 : (196 : ℕ).totient = 84 := by
      rw [show (196 : ℕ) = 2 ^ 2 * 7 ^ 2 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) (7 ^ 2)), Nat.totient_prime_pow_succ Nat.prime_two 1, Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 7) 1]
      norm_num
    norm_num at h16; rw [h1] at h16; norm_num at h16
  · have h1 : (204 : ℕ).totient = 64 := by
      rw [show (204 : ℕ) = 2 ^ 2 * 3 * 17 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2 * 3) 17), Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 3), Nat.totient_prime_pow_succ Nat.prime_two 1, Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 17)]
      norm_num
    have h2 : (41210 : ℕ).totient = 15168 := by
      rw [show (41210 : ℕ) = 2 * 5 * 13 * 317 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 * 5 * 13) 317), Nat.totient_mul (by norm_num : Nat.Coprime (2 * 5) 13), Nat.totient_mul (by norm_num : Nat.Coprime 2 5), Nat.totient_two, Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 317)]
    norm_num at hphi; rw [h1, h2] at hphi; norm_num at hphi
  · have h1 : (208 : ℕ).totient = 96 := by
      rw [show (208 : ℕ) = 2 ^ 4 * 13 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 4) 13),
        Nat.totient_prime_pow_succ Nat.prime_two 3,
        Nat.totient_prime (by norm_num : Nat.Prime 13)]
      norm_num
    have h2 : (42850 : ℕ).totient ≤ 17140 := by
      rw [show (42850 : ℕ) = 2 * 5 ^ 2 * 857 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 * 5 ^ 2) 857),
        Nat.totient_mul (by norm_num : Nat.Coprime 2 (5 ^ 2)),
        Nat.totient_two, Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 5) 1]
      have := Nat.totient_le 857; norm_num; omega
    norm_num at hphi; rw [h1] at hphi; omega
  · exact hns 2 21841 Nat.prime_two (by norm_num) (by norm_num)
  · exact (h248 109 (by norm_num)).1 (by norm_num)
  · have h1 : (222 : ℕ).totient = 72 := by
      rw [show (222 : ℕ) = 2 * 3 * 37 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 * 3) 37), Nat.totient_mul (by norm_num : Nat.Coprime 2 3), Nat.totient_two, Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 37)]
    norm_num at h16; rw [h1] at h16; norm_num at h16
  · exact (h248 113 (by norm_num)).1 (by norm_num)
  · exact (h248 29 (by norm_num)).2.2 (by norm_num)
  · exact (h248 61 (by norm_num)).2.1 (by norm_num)
  · exact hns 2 30013 Nat.prime_two (by norm_num) (by norm_num)
  · exact (h248 31 (by norm_num)).2.2 (by norm_num)
  · exact (h248 127 (by norm_num)).1 (by norm_num)
  · have h1 : (256 : ℕ).totient = 128 := by
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.totient_prime_pow_succ Nat.prime_two 7]
      norm_num
    have h2 : (65026 : ℕ).totient = 28800 := by
      rw [show (65026 : ℕ) = 2 * 13 * 41 * 61 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 * 13 * 41) 61), Nat.totient_mul (by norm_num : Nat.Coprime (2 * 13) 41), Nat.totient_mul (by norm_num : Nat.Coprime 2 13), Nat.totient_two, Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 41), Nat.totient_prime (by norm_num : Nat.Prime 61)]
    norm_num at hphi; rw [h1, h2] at hphi; norm_num at hphi
  · have h1 : (260 : ℕ).totient = 96 := by
      rw [show (260 : ℕ) = 2 ^ 2 * 5 * 13 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2 * 5) 13), Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 5), Nat.totient_prime_pow_succ Nat.prime_two 1, Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 13)]
      norm_num
    have h2 : (67082 : ℕ).totient = 31552 := by
      rw [show (67082 : ℕ) = 2 * 17 * 1973 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 * 17) 1973), Nat.totient_mul (by norm_num : Nat.Coprime 2 17), Nat.totient_two, Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1973)]
    norm_num at hphi; rw [h1, h2] at hphi; norm_num at hphi
  · exact (h248 131 (by norm_num)).1 (by norm_num)
  · exact (h248 137 (by norm_num)).1 (by norm_num)
  · have h1 : (276 : ℕ).totient = 88 := by
      rw [show (276 : ℕ) = 2 ^ 2 * 3 * 23 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2 * 3) 23), Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) 3), Nat.totient_prime_pow_succ Nat.prime_two 1, Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 23)]
      norm_num
    norm_num at h16; rw [h1] at h16; norm_num at h16
  · exact hns 2 38921 Nat.prime_two (by norm_num) (by norm_num)
  · have h1 : (286 : ℕ).totient = 120 := by
      rw [show (286 : ℕ) = 2 * 11 * 13 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 * 11) 13), Nat.totient_mul (by norm_num : Nat.Coprime 2 11), Nat.totient_two, Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 13)]
    norm_num at h16; rw [h1] at h16; norm_num at h16
  · have h1 : (288 : ℕ).totient = 96 := by
      rw [show (288 : ℕ) = 2 ^ 5 * 3 ^ 2 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 5) (3 ^ 2)), Nat.totient_prime_pow_succ Nat.prime_two 4, Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3) 1]
      norm_num
    have h2 : (82370 : ℕ).totient = 32944 := by
      rw [show (82370 : ℕ) = 2 * 5 * 8237 by norm_num, Nat.totient_mul (by norm_num : Nat.Coprime (2 * 5) 8237), Nat.totient_mul (by norm_num : Nat.Coprime 2 5), Nat.totient_two, Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 8237)]
    norm_num at hphi; rw [h1, h2] at hphi; norm_num at hphi
  · exact hns 2 41761 Nat.prime_two (by norm_num) (by norm_num)
  · exact (h248 149 (by norm_num)).1 (by norm_num)
  · exact hns 2 44701 Nat.prime_two (by norm_num) (by norm_num)
  · exact (h248 151 (by norm_num)).1 (by norm_num)

theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R1_H1_R1.H1 := by
  intro k hlo hhi hodd hphi hpf _hnp hns h16 h248
  have h2 : ¬ 2 ∣ k := by rcases hodd with ⟨r, rfl⟩; omega
  have hdvd : ∀ {d m p : ℕ}, k = d * m → ¬ p ∣ k → m % p ≠ 0 :=
    fun h np hm0 => np (h ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hm0) _)
  by_cases h3 : 3 ∣ k
  · rcases h3 with ⟨m, hm⟩
    have hm2 : ¬ 2 ∣ m := fun ⟨r, hr⟩ => h2 ⟨3 * r, by linarith⟩
    by_cases hm3 : 3 ∣ m
    · rcases hm3 with ⟨t, ht⟩
      have hsub : k = 9 ∨ k = 27 ∨ k = 45 ∨ k = 63 ∨ k = 81 ∨ k = 99 ∨ k = 117 ∨
          k = 135 ∨ k = 153 ∨ k = 171 ∨ k = 189 ∨ k = 207 ∨ k = 225 ∨ k = 243 ∨
          k = 261 ∨ k = 279 ∨ k = 297 := by
        have : 1 ≤ t := by omega
        have : t ≤ 33 := by omega
        have : t % 2 = 1 := by omega
        interval_cases t <;> first | (simp [hm, ht]; done) | omega
      rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact refute_k hphi hns h16 h248 (by simp)
    · by_cases hm5 : 5 ∣ m
      · rcases hm5 with ⟨t, ht⟩
        have hsub : k = 15 ∨ k = 75 ∨ k = 105 ∨ k = 165 ∨ k = 195 ∨ k = 255 ∨ k = 285 := by
          have : 1 ≤ t := by omega
          have : t ≤ 19 := by omega
          have : t % 2 = 1 := by omega
          have : t % 3 ≠ 0 := by omega
          interval_cases t <;> first | (simp [hm, ht]; done) | omega
        rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact refute_k hphi hns h16 h248 (by simp)
      · by_cases hm7 : 7 ∣ m
        · rcases hm7 with ⟨t, ht⟩
          have hsub : k = 21 ∨ k = 147 ∨ k = 231 ∨ k = 273 := by
            have : 1 ≤ t := by omega
            have : t ≤ 13 := by omega
            have : t % 2 = 1 := by omega
            have : t % 3 ≠ 0 := by omega
            have : t % 5 ≠ 0 := by omega
            interval_cases t <;> first | (simp [hm, ht]; done) | omega
          rcases hsub with rfl | rfl | rfl | rfl <;>
            exact refute_k hphi hns h16 h248 (by simp)
        · by_cases hm1 : m = 1
          · have := hpf 3 1 (by norm_num) (by omega); omega
          · have hmp : m.Prime := prime_of_no_dvd_7 (by omega) (by omega) hm2 hm3 hm5 hm7
            have : 2 ≤ m := by omega
            have : m ≤ 9 := by have := hpf m 3 hmp (by linarith); omega
            interval_cases m
            · exact hm2 (by norm_num)
            · exact hm3 (by norm_num)
            · exact hm2 (by norm_num)
            · exact hm5 (by norm_num)
            · exact hm2 (by norm_num)
            · exact hm7 (by norm_num)
            · exact hm2 (by norm_num)
            · exact hm3 (by norm_num)
  · by_cases h5 : 5 ∣ k
    · rcases h5 with ⟨m, hm⟩
      have hm2 : ¬ 2 ∣ m := fun ⟨r, hr⟩ => h2 ⟨5 * r, by linarith⟩
      have hm3 : ¬ 3 ∣ m := fun ⟨r, hr⟩ => h3 ⟨5 * r, by linarith⟩
      by_cases hm5 : 5 ∣ m
      · rcases hm5 with ⟨t, ht⟩
        have hsub : k = 25 ∨ k = 125 ∨ k = 175 ∨ k = 275 := by
          have : 1 ≤ t := by omega
          have : t ≤ 11 := by omega
          have : t % 2 = 1 := by omega
          have : t % 3 ≠ 0 := by omega
          interval_cases t <;> first | (simp [hm, ht]; done) | omega
        rcases hsub with rfl | rfl | rfl | rfl <;>
          exact refute_k hphi hns h16 h248 (by simp)
      · by_cases hm7 : 7 ∣ m
        · rcases hm7 with ⟨t, ht⟩
          have hsub : k = 35 ∨ k = 245 := by
            have : 1 ≤ t := by omega
            have : t ≤ 7 := by omega
            have : t % 2 = 1 := by omega
            have : t % 3 ≠ 0 := by omega
            have : t % 5 ≠ 0 := by omega
            interval_cases t <;> first | (simp [hm, ht]; done) | omega
          rcases hsub with rfl | rfl <;>
            exact refute_k hphi hns h16 h248 (by simp)
        · by_cases hm1 : m = 1
          · have := hpf 5 1 (by norm_num) (by omega); omega
          · have hmp : m.Prime := prime_of_no_dvd_7 (by omega) (by omega) hm2 hm3 hm5 hm7
            have hmle : m ≤ 25 := by have := hpf m 5 hmp (by linarith); omega
            have hsub : k = 55 ∨ k = 65 ∨ k = 85 ∨ k = 95 ∨ k = 115 := by
              have : 2 ≤ m := by omega
              interval_cases m
              · exfalso; exact hm2 (by norm_num)
              · exfalso; exact hm3 (by norm_num)
              · exfalso; exact hm2 (by norm_num)
              · exfalso; exact hm5 (by norm_num)
              · exfalso; exact hm2 (by norm_num)
              · exfalso; exact hm7 (by norm_num)
              · exfalso; exact hm2 (by norm_num)
              · exfalso; exact hm3 (by norm_num)
              · exfalso; exact hm2 (by norm_num)
              · simp [hm]
              · exfalso; exact hm2 (by norm_num)
              · simp [hm]
              · exfalso; exact hm2 (by norm_num)
              · exfalso; exact hm3 (by norm_num)
              · exfalso; exact hm2 (by norm_num)
              · simp [hm]
              · exfalso; exact hm2 (by norm_num)
              · simp [hm]
              · exfalso; exact hm2 (by norm_num)
              · exfalso; exact hm3 (by norm_num)
              · exfalso; exact hm2 (by norm_num)
              · simp [hm]
              · exfalso; exact hm2 (by norm_num)
              · exfalso; exact hm5 (by norm_num)
            rcases hsub with rfl | rfl | rfl | rfl | rfl <;>
              exact refute_k hphi hns h16 h248 (by simp)
    · by_cases h7 : 7 ∣ k
      · rcases h7 with ⟨m, hm⟩
        have hsub : m = 1 ∨ k = 49 ∨ k = 77 ∨ k = 91 ∨ k = 119 ∨ k = 133 ∨ k = 161 ∨
            k = 203 ∨ k = 217 ∨ k = 259 ∨ k = 287 ∨ k = 301 := by
          have : 1 ≤ m := by omega
          have : m ≤ 43 := by omega
          have : m % 2 = 1 := by omega
          have : m % 3 ≠ 0 := by omega
          have : m % 5 ≠ 0 := by omega
          interval_cases m <;> first | (simp [hm]; done) | omega
        rcases hsub with hm1 | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have := hpf 7 1 (by norm_num) (by omega); omega
        all_goals exact refute_k hphi hns h16 h248 (by simp)
      · by_cases h11 : 11 ∣ k
        · rcases h11 with ⟨m, hm⟩
          have hsub : m = 1 ∨ k = 121 ∨ k = 143 ∨ k = 187 ∨ k = 209 ∨ k = 253 := by
            have : 1 ≤ m := by omega
            have : m ≤ 27 := by omega
            have : m % 2 = 1 := by omega
            have : m % 3 ≠ 0 := by omega
            have : m % 5 ≠ 0 := by omega
            have : m % 7 ≠ 0 := by omega
            interval_cases m <;> first | (simp [hm]; done) | omega
          rcases hsub with hm1 | rfl | rfl | rfl | rfl | rfl
          · have := hpf 11 1 (by norm_num) (by omega); omega
          all_goals exact refute_k hphi hns h16 h248 (by simp)
        · by_cases h13 : 13 ∣ k
          · rcases h13 with ⟨m, hm⟩
            have hsub : m = 1 ∨ k = 169 ∨ k = 221 ∨ k = 247 ∨ k = 299 := by
              have : 1 ≤ m := by omega
              have : m ≤ 23 := by omega
              have : m % 2 ≠ 0 := hdvd hm h2
              have : m % 3 ≠ 0 := hdvd hm h3
              have : m % 5 ≠ 0 := hdvd hm h5
              have : m % 7 ≠ 0 := hdvd hm h7
              have : m % 11 ≠ 0 := hdvd hm h11
              interval_cases m <;> first | (simp [hm]; done) | omega
            rcases hsub with hm1 | rfl | rfl | rfl | rfl
            · have := hpf 13 1 (by norm_num) (by omega); omega
            all_goals exact refute_k hphi hns h16 h248 (by simp)
          · by_cases h17 : 17 ∣ k
            · rcases h17 with ⟨m, hm⟩
              have hsub : m = 1 ∨ k = 289 := by
                have : 1 ≤ m := by omega
                have : m ≤ 17 := by omega
                interval_cases m
                · left; rfl
                · exfalso; exact h2 ⟨17, by rw [hm]⟩
                · exfalso; exact h3 ⟨17, by rw [hm]⟩
                · exfalso; exact h2 ⟨34, by rw [hm]⟩
                · exfalso; exact h5 ⟨17, by rw [hm]⟩
                · exfalso; exact h2 ⟨51, by rw [hm]⟩
                · exfalso; exact h7 ⟨17, by rw [hm]⟩
                · exfalso; exact h2 ⟨68, by rw [hm]⟩
                · exfalso; exact h3 ⟨51, by rw [hm]⟩
                · exfalso; exact h2 ⟨85, by rw [hm]⟩
                · exfalso; exact h11 ⟨17, by rw [hm]⟩
                · exfalso; exact h2 ⟨102, by rw [hm]⟩
                · exfalso; exact h13 ⟨17, by rw [hm]⟩
                · exfalso; exact h2 ⟨119, by rw [hm]⟩
                · exfalso; exact h3 ⟨85, by rw [hm]⟩
                · exfalso; exact h2 ⟨136, by rw [hm]⟩
                · right; rw [hm]
              rcases hsub with hm1 | rfl
              · have := hpf 17 1 (by norm_num) (by omega); omega
              · exact refute_k hphi hns h16 h248 (by simp)
            · have hk : k.Prime := prime_of_no_dvd_17 hlo hhi h2 h3 h5 h7 h11 h13 h17
              have := hpf k 1 hk (by simp); omega
