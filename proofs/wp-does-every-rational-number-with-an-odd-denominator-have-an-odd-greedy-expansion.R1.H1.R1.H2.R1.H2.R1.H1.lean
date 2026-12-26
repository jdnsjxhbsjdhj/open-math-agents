import OMAReductions.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1_H2_R1_H2_R1

open OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1_H2_R1

private lemma gh_dvd_succ_of_mod {x m : ℕ} (hm : 0 < m) (h : x % m = m - 1) : m ∣ x + 1 := by
  have hd := Nat.div_add_mod x m
  refine ⟨x / m + 1, ?_⟩
  rw [Nat.mul_add, mul_one]
  omega

private lemma gh_mod_crt {x a b : ℕ} (hcop : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b)
    (h1 : x % a = a - 1) (h2 : x % b = b - 1) : x % (a * b) = a * b - 1 := by
  have hdvd : a * b ∣ x + 1 := hcop.mul_dvd_of_dvd_of_dvd (gh_dvd_succ_of_mod ha h1) (gh_dvd_succ_of_mod hb h2)
  obtain ⟨_ | k, hk⟩ := hdvd
  · simp at hk
  · have hab : 0 < a * b := Nat.mul_pos ha hb
    have hx : x = (a * b) * k + (a * b - 1) := by rw [Nat.mul_succ] at hk; omega
    rw [hx, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma gh_not_dvd_of_mod_pred {x p : ℕ} (hp : 1 < p) (hm : x % p = p - 1) : ¬ p ∣ x := by
  intro hd
  have := Nat.mod_eq_zero_of_dvd hd
  omega

private lemma gh_dvd_succ_of_mul_dvd {x a b : ℕ} (hcop : Nat.Coprime a b) (ha : 0 < a)
    (h : a ∣ b * (x + 1)) : x % a = a - 1 := by
  have hdvd : a ∣ x + 1 := hcop.dvd_of_dvd_mul_left h
  obtain ⟨_ | k, hk⟩ := hdvd
  · simp at hk
  · have hx : x = a * k + (a - 1) := by rw [Nat.mul_succ] at hk; omega
    rw [hx, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma gh_dvd_succ_half {x n : ℕ} (hn : 0 < n) (h : x % (2 * n) = 2 * n - 1) : n ∣ x + 1 :=
  dvd_trans (dvd_mul_left n 2) (gh_dvd_succ_of_mod (by omega) h)

private lemma gh_adv_mul {x y n : ℕ} (hy : y = x * ((x + (n + 1)) / n)) (hdvd : n ∣ x + 1) :
    n * y = x * (x + (n + 1)) := by
  have hdvd' : n ∣ x + (n + 1) := by
    have : x + (n + 1) = (x + 1) + n := by omega
    rw [this]; exact dvd_add hdvd (dvd_refl n)
  rw [hy]
  calc n * (x * ((x + (n + 1)) / n)) = x * (n * ((x + (n + 1)) / n)) := by ring
    _ = x * (x + (n + 1)) := by rw [Nat.mul_div_cancel' hdvd']

private lemma gh_adv_succ_mul {x y n : ℕ} (hy : y = x * ((x + (n + 1)) / n)) (hdvd : n ∣ x + 1) :
    n * (y + 1) = (x + 1) * (x + n) := by
  have hm := gh_adv_mul hy hdvd
  linarith

private lemma gh_adv_odd {x y n : ℕ} (hy : y = x * ((x + (n + 1)) / n)) (hn : 0 < n) (h : x % (2 * n) = 2 * n - 1) :
    y % 2 = 1 := by
  have h2n : 2 * n ∣ x + 1 := gh_dvd_succ_of_mod (by omega) h
  obtain ⟨k, hk⟩ := h2n
  have h1 : x % 2 = 1 := by
    have : x + 1 = 2 * (n * k) := by linarith
    omega
  have h2 : (x + (n + 1)) / n % 2 = 1 := by
    have hnum : x + (n + 1) = n * (2 * k + 1) := by linarith
    rw [hnum, Nat.mul_div_cancel_left _ hn]
    omega
  rw [hy, Nat.mul_mod, h1, h2]

private lemma gh_adv_mod_four {x y n : ℕ} (hy : y = x * ((x + (n + 1)) / n)) (hn : n % 2 = 1) (h : x % (2 * n) = 2 * n - 1) :
    y % 4 = 3 := by
  have h2n : 2 * n ∣ x + 1 := gh_dvd_succ_of_mod (by omega) h
  have hn_dvd : n ∣ x + 1 := dvd_trans (dvd_mul_left n 2) h2n
  have h2_x1 : 2 ∣ x + 1 := dvd_trans (dvd_mul_right 2 n) h2n
  have hm := gh_adv_succ_mul hy hn_dvd
  have h4 : 4 ∣ n * (y + 1) := hm ▸ mul_dvd_mul h2_x1 (by omega : 2 ∣ x + n)
  have hcop : Nat.Coprime 4 n := by
    have h2 : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    simpa [show (4 : ℕ) = 2 ^ 2 by decide] using h2.pow_left 2
  have : 4 ∣ y + 1 := hcop.dvd_of_dvd_mul_left h4
  omega

private lemma gh_adv_mod_eight {x y n : ℕ} (hy : y = x * ((x + (n + 1)) / n)) (hn : n % 4 = 3) (h : x % (2 * n) = 2 * n - 1) :
    y % 8 = 7 := by
  have h2n : 2 * n ∣ x + 1 := gh_dvd_succ_of_mod (by omega) h
  have hn_dvd : n ∣ x + 1 := dvd_trans (dvd_mul_left n 2) h2n
  have h2_x1 : 2 ∣ x + 1 := dvd_trans (dvd_mul_right 2 n) h2n
  have hm := gh_adv_succ_mul hy hn_dvd
  have h8 : 8 ∣ n * (y + 1) := by
    rw [hm]
    have hx : x % 4 = 1 ∨ x % 4 = 3 := by omega
    rcases hx with hx | hx
    · exact mul_dvd_mul (by omega : 2 ∣ x + 1) (by omega : 4 ∣ x + n)
    · exact mul_dvd_mul (by omega : 4 ∣ x + 1) (by omega : 2 ∣ x + n)
  have hcop : Nat.Coprime 8 n := by
    have h2 : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    simpa [show (8 : ℕ) = 2 ^ 3 by decide] using h2.pow_left 3
  have : 8 ∣ y + 1 := hcop.dvd_of_dvd_mul_left h8
  omega

private lemma gh_adv_mod_inv {p x y n inv : ℕ} (hy : y = x * ((x + (n + 1)) / n))
    (hdvd : n ∣ x + 1) (hinv : (n * inv) % p = 1) :
    y % p = (x % p * (x % p + (n + 1)) * inv) % p := by
  have hm := gh_adv_mul hy hdvd
  have h1 : (inv * (n * y)) % p = y % p := by
    rw [← mul_assoc, mul_comm inv n, Nat.mul_mod, hinv, one_mul, Nat.mod_mod]
  have h2 : (inv * (x * (x + (n + 1)))) % p = (x % p * (x % p + (n + 1)) * inv) % p := by
    rw [mul_comm inv]
    simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
  rw [← h1, hm, h2]

private lemma gh_x8_mod_16 {x5 x6 x7 x8 : ℕ}
    (e6 : x6 = x5 * ((x5 + 6) / 5)) (e7 : x7 = x6 * ((x6 + 7) / 6)) (e8 : x8 = x7 * ((x7 + 8) / 7))
    (h5 : x5 % 10 = 9) (h6 : x6 % 12 = 11) (h7 : x7 % 14 = 13) :
    x8 % 16 = 15 := by
  have hx6_16 : x6 % 16 = 11 ∨ x6 % 16 = 15 := by
    have hm6 : 5 * (x6 + 1) = (x5 + 1) * (x5 + 5) := gh_adv_succ_mul e6 (by omega)
    have hx5_4 : x5 % 4 = 1 ∨ x5 % 4 = 3 := by omega
    rcases hx5_4 with h | h
    · obtain ⟨k, hk⟩ : ∃ k, x5 = 4 * k + 1 := ⟨x5 / 4, by omega⟩
      have : 5 * (x6 + 1) = 16 * (k * k + 2 * k) + 12 := by rw [hm6, hk]; ring
      omega
    · have : 16 ∣ 5 * (x6 + 1) := hm6 ▸ mul_dvd_mul (by omega : 4 ∣ x5 + 1) (by omega : 4 ∣ x5 + 5)
      omega
  have hx7_8 : x7 % 8 = 1 ∨ x7 % 8 = 7 := by
    have hm7 : 6 * (x7 + 1) = (x6 + 1) * (x6 + 6) := gh_adv_succ_mul e7 (by omega)
    rcases hx6_16 with h | h
    · obtain ⟨k, hk⟩ : ∃ k, x6 = 16 * k + 11 := ⟨x6 / 16, by omega⟩
      have : 6 * (x7 + 1) = 16 * (16 * k * k + 29 * k + 12) + 12 := by rw [hm7, hk]; ring
      omega
    · have : 16 ∣ 6 * (x7 + 1) := hm7 ▸ dvd_mul_of_dvd_left (by omega : 16 ∣ x6 + 1) _
      omega
  have hm8 : 7 * (x8 + 1) = (x7 + 1) * (x7 + 7) := gh_adv_succ_mul e8 (by omega)
  have h16 : 16 ∣ 7 * (x8 + 1) := by
    rw [hm8]
    rcases hx7_8 with h | h
    · exact mul_dvd_mul (by omega : 2 ∣ x7 + 1) (by omega : 8 ∣ x7 + 7)
    · exact mul_dvd_mul (by omega : 8 ∣ x7 + 1) (by omega : 2 ∣ x7 + 7)
  omega

private lemma gh_x8_mod_27 {den x3 x4 x5 x6 x7 x8 : ℕ}
    (e3 : x3 = den * ((den + 3) / 2)) (e4 : x4 = x3 * ((x3 + 4) / 3))
    (e5 : x5 = x4 * ((x4 + 5) / 4)) (e6 : x6 = x5 * ((x5 + 6) / 5))
    (e7 : x7 = x6 * ((x6 + 7) / 6)) (e8 : x8 = x7 * ((x7 + 8) / 7))
    (h2 : den % 4 = 3) (h9 : den % 9 = 8)
    (h3 : x3 % 6 = 5) (h4 : x4 % 8 = 7) (h5 : x5 % 10 = 9) (h6 : x6 % 12 = 11) (h7 : x7 % 14 = 13) :
    x8 % 27 = 26 := by
  have hx3_9 : x3 % 9 = 8 := by
    have hm3 : 2 * (x3 + 1) = (den + 1) * (den + 2) := gh_adv_succ_mul e3 (by omega)
    have : 9 ∣ 2 * (x3 + 1) := hm3 ▸ dvd_mul_of_dvd_left (by omega : 9 ∣ den + 1) _
    omega
  have hx4_3 : x4 % 3 = 2 := by
    have hm4 : 3 * (x4 + 1) = (x3 + 1) * (x3 + 3) := gh_adv_succ_mul e4 (by omega)
    have : 9 ∣ 3 * (x4 + 1) := hm4 ▸ dvd_mul_of_dvd_left (by omega : 9 ∣ x3 + 1) _
    omega
  have hx5_27 : x5 % 27 = 17 ∨ x5 % 27 = 26 := by
    have hm5 : 4 * (x5 + 1) = (x4 + 1) * (x4 + 4) := gh_adv_succ_mul e5 (by omega)
    have hx4_9 : x4 % 9 = 2 ∨ x4 % 9 = 5 ∨ x4 % 9 = 8 := by omega
    rcases hx4_9 with h | h | h
    · obtain ⟨k, hk⟩ : ∃ k, x4 = 9 * k + 2 := ⟨x4 / 9, by omega⟩
      have : 4 * (x5 + 1) = 27 * (3 * k * k + 3 * k) + 18 := by rw [hm5, hk]; ring
      omega
    · have : 27 ∣ 4 * (x5 + 1) := hm5 ▸ mul_dvd_mul (by omega : 3 ∣ x4 + 1) (by omega : 9 ∣ x4 + 4)
      omega
    · have : 27 ∣ 4 * (x5 + 1) := hm5 ▸ mul_dvd_mul (by omega : 9 ∣ x4 + 1) (by omega : 3 ∣ x4 + 4)
      omega
  have hx6_27 : x6 % 27 = 8 ∨ x6 % 27 = 26 := by
    have hm6 : 5 * (x6 + 1) = (x5 + 1) * (x5 + 5) := gh_adv_succ_mul e6 (by omega)
    rcases hx5_27 with h | h
    · obtain ⟨k, hk⟩ : ∃ k, x5 = 27 * k + 17 := ⟨x5 / 27, by omega⟩
      have : 5 * (x6 + 1) = 27 * (27 * k * k + 40 * k + 14) + 18 := by rw [hm6, hk]; ring
      omega
    · have : 27 ∣ 5 * (x6 + 1) := hm6 ▸ dvd_mul_of_dvd_left (by omega : 27 ∣ x5 + 1) _
      omega
  have hx7_9 : x7 % 9 = 2 ∨ x7 % 9 = 8 := by
    have hm7 : 6 * (x7 + 1) = (x6 + 1) * (x6 + 6) := gh_adv_succ_mul e7 (by omega)
    rcases hx6_27 with h | h
    · obtain ⟨k, hk⟩ : ∃ k, x6 = 27 * k + 8 := ⟨x6 / 27, by omega⟩
      have : 6 * (x7 + 1) = 27 * (27 * k * k + 23 * k + 4) + 18 := by rw [hm7, hk]; ring
      omega
    · have : 27 ∣ 6 * (x7 + 1) := hm7 ▸ dvd_mul_of_dvd_left (by omega : 27 ∣ x6 + 1) _
      omega
  have hm8 : 7 * (x8 + 1) = (x7 + 1) * (x7 + 7) := gh_adv_succ_mul e8 (by omega)
  have h27 : 27 ∣ 7 * (x8 + 1) := by
    rw [hm8]
    rcases hx7_9 with h | h
    · exact mul_dvd_mul (by omega : 3 ∣ x7 + 1) (by omega : 9 ∣ x7 + 7)
    · exact mul_dvd_mul (by omega : 9 ∣ x7 + 1) (by omega : 3 ∣ x7 + 7)
  omega

private lemma gh_mod5_x6_to_x9 :
    ∀ x : Fin 5,
      let s := fun (n inv y : ℕ) => (y * (y + (n + 1)) * inv) % 5
      let y := s 8 2 (s 7 3 (s 6 1 x.val))
      y = 0 ∨ y = 4 := by decide

private lemma gh_mod11_den_to_x11 :
    ∀ x : Fin 11,
      let s := fun (n inv y : ℕ) => (y * (y + (n + 1)) * inv) % 11
      let y := s 10 10 (s 9 5 (s 8 7 (s 7 8 (s 6 2 (s 5 9 (s 4 3 (s 3 4 (s 2 6 x.val))))))))
      y = 0 ∨ y = 10 := by decide

private lemma gh_mod13_den_to_x13 :
    ∀ x : Fin 13,
      let s := fun (n inv y : ℕ) => (y * (y + (n + 1)) * inv) % 13
      let y := s 12 12 (s 11 6 (s 10 4 (s 9 3 (s 8 5 (s 7 2 (s 6 11 (s 5 8 (s 4 10 (s 3 9 (s 2 7 x.val))))))))))
      y = 0 ∨ y = 12 := by decide

private lemma gh_mod7_x8_to_x14 :
    ∀ x : Fin 7,
      let s := fun (n inv y : ℕ) => (y * (y + (n + 1)) * inv) % 7
      let y := s 13 6 (s 12 3 (s 11 2 (s 10 5 (s 9 4 (s 8 1 x.val)))))
      y = 0 ∨ y = 6 := by decide


private lemma gh_final {x15 : ℕ} (hx15_odd : x15 % 2 = 1) (hx15_3 : x15 % 3 = 2)
    (h5x15 : 5 ∣ x15) :
    ∃ index : ℕ, (((fun value : ℚ => value - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1 / (choice : ℚ) ≤ value} : ℕ) : ℚ))^[index]) ((3 : ℚ) / (x15 / 5 : ℕ))).num.natAbs < 2 := by
  set D := x15 / 5 with hD_def
  have hD_eq : 5 * D = x15 := Nat.mul_div_cancel' h5x15
  have hD_odd : D % 2 = 1 := by omega
  have hD_3 : D % 3 = 1 := by omega
  have hD_pos : 0 < D := by omega
  obtain ⟨k, hk⟩ : ∃ k, D = 6 * k + 1 := ⟨D / 6, by omega⟩
  set c := (D + 2) / 3 with hc_def
  have hc_eq : c = 2 * k + 1 := by omega
  have hc_odd : Odd c := ⟨k, hc_eq⟩
  have hbal1 : 3 * c = D + 2 := by omega
  set e := (D * c + 1) / 2 with he_def
  have he_val : e = 6 * k ^ 2 + 4 * k + 1 := by
    rw [he_def, hk, hc_eq]
    have hexp : (6 * k + 1) * (2 * k + 1) = 12 * k ^ 2 + 8 * k + 1 := by ring
    omega
  have he_odd : Odd e := ⟨3 * k ^ 2 + 2 * k, by rw [he_val]; ring⟩
  have hbal2 : 2 * e = D * c + 1 := by
    rw [he_val, hk, hc_eq]; ring
  have step1 := raw_step 3 D c 2 hD_pos hc_odd hbal1 (by decide)
  have step2 := raw_step 2 (D * c) e 1 (Nat.mul_pos hD_pos (by omega)) he_odd hbal2 (by decide)
  refine prepend step1 ?_
  rw [show (((2 : ℕ) : ℚ) / ((D : ℚ) * (c : ℚ))) = (((2 : ℕ) : ℚ)) / (((D * c : ℕ)) : ℚ) by push_cast; ring]
  refine prepend step2 ?_
  rw [show (((1 : ℕ) : ℚ) / (((D * c : ℕ) : ℚ) * (e : ℚ))) = (((1 : ℕ) : ℚ)) / ((((D * c) * e : ℕ)) : ℚ) by push_cast; ring]
  exact reached_unit _ 1 ((D * c) * e)
    (Nat.mul_pos (Nat.mul_pos hD_pos (by omega)) (by omega)) (one_dvd _)


set_option maxHeartbeats 3200000 in
private lemma gh_main
    {den x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : ℕ}
    (_large : 6 < den) (fourClass : den % 4 = 3) (nineClass : den % 9 = 8)
    (fiveClass : den % 5 = 1 ∨ den % 5 = 3 ∨ den % 5 = 4)
    (sevenClass : den % 7 = 1 ∨ den % 7 = 3 ∨ den % 7 = 5 ∨ den % 7 = 6)
    (e3 : x3 = den * ((den + 3) / 2)) (e4 : x4 = x3 * ((x3 + 4) / 3))
    (e5 : x5 = x4 * ((x4 + 5) / 4)) (e6 : x6 = x5 * ((x5 + 6) / 5))
    (e7 : x7 = x6 * ((x6 + 7) / 6)) (e8 : x8 = x7 * ((x7 + 8) / 7))
    (e9 : x9 = x8 * ((x8 + 9) / 8)) (e10 : x10 = x9 * ((x9 + 10) / 9))
    (e11 : x11 = x10 * ((x10 + 11) / 10)) (e12 : x12 = x11 * ((x11 + 12) / 11))
    (e13 : x13 = x12 * ((x12 + 13) / 12)) (e14 : x14 = x13 * ((x13 + 14) / 13))
    (e15 : x15 = x14 * ((x14 + 15) / 14))
    (hnot5 : ¬ 5 ∣ x10) (hnot11 : ¬ 11 ∣ x11) (hnot13 : ¬ 13 ∣ x13)
    (hnot7 : ¬ 7 ∣ x14) (h5x15 : 5 ∣ x15) :
    ∃ index : ℕ, (((fun value : ℚ => value - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1 / (choice : ℚ) ≤ value} : ℕ) : ℚ))^[index]) ((3 : ℚ) / (x15 / 5 : ℕ))).num.natAbs < 2 := by
  have threeClass : den % 3 ≠ 0 := by
    have h3 : den % 3 = 2 := by
      rw [← Nat.mod_mod_of_dvd den (by decide : 3 ∣ 9), nineClass]
    rw [h3]; decide
  have hnot5' : ¬ (den % 5 = 0 ∨ den % 5 = 2) := by rcases fiveClass with h | h | h <;> simp [h]
  have hnot9 : ¬ (den % 9 ≠ 7 ∧ den % 9 ≠ 8) := by simp [nineClass]
  have hnot7a : ¬ (den % 7 = 0 ∨ den % 7 = 4) := by rcases sevenClass with h | h | h | h <;> simp [h]
  have hnot7b : den % 7 ≠ 2 := by rcases sevenClass with h | h | h | h <;> simp [h]
  obtain ⟨h3r, h4r, rest⟩ := residue_profile den fourClass threeClass
  rw [if_neg hnot5'] at rest
  obtain ⟨h5r, rest⟩ := rest
  rw [if_neg hnot9] at rest
  obtain ⟨h6r, rest⟩ := rest
  rw [if_neg hnot7a, if_neg hnot7b] at rest
  have h3 : x3 % 6 = 5 := by rw [e3]; exact h3r
  have h4 : x4 % 8 = 7 := by rw [e4, e3]; exact h4r
  have h5 : x5 % 10 = 9 := by rw [e5, e4, e3]; exact h5r
  have h6 : x6 % 12 = 11 := by rw [e6, e5, e4, e3]; exact h6r
  have h7 : x7 % 14 = 13 := by rw [e7, e6, e5, e4, e3]; exact rest
  clear h3r h4r h5r h6r rest threeClass hnot5' hnot9 hnot7a hnot7b
  have hx8_16 : x8 % 16 = 15 := gh_x8_mod_16 e6 e7 e8 h5 h6 h7
  have hx8_27 : x8 % 27 = 26 := gh_x8_mod_27 e3 e4 e5 e6 e7 e8 fourClass nineClass h3 h4 h5 h6 h7
  have hx9_odd : x9 % 2 = 1 := gh_adv_odd e9 (by decide) hx8_16
  have hx9_27 : x9 % 27 = 26 := gh_dvd_succ_of_mul_dvd (by decide) (by decide) ((gh_adv_succ_mul e9 (gh_dvd_succ_half (by decide : 0 < 8) hx8_16)) ▸ dvd_mul_of_dvd_left (gh_dvd_succ_of_mod (by decide) hx8_27) _)
  have hx9_18 : x9 % 18 = 17 := gh_mod_crt (a := 2) (b := 9) (by decide) (by decide) (by decide) hx9_odd (by omega)
  have hx10_4 : x10 % 4 = 3 := gh_adv_mod_four e10 (by decide) hx9_18
  have hx10_3 : x10 % 3 = 2 := by
    have hm := gh_adv_succ_mul e10 (gh_dvd_succ_half (by decide : 0 < 9) hx9_18)
    have h27 : 27 ∣ 9 * (x10 + 1) := hm ▸ dvd_mul_of_dvd_left (gh_dvd_succ_of_mod (by decide) hx9_27) _
    have h3 : 3 ∣ x10 + 1 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 9)).mp (by simpa using h27)
    exact gh_dvd_succ_of_mul_dvd (b := 1) (by decide) (by decide) (by simpa using h3)
  have hx9_m5 : x9 % 5 = 0 ∨ x9 % 5 = 4 := by
    have m7 := gh_adv_mod_inv (p := 5) (inv := 1) e7 (gh_dvd_succ_half (by decide : 0 < 6) h6) (by decide)
    have m8 := gh_adv_mod_inv (p := 5) (inv := 3) e8 (gh_dvd_succ_half (by decide : 0 < 7) h7) (by decide)
    have m9 := gh_adv_mod_inv (p := 5) (inv := 2) e9 (gh_dvd_succ_half (by decide : 0 < 8) hx8_16) (by decide)
    have hz := gh_mod5_x6_to_x9 ⟨x6 % 5, Nat.mod_lt _ (by decide)⟩
    dsimp only at hz
    rwa [← m7, ← m8, ← m9] at hz
  have hx10_5 : x10 % 5 = 4 := by
    rcases hx9_m5 with hx9_0 | hx9_4
    · exfalso
      exact hnot5 ((Nat.dvd_of_mod_eq_zero hx9_0).trans (e10 ▸ Nat.dvd_mul_right x9 _))
    · exact gh_dvd_succ_of_mul_dvd (by decide) (by decide) ((gh_adv_succ_mul e10 (gh_dvd_succ_half (by decide : 0 < 9) hx9_18)) ▸ dvd_mul_of_dvd_left (gh_dvd_succ_of_mod (by decide) hx9_4) _)
  have hx10_20 : x10 % 20 = 19 := gh_mod_crt (a := 4) (b := 5) (by decide) (by decide) (by decide) hx10_4 hx10_5
  have hx11_odd : x11 % 2 = 1 := gh_adv_odd e11 (by decide) hx10_20
  have hx11_3 : x11 % 3 = 2 := gh_dvd_succ_of_mul_dvd (by decide) (by decide) ((gh_adv_succ_mul e11 (gh_dvd_succ_half (by decide : 0 < 10) hx10_20)) ▸ dvd_mul_of_dvd_left (gh_dvd_succ_of_mod (by decide) hx10_3) _)
  have hx11_m11 : x11 % 11 = 0 ∨ x11 % 11 = 10 := by
    have m3 := gh_adv_mod_inv (p := 11) (inv := 6) e3 (gh_dvd_succ_half (by decide : 0 < 2) fourClass) (by decide)
    have m4 := gh_adv_mod_inv (p := 11) (inv := 4) e4 (gh_dvd_succ_half (by decide : 0 < 3) h3) (by decide)
    have m5 := gh_adv_mod_inv (p := 11) (inv := 3) e5 (gh_dvd_succ_half (by decide : 0 < 4) h4) (by decide)
    have m6 := gh_adv_mod_inv (p := 11) (inv := 9) e6 (gh_dvd_succ_half (by decide : 0 < 5) h5) (by decide)
    have m7 := gh_adv_mod_inv (p := 11) (inv := 2) e7 (gh_dvd_succ_half (by decide : 0 < 6) h6) (by decide)
    have m8 := gh_adv_mod_inv (p := 11) (inv := 8) e8 (gh_dvd_succ_half (by decide : 0 < 7) h7) (by decide)
    have m9 := gh_adv_mod_inv (p := 11) (inv := 7) e9 (gh_dvd_succ_half (by decide : 0 < 8) hx8_16) (by decide)
    have m10 := gh_adv_mod_inv (p := 11) (inv := 5) e10 (gh_dvd_succ_half (by decide : 0 < 9) hx9_18) (by decide)
    have m11 := gh_adv_mod_inv (p := 11) (inv := 10) e11 (gh_dvd_succ_half (by decide : 0 < 10) hx10_20) (by decide)
    have hz := gh_mod11_den_to_x11 ⟨den % 11, Nat.mod_lt _ (by decide)⟩
    dsimp only at hz
    rwa [← m3, ← m4, ← m5, ← m6, ← m7, ← m8, ← m9, ← m10, ← m11] at hz
  have hx11_10 : x11 % 11 = 10 := by
    rcases hx11_m11 with h0 | h10
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hnot11
    · exact h10
  have hx11_22 : x11 % 22 = 21 := gh_mod_crt (a := 2) (b := 11) (by decide) (by decide) (by decide) hx11_odd hx11_10
  have hx12_8 : x12 % 8 = 7 := gh_adv_mod_eight e12 (by decide) hx11_22
  have hx12_3 : x12 % 3 = 2 := gh_dvd_succ_of_mul_dvd (by decide) (by decide) ((gh_adv_succ_mul e12 (gh_dvd_succ_half (by decide : 0 < 11) hx11_22)) ▸ dvd_mul_of_dvd_left (gh_dvd_succ_of_mod (by decide) hx11_3) _)
  have hx12_24 : x12 % 24 = 23 := gh_mod_crt (a := 8) (b := 3) (by decide) (by decide) (by decide) hx12_8 hx12_3
  have hx13_odd : x13 % 2 = 1 := gh_adv_odd e13 (by decide) hx12_24
  have hx13_m13 : x13 % 13 = 0 ∨ x13 % 13 = 12 := by
    have m3 := gh_adv_mod_inv (p := 13) (inv := 7) e3 (gh_dvd_succ_half (by decide : 0 < 2) fourClass) (by decide)
    have m4 := gh_adv_mod_inv (p := 13) (inv := 9) e4 (gh_dvd_succ_half (by decide : 0 < 3) h3) (by decide)
    have m5 := gh_adv_mod_inv (p := 13) (inv := 10) e5 (gh_dvd_succ_half (by decide : 0 < 4) h4) (by decide)
    have m6 := gh_adv_mod_inv (p := 13) (inv := 8) e6 (gh_dvd_succ_half (by decide : 0 < 5) h5) (by decide)
    have m7 := gh_adv_mod_inv (p := 13) (inv := 11) e7 (gh_dvd_succ_half (by decide : 0 < 6) h6) (by decide)
    have m8 := gh_adv_mod_inv (p := 13) (inv := 2) e8 (gh_dvd_succ_half (by decide : 0 < 7) h7) (by decide)
    have m9 := gh_adv_mod_inv (p := 13) (inv := 5) e9 (gh_dvd_succ_half (by decide : 0 < 8) hx8_16) (by decide)
    have m10 := gh_adv_mod_inv (p := 13) (inv := 3) e10 (gh_dvd_succ_half (by decide : 0 < 9) hx9_18) (by decide)
    have m11 := gh_adv_mod_inv (p := 13) (inv := 4) e11 (gh_dvd_succ_half (by decide : 0 < 10) hx10_20) (by decide)
    have m12 := gh_adv_mod_inv (p := 13) (inv := 6) e12 (gh_dvd_succ_half (by decide : 0 < 11) hx11_22) (by decide)
    have m13 := gh_adv_mod_inv (p := 13) (inv := 12) e13 (gh_dvd_succ_half (by decide : 0 < 12) hx12_24) (by decide)
    have hz := gh_mod13_den_to_x13 ⟨den % 13, Nat.mod_lt _ (by decide)⟩
    dsimp only at hz
    rwa [← m3, ← m4, ← m5, ← m6, ← m7, ← m8, ← m9, ← m10, ← m11, ← m12, ← m13] at hz
  have hx13_12 : x13 % 13 = 12 := by
    rcases hx13_m13 with h0 | h12
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hnot13
    · exact h12
  have hx13_26 : x13 % 26 = 25 := gh_mod_crt (a := 2) (b := 13) (by decide) (by decide) (by decide) hx13_odd hx13_12
  have hx14_4 : x14 % 4 = 3 := gh_adv_mod_four e14 (by decide) hx13_26
  have hx14_m7 : x14 % 7 = 0 ∨ x14 % 7 = 6 := by
    have m9 := gh_adv_mod_inv (p := 7) (inv := 1) e9 (gh_dvd_succ_half (by decide : 0 < 8) hx8_16) (by decide)
    have m10 := gh_adv_mod_inv (p := 7) (inv := 4) e10 (gh_dvd_succ_half (by decide : 0 < 9) hx9_18) (by decide)
    have m11 := gh_adv_mod_inv (p := 7) (inv := 5) e11 (gh_dvd_succ_half (by decide : 0 < 10) hx10_20) (by decide)
    have m12 := gh_adv_mod_inv (p := 7) (inv := 2) e12 (gh_dvd_succ_half (by decide : 0 < 11) hx11_22) (by decide)
    have m13 := gh_adv_mod_inv (p := 7) (inv := 3) e13 (gh_dvd_succ_half (by decide : 0 < 12) hx12_24) (by decide)
    have m14 := gh_adv_mod_inv (p := 7) (inv := 6) e14 (gh_dvd_succ_half (by decide : 0 < 13) hx13_26) (by decide)
    have hz := gh_mod7_x8_to_x14 ⟨x8 % 7, Nat.mod_lt _ (by decide)⟩
    dsimp only at hz
    rwa [← m9, ← m10, ← m11, ← m12, ← m13, ← m14] at hz
  have hx14_6 : x14 % 7 = 6 := by
    rcases hx14_m7 with h0 | h6
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hnot7
    · exact h6
  have hx14_28 : x14 % 28 = 27 := gh_mod_crt (a := 4) (b := 7) (by decide) (by decide) (by decide) hx14_4 hx14_6
  have hx15_odd : x15 % 2 = 1 := gh_adv_odd e15 (by decide) hx14_28
  -- mod 3 chain: x11 % 9 = 8, x12 % 9 = 8, then x13, x14, x15 ≡ 2 (mod 3)
  have hx11_9 : x11 % 9 = 8 := by
    have hm := gh_adv_succ_mul e11 (gh_dvd_succ_half (by decide : 0 < 10) hx10_20)
    have h3_10 : 3 ∣ x10 + 10 := by
      have h1 : 3 ∣ x10 + 1 := gh_dvd_succ_of_mod (by decide) hx10_3
      have h2 : x10 + 10 = (x10 + 1) + 9 := by ring
      rw [h2]; exact dvd_add h1 (by decide : 3 ∣ 9)
    have h9 : 9 ∣ 10 * (x11 + 1) := hm ▸ mul_dvd_mul (gh_dvd_succ_of_mod (by decide) hx10_3) h3_10
    exact gh_dvd_succ_of_mul_dvd (by decide) (by decide) h9
  have hx12_9 : x12 % 9 = 8 := by
    have hm := gh_adv_succ_mul e12 (gh_dvd_succ_half (by decide : 0 < 11) hx11_22)
    have h9 : 9 ∣ 11 * (x12 + 1) := hm ▸ dvd_mul_of_dvd_left (gh_dvd_succ_of_mod (by decide) hx11_9) _
    exact gh_dvd_succ_of_mul_dvd (by decide) (by decide) h9
  have hx13_3 : x13 % 3 = 2 := by
    have hm := gh_adv_succ_mul e13 (gh_dvd_succ_half (by decide : 0 < 12) hx12_24)
    have h9 : 9 ∣ 12 * (x13 + 1) := hm ▸ dvd_mul_of_dvd_left (gh_dvd_succ_of_mod (by decide) hx12_9) _
    have h9' : 3 * 3 ∣ 3 * (4 * (x13 + 1)) := by rw [show 3 * (4 * (x13 + 1)) = 12 * (x13 + 1) by ring]; exact h9
    have h3 : 3 ∣ 4 * (x13 + 1) := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp h9'
    exact gh_dvd_succ_of_mul_dvd (by decide) (by decide) h3
  have hx14_3 : x14 % 3 = 2 :=
    gh_dvd_succ_of_mul_dvd (by decide) (by decide) ((gh_adv_succ_mul e14 (gh_dvd_succ_half (by decide : 0 < 13) hx13_26)) ▸ dvd_mul_of_dvd_left (gh_dvd_succ_of_mod (by decide) hx13_3) _)
  have hx15_3 : x15 % 3 = 2 :=
    gh_dvd_succ_of_mul_dvd (by decide) (by decide) ((gh_adv_succ_mul e15 (gh_dvd_succ_half (by decide : 0 < 14) hx14_28)) ▸ dvd_mul_of_dvd_left (gh_dvd_succ_of_mod (by decide) hx14_3) _)
  exact gh_final hx15_odd hx15_3 h5x15

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1_H2_R1_H2_R1.H1]
  intro den large fourClass nineClass fiveClass sevenClass hnot5 hnot11 hnot13 hnot7 h5x15
  exact gh_main large fourClass nineClass fiveClass sevenClass
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hnot5 hnot11 hnot13 hnot7 h5x15
