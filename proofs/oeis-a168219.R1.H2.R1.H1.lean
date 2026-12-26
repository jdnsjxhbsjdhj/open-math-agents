import OMAReductions.R_oeis_a168219_R1_H2_R1

-- Step oeis-a168219.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a168219.R1.H2.R1
-- Credit: @justinehler

private abbrev P : ℕ := 280944641

private lemma zmod_mul {a b c : ℕ} (h : (a * b) % P = c) :
    (a : ZMod P) * (b : ZMod P) = (c : ZMod P) := by
  rw [← Nat.cast_mul, ← ZMod.natCast_mod, h]

private lemma zmod_sq {a c : ℕ} (h : (a * a) % P = c) :
    (a : ZMod P) ^ 2 = (c : ZMod P) := by
  rw [sq]; exact zmod_mul h

private lemma zmod_pow5 {a b c d : ℕ}
    (h1 : (a * a) % P = b) (h2 : (b * b) % P = c) (h3 : (c * a) % P = d) :
    (a : ZMod P) ^ 5 = (d : ZMod P) := by
  calc (a : ZMod P) ^ 5 = ((a : ZMod P) ^ 2) ^ 2 * a := by ring
    _ = (b : ZMod P) ^ 2 * a := by rw [zmod_sq h1]
    _ = (c : ZMod P) * a := by rw [zmod_sq h2]
    _ = d := zmod_mul h3

private lemma zmod_pow19 {a b c d e f g : ℕ}
    (h1 : (a * a) % P = b) (h2 : (b * b) % P = c) (h3 : (c * c) % P = d)
    (h4 : (d * d) % P = e) (h5 : (e * b) % P = f) (h6 : (f * a) % P = g) :
    (a : ZMod P) ^ 19 = (g : ZMod P) := by
  have hb : (a : ZMod P) ^ 2 = b := zmod_sq h1
  have he : (a : ZMod P) ^ 16 = e := by
    calc (a : ZMod P) ^ 16 = ((((a : ZMod P) ^ 2) ^ 2) ^ 2) ^ 2 := by ring
      _ = (((b : ZMod P) ^ 2) ^ 2) ^ 2 := by rw [hb]
      _ = ((c : ZMod P) ^ 2) ^ 2 := by rw [zmod_sq h2]
      _ = (d : ZMod P) ^ 2 := by rw [zmod_sq h3]
      _ = e := zmod_sq h4
  calc (a : ZMod P) ^ 19 = (a : ZMod P) ^ 16 * (a : ZMod P) ^ 2 * a := by ring
    _ = (e : ZMod P) * b * a := by rw [he, hb]
    _ = (f : ZMod P) * a := by rw [zmod_mul h5]
    _ = g := zmod_mul h6

private lemma zmod_ne_one {a : ℕ} (h1 : 1 < a) (h2 : a < P) : (a : ZMod P) ≠ 1 := by
  intro h
  have hm : a % P = 1 % P := (ZMod.natCast_eq_natCast_iff' a 1 P).mp h
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by norm_num [P] : 1 < P)] at hm
  omega

private lemma prime_P : P.Prime := by
  have h3_2_12 : (3 : ZMod P) ^ (2 ^ 12) = (107636141 : ZMod P) := by
    have s1 : (3 : ZMod P) ^ 2 = (9 : ZMod P) := zmod_sq (by norm_num [P])
    have s2 : (9 : ZMod P) ^ 2 = (81 : ZMod P) := zmod_sq (by norm_num [P])
    have s3 : (81 : ZMod P) ^ 2 = (6561 : ZMod P) := zmod_sq (by norm_num [P])
    have s4 : (6561 : ZMod P) ^ 2 = (43046721 : ZMod P) := zmod_sq (by norm_num [P])
    have s5 : (43046721 : ZMod P) ^ 2 = (81934884 : ZMod P) := zmod_sq (by norm_num [P])
    have s6 : (81934884 : ZMod P) ^ 2 = (185513752 : ZMod P) := zmod_sq (by norm_num [P])
    have s7 : (185513752 : ZMod P) ^ 2 = (10429368 : ZMod P) := zmod_sq (by norm_num [P])
    have s8 : (10429368 : ZMod P) ^ 2 = (65891300 : ZMod P) := zmod_sq (by norm_num [P])
    have s9 : (65891300 : ZMod P) ^ 2 = (279770277 : ZMod P) := zmod_sq (by norm_num [P])
    have s10 : (279770277 : ZMod P) ^ 2 = (254506468 : ZMod P) := zmod_sq (by norm_num [P])
    have s11 : (254506468 : ZMod P) ^ 2 = (210112697 : ZMod P) := zmod_sq (by norm_num [P])
    have s12 : (210112697 : ZMod P) ^ 2 = (107636141 : ZMod P) := zmod_sq (by norm_num [P])
    have step : ∀ k : ℕ, ∀ x : ZMod P, x ^ (2 ^ (k + 1)) = (x ^ 2) ^ (2 ^ k) := by
      intro k x; rw [← pow_mul, pow_succ', mul_comm]
    rw [step 11, s1, step 10, s2, step 9, s3, step 8, s4, step 7, s5, step 6, s6,
        step 5, s7, step 4, s8, step 3, s9, step 2, s10, step 1, s11, step 0, s12]
    norm_num

  have h_2_12_5 : (3 : ZMod P) ^ (2 ^ 12 * 5) = (219819711 : ZMod P) := by
    rw [pow_mul, h3_2_12]
    exact zmod_pow5 (b := 213686722) (c := 59650830) (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
  have h_2_12_5_19 : (3 : ZMod P) ^ (2 ^ 12 * 5 * 19) = (32980982 : ZMod P) := by
    rw [pow_mul, h_2_12_5]
    exact zmod_pow19 (b := 133752872) (c := 23708241) (d := 86013560) (e := 102213107) (f := 243695737)
      (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
      (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
  have h_2_12_5_19_2 : (3 : ZMod P) ^ (2 ^ 12 * 5 * 19 ^ 2) = (273698518 : ZMod P) := by
    have heq : 2 ^ 12 * 5 * 19 ^ 2 = (2 ^ 12 * 5 * 19) * 19 := by ring
    rw [heq, pow_mul, h_2_12_5_19]
    exact zmod_pow19 (b := 7449702) (c := 255505664) (d := 179384361) (e := 178082236) (f := 224531214)
      (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
      (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
  have h_2_12_5_19_3 : (3 : ZMod P) ^ (2 ^ 12 * 5 * 19 ^ 3) = (280944640 : ZMod P) := by
    have heq : 2 ^ 12 * 5 * 19 ^ 3 = (2 ^ 12 * 5 * 19 ^ 2) * 19 := by ring
    rw [heq, pow_mul, h_2_12_5_19_2]
    exact zmod_pow19 (b := 273629998) (c := 61951486) (d := 191239350) (e := 36772368) (f := 216998058)
      (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
      (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
  have h_q19 : (3 : ZMod P) ^ (2 ^ 13 * 5 * 19 ^ 2) = (273629998 : ZMod P) := by
    have heq : 2 ^ 13 * 5 * 19 ^ 2 = (2 ^ 12 * 5 * 19 ^ 2) * 2 := by ring
    rw [heq, pow_mul, h_2_12_5_19_2]
    exact zmod_sq (by norm_num [P])
  have h_2_13 : (3 : ZMod P) ^ (2 ^ 13) = (213686722 : ZMod P) := by
    have heq : 2 ^ 13 = 2 ^ 12 * 2 := by ring
    rw [heq, pow_mul, h3_2_12]
    exact zmod_sq (by norm_num [P])
  have h_2_13_19 : (3 : ZMod P) ^ (2 ^ 13 * 19) = (116821861 : ZMod P) := by
    rw [pow_mul, h_2_13]
    exact zmod_pow19 (b := 59650830) (c := 47772495) (d := 190946957) (e := 257258518) (f := 111953164)
      (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
      (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
  have h_2_13_19_2 : (3 : ZMod P) ^ (2 ^ 13 * 19 ^ 2) = (143716225 : ZMod P) := by
    have heq : 2 ^ 13 * 19 ^ 2 = (2 ^ 13 * 19) * 19 := by ring
    rw [heq, pow_mul, h_2_13_19]
    exact zmod_pow19 (b := 240772440) (c := 155016509) (d := 14671396) (e := 190661692) (f := 98048814)
      (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
      (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
  have h_q5 : (3 : ZMod P) ^ (2 ^ 13 * 19 ^ 3) = (129486051 : ZMod P) := by
    have heq : 2 ^ 13 * 19 ^ 3 = (2 ^ 13 * 19 ^ 2) * 19 := by ring
    rw [heq, pow_mul, h_2_13_19_2]
    exact zmod_pow19 (b := 64640305) (c := 191095655) (d := 256555007) (e := 44257580) (f := 151372948)
      (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
      (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
  have h_full : (3 : ZMod P) ^ (P - 1) = 1 := by
    have heq : P - 1 = (2 ^ 12 * 5 * 19 ^ 3) * 2 := by norm_num [P]
    rw [heq, pow_mul, h_2_12_5_19_3]
    simpa using zmod_sq (a := 280944640) (c := 1) (by norm_num [P])

  refine lucas_primality P (3 : ZMod P) h_full ?_
  intro q hq hdvd
  have hfac : P - 1 = 2 ^ 13 * 5 * 19 ^ 3 := by norm_num [P]
  rw [hfac] at hdvd ⊢
  have hcases : q = 2 ∨ q = 5 ∨ q = 19 := by
    rcases hq.dvd_mul.mp hdvd with h1 | h19
    · rcases hq.dvd_mul.mp h1 with h2 | h5
      · left
        exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
      · right; left
        exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5
    · right; right
      exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h19)
  rcases hcases with rfl | rfl | rfl
  · have heq : 2 ^ 13 * 5 * 19 ^ 3 / 2 = 2 ^ 12 * 5 * 19 ^ 3 := by norm_num
    rw [heq, h_2_12_5_19_3]
    exact zmod_ne_one (by norm_num) (by norm_num [P])
  · have heq : 2 ^ 13 * 5 * 19 ^ 3 / 5 = 2 ^ 13 * 19 ^ 3 := by norm_num
    rw [heq, h_q5]
    exact zmod_ne_one (by norm_num) (by norm_num [P])
  · have heq : 2 ^ 13 * 5 * 19 ^ 3 / 19 = 2 ^ 13 * 5 * 19 ^ 2 := by norm_num
    rw [heq, h_q19]
    exact zmod_ne_one (by norm_num) (by norm_num [P])

theorem OMA.solution : OMA.R_oeis_a168219_R1_H2_R1.H1 := by
  intro n hn _
  refine ⟨304, by omega, ?_⟩
  change (1 + 10 * 304 ^ 3).Prime
  have hval : 1 + 10 * 304 ^ 3 = P := by norm_num [P]
  rw [hval]
  exact prime_P
