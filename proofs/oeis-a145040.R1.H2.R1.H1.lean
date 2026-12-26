import OMAReductions.R_oeis_a145040_R1_H2_R1

open OMA.S_oeis_a145040

private def sq1 (m a : ℕ) : ℕ := a * a % m
private def sq4 (m a : ℕ) : ℕ := sq1 m (sq1 m (sq1 m (sq1 m a)))
private def sq16 (m a : ℕ) : ℕ := sq4 m (sq4 m (sq4 m (sq4 m a)))

private theorem step1 {m k a b : ℕ} (h : 5 ^ (2 ^ k) % m = a)
    (hs : sq1 m a = b) : 5 ^ (2 ^ (k + 1)) % m = b := by
  rw [show 2 ^ (k + 1) = 2 ^ k * 2 by ring, pow_mul, Nat.pow_mod, h, sq]
  exact hs

private theorem step4 {m k a b : ℕ} (h : 5 ^ (2 ^ k) % m = a)
    (hs : sq4 m a = b) : 5 ^ (2 ^ (k + 4)) % m = b := by
  have h1 := step1 h (hs := rfl)
  have h2 := step1 h1 (hs := rfl)
  have h3 := step1 h2 (hs := rfl)
  have h4 := step1 h3 (hs := rfl)
  exact hs ▸ h4

private theorem step16 {m k a b : ℕ} (h : 5 ^ (2 ^ k) % m = a)
    (hs : sq16 m a = b) : 5 ^ (2 ^ (k + 16)) % m = b := by
  have h1 := step4 h (hs := rfl)
  have h2 := step4 h1 (hs := rfl)
  have h3 := step4 h2 (hs := rfl)
  have h4 := step4 h3 (hs := rfl)
  exact hs ▸ h4

private theorem dvd_M_of_mod {n q : ℕ} (hq : 1 < q) (hm : 2 ^ n % q = 1) : q ∣ M n := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hmod : 2 ^ n ≡ 1 [MOD q] := by
    unfold Nat.ModEq
    rw [hm, Nat.mod_eq_of_lt hq]
  exact (Nat.modEq_iff_dvd' h1).mp hmod.symm

private theorem pow2_mod_split3 {n m p1 p2 p3 r1 r2 r3 : ℕ} (hn : n = p1 + p2 + p3)
    (h1 : 2 ^ p1 % m = r1) (h2 : 2 ^ p2 % m = r2) (h3 : 2 ^ p3 % m = r3)
    (hr : r1 * r2 % m * r3 % m = 1) : 2 ^ n % m = 1 := by
  rw [hn, pow_add, pow_add, Nat.mul_mod, Nat.mul_mod (2 ^ p1) (2 ^ p2), h1, h2, h3]
  simpa using hr

private theorem pow_two_pow_eq_of_cong {n m : ℕ}
    (h : 5 ^ M (n - 1) ≡ 1 [MOD m]) : 5 ^ (2 ^ (n - 1)) % m = 5 % m := by
  have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
  have hexp : 2 ^ (n - 1) = M (n - 1) + 1 := by
    unfold M; omega
  rw [hexp, pow_succ]
  have hm : 5 ^ M (n - 1) * 5 ≡ 1 * 5 [MOD m] := h.mul_right 5
  simpa [Nat.ModEq] using hm

private theorem finish {n m k a : ℕ} (hk : k = n - 1) (hdvd : m ∣ M n)
    (hcong : 5 ^ M (n - 1) ≡ 1 [MOD M n]) (h : 5 ^ (2 ^ k) % m = a)
    (hne : a ≠ 5 % m) : False := by
  have heq : 5 ^ (2 ^ k) % m = 5 % m := by
    rw [hk]
    exact pow_two_pow_eq_of_cong (hcong.of_dvd hdvd)
  exact hne (h.symm.trans heq)

private theorem even_impossible {n : ℕ} (hn : 1 < n) (hev : n % 2 = 0)
    (h : 5 ^ M (n - 1) ≡ 1 [MOD M n]) : False := by
  have h3dvd : 3 ∣ M n := by
    have h2 : 2 ^ n % 3 = 1 := by
      have hk : n = 2 * (n / 2) := by omega
      rw [hk, pow_mul]
      simp [Nat.pow_mod]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    exact (Nat.modEq_iff_dvd' h1).mp (by unfold Nat.ModEq; omega)
  have hi : 5 ^ (2 ^ (n - 1)) % 3 = 5 % 3 := pow_two_pow_eq_of_cong (h.of_dvd h3dvd)
  have h2e : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  rw [h2e, pow_mul, Nat.pow_mod] at hi
  rw [show 5 ^ 2 % 3 = 1 by decide, one_pow] at hi
  omega

private theorem mod3_impossible {n : ℕ} (hn : 1 < n) (h3 : n % 3 = 0)
    (h : 5 ^ M (n - 1) ≡ 1 [MOD M n]) : False := by
  have h7dvd : 7 ∣ M n := by
    have h2 : 2 ^ n % 7 = 1 := by
      have hk : n = 3 * (n / 3) := by omega
      rw [hk, pow_mul]
      simp [Nat.pow_mod]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    exact (Nat.modEq_iff_dvd' h1).mp (by unfold Nat.ModEq; omega)
  have hi : 5 ^ (2 ^ (n - 1)) % 7 = 5 % 7 := pow_two_pow_eq_of_cong (h.of_dvd h7dvd)
  have hcyc : ∀ k : ℕ, 5 ^ (2 ^ (k + 1)) % 7 = 2 ∨ 5 ^ (2 ^ (k + 1)) % 7 = 4 := by
    intro k
    induction k with
    | zero => right; decide
    | succ k ih =>
      have : 5 ^ (2 ^ (k + 2)) % 7 = (5 ^ (2 ^ (k + 1)) % 7) ^ 2 % 7 := by
        rw [show 2 ^ (k + 2) = 2 ^ (k + 1) * 2 by ring, pow_mul, Nat.pow_mod]
      rw [this]
      rcases ih with h2 | h4
      · rw [h2]; right; decide
      · rw [h4]; left; decide
  have hk : n - 1 = (n - 2) + 1 := by omega
  rw [hk] at hi
  rcases hcyc (n - 2) with h2 | h4 <;> omega

private def isHit (n : ℕ) : Bool :=
  n == 5 || n == 13 || n == 17 || n == 61 || n == 89

private theorem inSeq_of_isHit {n : ℕ} (h : isHit n = true) : InSeq n := by
  unfold isHit at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((rfl | rfl) | rfl) | rfl) | rfl)
  · exact ⟨by norm_num, lucas_lehmer_sufficiency 5 (by decide) (by norm_num), by norm_num⟩
  · exact ⟨by norm_num, lucas_lehmer_sufficiency 13 (by decide) (by norm_num), by norm_num⟩
  · exact ⟨by norm_num, lucas_lehmer_sufficiency 17 (by decide) (by norm_num), by norm_num⟩
  · exact ⟨by norm_num, lucas_lehmer_sufficiency 61 (by decide) (by norm_num), by norm_num⟩
  · exact ⟨by norm_num, lucas_lehmer_sufficiency 89 (by decide) (by norm_num), by norm_num⟩

private theorem bad_7 (hcong : 5 ^ M (7 - 1) ≡ 1 [MOD M 7]) : False := by
  have hdvd : 127 ∣ M 7 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 127 = 5 := by decide
  have h := step4 h (b := 94) (by decide)
  have h := step1 h (b := 73) (by decide)
  have h := step1 h (b := 122) (by decide)
  exact finish (n := 7) (by rfl) hdvd hcong h (by decide)

private theorem bad_11 (hcong : 5 ^ M (11 - 1) ≡ 1 [MOD M 11]) : False := by
  have hdvd : 2047 ∣ M 11 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 2047 = 5 := by decide
  have h := step4 h (b := 1084) (by decide)
  have h := step4 h (b := 1669) (by decide)
  have h := step1 h (b := 1641) (by decide)
  have h := step1 h (b := 1076) (by decide)
  exact finish (n := 11) (by rfl) hdvd hcong h (by decide)

private theorem bad_19 (hcong : 5 ^ M (19 - 1) ≡ 1 [MOD M 19]) : False := by
  have hdvd : 524287 ∣ M 19 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 524287 = 5 := by decide
  have h := step16 h (b := 441157) (by decide)
  have h := step1 h (b := 494240) (by decide)
  have h := step1 h (b := 524282) (by decide)
  exact finish (n := 19) (by rfl) hdvd hcong h (by decide)

private theorem bad_23 (hcong : 5 ^ M (23 - 1) ≡ 1 [MOD M 23]) : False := by
  have hdvd : 47 ∣ M 23 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 47 = 5 := by decide
  have h := step16 h (b := 7) (by decide)
  have h := step4 h (b := 21) (by decide)
  have h := step1 h (b := 18) (by decide)
  have h := step1 h (b := 42) (by decide)
  exact finish (n := 23) (by rfl) hdvd hcong h (by decide)

private theorem bad_25 (hcong : 5 ^ M (25 - 1) ≡ 1 [MOD M 25]) : False := by
  have hdvd : 601 ∣ M 25 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 601 = 5 := by decide
  have h := step16 h (b := 24) (by decide)
  have h := step4 h (b := 24) (by decide)
  have h := step4 h (b := 24) (by decide)
  exact finish (n := 25) (by rfl) hdvd hcong h (by decide)

private theorem bad_29 (hcong : 5 ^ M (29 - 1) ≡ 1 [MOD M 29]) : False := by
  have hdvd : 233 ∣ M 29 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 233 = 5 := by decide
  have h := step16 h (b := 148) (by decide)
  have h := step4 h (b := 23) (by decide)
  have h := step4 h (b := 135) (by decide)
  have h := step4 h (b := 19) (by decide)
  exact finish (n := 29) (by rfl) hdvd hcong h (by decide)

private theorem bad_31 (hcong : 5 ^ M (31 - 1) ≡ 1 [MOD M 31]) : False := by
  have hm : M 31 = 2147483647 := by
    unfold M; norm_num
  have hdvd : 2147483647 ∣ M 31 := by rw [hm]
  have h : 5 ^ (2 ^ 0) % 2147483647 = 5 := by decide
  have h := step16 h (b := 241538311) (by decide)
  have h := step4 h (b := 1786353027) (by decide)
  have h := step4 h (b := 780729395) (by decide)
  have h := step4 h (b := 479583087) (by decide)
  have h := step1 h (b := 2041534867) (by decide)
  have h := step1 h (b := 2147483642) (by decide)
  exact finish (n := 31) (by rfl) hdvd hcong h (by decide)

private theorem bad_35 (hcong : 5 ^ M (35 - 1) ≡ 1 [MOD M 35]) : False := by
  have hdvd : 127 ∣ M 35 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 127 = 5 := by decide
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step1 h (b := 100) (by decide)
  have h := step1 h (b := 94) (by decide)
  exact finish (n := 35) (by rfl) hdvd hcong h (by decide)

private theorem bad_37 (hcong : 5 ^ M (37 - 1) ≡ 1 [MOD M 37]) : False := by
  have hdvd : 223 ∣ M 37 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 223 = 5 := by decide
  have h := step16 h (b := 72) (by decide)
  have h := step16 h (b := 148) (by decide)
  have h := step4 h (b := 218) (by decide)
  exact finish (n := 37) (by rfl) hdvd hcong h (by decide)

private theorem bad_41 (hcong : 5 ^ M (41 - 1) ≡ 1 [MOD M 41]) : False := by
  have hdvd : 13367 ∣ M 41 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 13367 = 5 := by decide
  have h := step16 h (b := 11954) (by decide)
  have h := step16 h (b := 6764) (by decide)
  have h := step4 h (b := 12498) (by decide)
  have h := step4 h (b := 7195) (by decide)
  exact finish (n := 41) (by rfl) hdvd hcong h (by decide)

private theorem bad_43 (hcong : 5 ^ M (43 - 1) ≡ 1 [MOD M 43]) : False := by
  have hdvd : 431 ∣ M 43 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 431 = 5 := by decide
  have h := step16 h (b := 120) (by decide)
  have h := step16 h (b := 357) (by decide)
  have h := step4 h (b := 90) (by decide)
  have h := step4 h (b := 135) (by decide)
  have h := step1 h (b := 123) (by decide)
  have h := step1 h (b := 44) (by decide)
  exact finish (n := 43) (by rfl) hdvd hcong h (by decide)

private theorem bad_47 (hcong : 5 ^ M (47 - 1) ≡ 1 [MOD M 47]) : False := by
  have hdvd : 2351 ∣ M 47 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 2351 = 5 := by decide
  have h := step16 h (b := 1104) (by decide)
  have h := step16 h (b := 38) (by decide)
  have h := step4 h (b := 276) (by decide)
  have h := step4 h (b := 1947) (by decide)
  have h := step4 h (b := 2245) (by decide)
  have h := step1 h (b := 1832) (by decide)
  have h := step1 h (b := 1347) (by decide)
  exact finish (n := 47) (by rfl) hdvd hcong h (by decide)

private theorem bad_49 (hcong : 5 ^ M (49 - 1) ≡ 1 [MOD M 49]) : False := by
  have hdvd : 127 ∣ M 49 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 127 = 5 := by decide
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  exact finish (n := 49) (by rfl) hdvd hcong h (by decide)

private theorem bad_53 (hcong : 5 ^ M (53 - 1) ≡ 1 [MOD M 53]) : False := by
  have hdvd : 6361 ∣ M 53 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 6361 = 5 := by decide
  have h := step16 h (b := 1394) (by decide)
  have h := step16 h (b := 648) (by decide)
  have h := step16 h (b := 1671) (by decide)
  have h := step4 h (b := 6356) (by decide)
  exact finish (n := 53) (by rfl) hdvd hcong h (by decide)

private theorem bad_55 (hcong : 5 ^ M (55 - 1) ≡ 1 [MOD M 55]) : False := by
  have hdvd : 2047 ∣ M 55 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 2047 = 5 := by decide
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 625) (by decide)
  have h := step16 h (b := 1669) (by decide)
  have h := step4 h (b := 625) (by decide)
  have h := step1 h (b := 1695) (by decide)
  have h := step1 h (b := 1084) (by decide)
  exact finish (n := 55) (by rfl) hdvd hcong h (by decide)

private theorem bad_59 (hcong : 5 ^ M (59 - 1) ≡ 1 [MOD M 59]) : False := by
  have hdvd : 179951 ∣ M 59 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 179951 = 5 := by decide
  have h := step16 h (b := 36755) (by decide)
  have h := step16 h (b := 116454) (by decide)
  have h := step16 h (b := 39090) (by decide)
  have h := step4 h (b := 20839) (by decide)
  have h := step4 h (b := 6724) (by decide)
  have h := step1 h (b := 44475) (by decide)
  have h := step1 h (b := 4233) (by decide)
  exact finish (n := 59) (by rfl) hdvd hcong h (by decide)

private theorem bad_65 (hcong : 5 ^ M (65 - 1) ≡ 1 [MOD M 65]) : False := by
  have hdvd : 8191 ∣ M 65 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 8191 = 5 := by decide
  have h := step16 h (b := 4150) (by decide)
  have h := step16 h (b := 4621) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 4150) (by decide)
  exact finish (n := 65) (by rfl) hdvd hcong h (by decide)

private theorem bad_67 (hcong : 5 ^ M (67 - 1) ≡ 1 [MOD M 67]) : False := by
  have hm : M 67 = 147573952589676412927 := by
    unfold M; norm_num
  have hdvd : 147573952589676412927 ∣ M 67 := by rw [hm]
  have h : 5 ^ (2 ^ 0) % 147573952589676412927 = 5 := by decide
  have h := step16 h (b := 99029087341011456725) (by decide)
  have h := step16 h (b := 8938804209525029693) (by decide)
  have h := step16 h (b := 55596119651652195834) (by decide)
  have h := step16 h (b := 145044230938494486169) (by decide)
  have h := step1 h (b := 141372326279074101135) (by decide)
  have h := step1 h (b := 142347767336109451110) (by decide)
  exact finish (n := 67) (by rfl) hdvd hcong h (by decide)

private theorem bad_71 (hcong : 5 ^ M (71 - 1) ≡ 1 [MOD M 71]) : False := by
  have hdvd : 228479 ∣ M 71 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 228479 = 5 := by decide
  have h := step16 h (b := 201015) (by decide)
  have h := step16 h (b := 214574) (by decide)
  have h := step16 h (b := 220141) (by decide)
  have h := step16 h (b := 174173) (by decide)
  have h := step4 h (b := 67127) (by decide)
  have h := step1 h (b := 199770) (by decide)
  have h := step1 h (b := 82928) (by decide)
  exact finish (n := 71) (by rfl) hdvd hcong h (by decide)

private theorem bad_73 (hcong : 5 ^ M (73 - 1) ≡ 1 [MOD M 73]) : False := by
  have hdvd : 2298041 ∣ M 73 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 2298041 = 5 := by decide
  have h := step16 h (b := 270923) (by decide)
  have h := step16 h (b := 185761) (by decide)
  have h := step16 h (b := 1334244) (by decide)
  have h := step16 h (b := 3618) (by decide)
  have h := step4 h (b := 57000) (by decide)
  have h := step4 h (b := 1430319) (by decide)
  exact finish (n := 73) (by rfl) hdvd hcong h (by decide)

private theorem bad_77 (hcong : 5 ^ M (77 - 1) ≡ 1 [MOD M 77]) : False := by
  have hdvd : 127 ∣ M 77 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 127 = 5 := by decide
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step4 h (b := 117) (by decide)
  have h := step4 h (b := 122) (by decide)
  have h := step4 h (b := 94) (by decide)
  exact finish (n := 77) (by rfl) hdvd hcong h (by decide)

private theorem bad_79 (hcong : 5 ^ M (79 - 1) ≡ 1 [MOD M 79]) : False := by
  have hdvd : 2687 ∣ M 79 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 2687 = 5 := by decide
  have h := step16 h (b := 1928) (by decide)
  have h := step16 h (b := 2677) (by decide)
  have h := step16 h (b := 1416) (by decide)
  have h := step16 h (b := 289) (by decide)
  have h := step4 h (b := 2124) (by decide)
  have h := step4 h (b := 578) (by decide)
  have h := step4 h (b := 1116) (by decide)
  have h := step1 h (b := 1375) (by decide)
  have h := step1 h (b := 1664) (by decide)
  exact finish (n := 79) (by rfl) hdvd hcong h (by decide)

private theorem bad_83 (hcong : 5 ^ M (83 - 1) ≡ 1 [MOD M 83]) : False := by
  have hdvd : 167 ∣ M 83 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 167 = 5 := by decide
  have h := step16 h (b := 47) (by decide)
  have h := step16 h (b := 16) (by decide)
  have h := step16 h (b := 127) (by decide)
  have h := step16 h (b := 132) (by decide)
  have h := step16 h (b := 65) (by decide)
  have h := step1 h (b := 50) (by decide)
  have h := step1 h (b := 162) (by decide)
  exact finish (n := 83) (by rfl) hdvd hcong h (by decide)

private theorem bad_85 (hcong : 5 ^ M (85 - 1) ≡ 1 [MOD M 85]) : False := by
  have hdvd : 131071 ∣ M 85 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 131071 = 5 := by decide
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step4 h (b := 13123) (by decide)
  exact finish (n := 85) (by rfl) hdvd hcong h (by decide)

private theorem bad_91 (hcong : 5 ^ M (91 - 1) ≡ 1 [MOD M 91]) : False := by
  have hdvd : 127 ∣ M 91 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 127 = 5 := by decide
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step4 h (b := 122) (by decide)
  have h := step4 h (b := 94) (by decide)
  have h := step1 h (b := 73) (by decide)
  have h := step1 h (b := 122) (by decide)
  exact finish (n := 91) (by rfl) hdvd hcong h (by decide)

private theorem bad_95 (hcong : 5 ^ M (95 - 1) ≡ 1 [MOD M 95]) : False := by
  have hdvd : 524287 ∣ M 95 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 524287 = 5 := by decide
  have h := step16 h (b := 441157) (by decide)
  have h := step16 h (b := 515019) (by decide)
  have h := step16 h (b := 402839) (by decide)
  have h := step16 h (b := 163006) (by decide)
  have h := step16 h (b := 366976) (by decide)
  have h := step4 h (b := 402839) (by decide)
  have h := step4 h (b := 441157) (by decide)
  have h := step4 h (b := 625) (by decide)
  have h := step1 h (b := 390625) (by decide)
  have h := step1 h (b := 450719) (by decide)
  exact finish (n := 95) (by rfl) hdvd hcong h (by decide)

private theorem bad_97 (hcong : 5 ^ M (97 - 1) ≡ 1 [MOD M 97]) : False := by
  have hdvd : 11447 ∣ M 97 := by
    exact dvd_M_of_mod (by decide) (by norm_num)
  have h : 5 ^ (2 ^ 0) % 11447 = 5 := by decide
  have h := step16 h (b := 6213) (by decide)
  have h := step16 h (b := 4570) (by decide)
  have h := step16 h (b := 8971) (by decide)
  have h := step16 h (b := 11114) (by decide)
  have h := step16 h (b := 11392) (by decide)
  have h := step16 h (b := 2985) (by decide)
  exact finish (n := 97) (by rfl) hdvd hcong h (by decide)

private theorem bad_101 (hcong : 5 ^ M (101 - 1) ≡ 1 [MOD M 101]) : False := by
  have hm : M 101 = 2535301200456458802993406410751 := by
    unfold M; norm_num
  have hdvd : 2535301200456458802993406410751 ∣ M 101 := by rw [hm]
  have h : 5 ^ (2 ^ 0) % 2535301200456458802993406410751 = 5 := by decide
  have h := step16 h (b := 1445247225077701234479708147155) (by decide)
  have h := step16 h (b := 1718666211214588264582724044925) (by decide)
  have h := step16 h (b := 652871564963835589170676575963) (by decide)
  have h := step16 h (b := 1715050398858320192518181314997) (by decide)
  have h := step16 h (b := 1943982040283068749059689161353) (by decide)
  have h := step16 h (b := 809452276674253644649595463739) (by decide)
  have h := step4 h (b := 1799910807493041101791590381297) (by decide)
  exact finish (n := 101) (by rfl) hdvd hcong h (by decide)

private theorem bad_103 (hcong : 5 ^ M (103 - 1) ≡ 1 [MOD M 103]) : False := by
  have hm : M 103 = 10141204801825835211973625643007 := by
    unfold M; norm_num
  have hdvd : 10141204801825835211973625643007 ∣ M 103 := by rw [hm]
  have h : 5 ^ (2 ^ 0) % 10141204801825835211973625643007 = 5 := by decide
  have h := step16 h (b := 226729154577582335330883960523) (by decide)
  have h := step16 h (b := 4386967982789568311688242501327) (by decide)
  have h := step16 h (b := 5940750531264576157489188779928) (by decide)
  have h := step16 h (b := 4979666973439622970895131752214) (by decide)
  have h := step16 h (b := 4699520882675449903495343278136) (by decide)
  have h := step16 h (b := 2267083104803502373204859425451) (by decide)
  have h := step4 h (b := 7613655288958124063060279242162) (by decide)
  have h := step1 h (b := 9266371348650685228726907373535) (by decide)
  have h := step1 h (b := 6586302125341957117019430748146) (by decide)
  exact finish (n := 103) (by rfl) hdvd hcong h (by decide)

private theorem bad_107 (hcong : 5 ^ M (107 - 1) ≡ 1 [MOD M 107]) : False := by
  have hm : M 107 = 162259276829213363391578010288127 := by
    unfold M; norm_num
  have hdvd : 162259276829213363391578010288127 ∣ M 107 := by rw [hm]
  have h : 5 ^ (2 ^ 0) % 162259276829213363391578010288127 = 5 := by decide
  have h := step16 h (b := 72589211420098663376242259905776) (by decide)
  have h := step16 h (b := 122553064124041693854930802335549) (by decide)
  have h := step16 h (b := 19490795512295159735541235945407) (by decide)
  have h := step16 h (b := 22979885842886498781129760904871) (by decide)
  have h := step16 h (b := 134846847288368855184090924625148) (by decide)
  have h := step16 h (b := 136856810348681444338459513066470) (by decide)
  have h := step4 h (b := 14328717140026397810659210444447) (by decide)
  have h := step4 h (b := 9171555598210882871306377204575) (by decide)
  have h := step1 h (b := 152338634622725238464833759293062) (by decide)
  have h := step1 h (b := 162259276829213363391578010288122) (by decide)
  exact finish (n := 107) (by rfl) hdvd hcong h (by decide)

private theorem bad_109 (hcong : 5 ^ M (109 - 1) ≡ 1 [MOD M 109]) : False := by
  have hm : M 109 = 649037107316853453566312041152511 := by
    unfold M; norm_num
  have hdvd : 649037107316853453566312041152511 ∣ M 109 := by rw [hm]
  have h : 5 ^ (2 ^ 0) % 649037107316853453566312041152511 = 5 := by decide
  have h := step16 h (b := 502857618645681368866409553944429) (by decide)
  have h := step16 h (b := 329084104429479968785905590493582) (by decide)
  have h := step16 h (b := 609320139054629832018944235390483) (by decide)
  have h := step16 h (b := 401415951547967074259873292272824) (by decide)
  have h := step16 h (b := 454859229452685041962710347311170) (by decide)
  have h := step16 h (b := 95013568743433856472071468161093) (by decide)
  have h := step4 h (b := 596177973585591103661564604787849) (by decide)
  have h := step4 h (b := 572703202436170572211878193929434) (by decide)
  have h := step4 h (b := 590012162679930285506362000761553) (by decide)
  exact finish (n := 109) (by rfl) hdvd hcong h (by decide)

private theorem bad_113 (hcong : 5 ^ M (113 - 1) ≡ 1 [MOD M 113]) : False := by
  have hdvd : 23279 ∣ M 113 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 37) (p2 := 37) (p3 := 39) (r1 := 16820) (r2 := 16820) (r3 := 20722) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 23279 = 5 := by decide
  have h := step16 h (b := 11160) (by decide)
  have h := step16 h (b := 17149) (by decide)
  have h := step16 h (b := 10620) (by decide)
  have h := step16 h (b := 101) (by decide)
  have h := step16 h (b := 15555) (by decide)
  have h := step16 h (b := 234) (by decide)
  have h := step16 h (b := 19107) (by decide)
  exact finish (n := 113) (by rfl) hdvd hcong h (by decide)

private theorem bad_115 (hcong : 5 ^ M (115 - 1) ≡ 1 [MOD M 115]) : False := by
  have hdvd : 47 ∣ M 115 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 38) (p2 := 38) (p3 := 39) (r1 := 9) (r2 := 9) (r3 := 18) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 47 = 5 := by decide
  have h := step16 h (b := 7) (by decide)
  have h := step16 h (b := 18) (by decide)
  have h := step16 h (b := 17) (by decide)
  have h := step16 h (b := 21) (by decide)
  have h := step16 h (b := 8) (by decide)
  have h := step16 h (b := 16) (by decide)
  have h := step16 h (b := 14) (by decide)
  have h := step1 h (b := 8) (by decide)
  have h := step1 h (b := 17) (by decide)
  exact finish (n := 115) (by rfl) hdvd hcong h (by decide)

private theorem bad_119 (hcong : 5 ^ M (119 - 1) ≡ 1 [MOD M 119]) : False := by
  have hdvd : 127 ∣ M 119 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 39) (p2 := 39) (p3 := 41) (r1 := 16) (r2 := 16) (r3 := 64) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 127 = 5 := by decide
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step4 h (b := 117) (by decide)
  have h := step1 h (b := 100) (by decide)
  have h := step1 h (b := 94) (by decide)
  exact finish (n := 119) (by rfl) hdvd hcong h (by decide)

private theorem bad_121 (hcong : 5 ^ M (121 - 1) ≡ 1 [MOD M 121]) : False := by
  have hdvd : 2047 ∣ M 121 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 40) (p2 := 40) (p3 := 41) (r1 := 128) (r2 := 128) (r3 := 256) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 2047 = 5 := by decide
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 625) (by decide)
  have h := step16 h (b := 1669) (by decide)
  have h := step16 h (b := 1084) (by decide)
  have h := step16 h (b := 1076) (by decide)
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 625) (by decide)
  have h := step4 h (b := 1990) (by decide)
  have h := step4 h (b := 1076) (by decide)
  exact finish (n := 121) (by rfl) hdvd hcong h (by decide)

private theorem bad_125 (hcong : 5 ^ M (125 - 1) ≡ 1 [MOD M 125]) : False := by
  have hdvd : 601 ∣ M 125 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 41) (p2 := 41) (p3 := 43) (r1 := 27) (r2 := 27) (r3 := 108) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 601 = 5 := by decide
  have h := step16 h (b := 24) (by decide)
  have h := step16 h (b := 24) (by decide)
  have h := step16 h (b := 24) (by decide)
  have h := step16 h (b := 24) (by decide)
  have h := step16 h (b := 24) (by decide)
  have h := step16 h (b := 24) (by decide)
  have h := step16 h (b := 24) (by decide)
  have h := step4 h (b := 24) (by decide)
  have h := step4 h (b := 24) (by decide)
  have h := step4 h (b := 24) (by decide)
  exact finish (n := 125) (by rfl) hdvd hcong h (by decide)

private theorem bad_127 (hcong : 5 ^ M (127 - 1) ≡ 1 [MOD M 127]) : False := by
  have hm : M 127 = 170141183460469231731687303715884105727 := by
    unfold M; norm_num
  have hdvd : 170141183460469231731687303715884105727 ∣ M 127 := by rw [hm]
  have h : 5 ^ (2 ^ 0) % 170141183460469231731687303715884105727 = 5 := by decide
  have h := step16 h (b := 58554370264355414827113201599999335857) (by decide)
  have h := step16 h (b := 23160695182011962991875950285778008000) (by decide)
  have h := step16 h (b := 46946916209928323820056233265952458289) (by decide)
  have h := step16 h (b := 126704585923021715295807670416560404874) (by decide)
  have h := step16 h (b := 55337942230330284319855592539907316442) (by decide)
  have h := step16 h (b := 147972343363627065159491668353753092750) (by decide)
  have h := step16 h (b := 115576997659293320890076742883090739554) (by decide)
  have h := step4 h (b := 132526517280532044170395418748961616246) (by decide)
  have h := step4 h (b := 102958004502415818788151935211094603006) (by decide)
  have h := step4 h (b := 117494173103591120344172440313686082785) (by decide)
  have h := step1 h (b := 87392807087336976318005368820707244464) (by decide)
  have h := step1 h (b := 170141183460469231731687303715884105722) (by decide)
  exact finish (n := 127) (by rfl) hdvd hcong h (by decide)

private theorem bad_131 (hcong : 5 ^ M (131 - 1) ≡ 1 [MOD M 131]) : False := by
  have hdvd : 263 ∣ M 131 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 43) (p2 := 43) (p3 := 45) (r1 := 200) (r2 := 200) (r3 := 11) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 263 = 5 := by decide
  have h := step16 h (b := 208) (by decide)
  have h := step16 h (b := 157) (by decide)
  have h := step16 h (b := 128) (by decide)
  have h := step16 h (b := 216) (by decide)
  have h := step16 h (b := 68) (by decide)
  have h := step16 h (b := 249) (by decide)
  have h := step16 h (b := 26) (by decide)
  have h := step16 h (b := 32) (by decide)
  have h := step1 h (b := 235) (by decide)
  have h := step1 h (b := 258) (by decide)
  exact finish (n := 131) (by rfl) hdvd hcong h (by decide)

private theorem bad_133 (hcong : 5 ^ M (133 - 1) ≡ 1 [MOD M 133]) : False := by
  have hdvd : 127 ∣ M 133 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 44) (p2 := 44) (p3 := 45) (r1 := 4) (r2 := 4) (r3 := 8) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 127 = 5 := by decide
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step4 h (b := 122) (by decide)
  exact finish (n := 133) (by rfl) hdvd hcong h (by decide)

private theorem bad_137 (hcong : 5 ^ M (137 - 1) ≡ 1 [MOD M 137]) : False := by
  have hm : M 137 = 174224571863520493293247799005065324265471 := by
    unfold M; rw [show (137 : ℕ) = (45 + 45) + 47 by rfl, pow_add, pow_add]; norm_num
  have hdvd : 174224571863520493293247799005065324265471 ∣ M 137 := by rw [hm]
  have h : 5 ^ (2 ^ 0) % 174224571863520493293247799005065324265471 = 5 := by decide
  have h := step16 h (b := 85655010602784731638715865244287177001582) (by decide)
  have h := step16 h (b := 97438917899689676805883237340621113178745) (by decide)
  have h := step16 h (b := 153312590250917314761203944592762941746689) (by decide)
  have h := step16 h (b := 70010321123664000033871989283723686915006) (by decide)
  have h := step16 h (b := 109985231710590039428855944538258727495593) (by decide)
  have h := step16 h (b := 105352853424884412386586278904639449726047) (by decide)
  have h := step16 h (b := 10067069495815087335096874740255988355326) (by decide)
  have h := step16 h (b := 106075258838739015858125519924033619565997) (by decide)
  have h := step4 h (b := 42483037989334499516705327434990442144147) (by decide)
  have h := step4 h (b := 124604784868646706973711619672105437175462) (by decide)
  exact finish (n := 137) (by rfl) hdvd hcong h (by decide)

private theorem bad_139 (hcong : 5 ^ M (139 - 1) ≡ 1 [MOD M 139]) : False := by
  have hm : M 139 = 696898287454081973172991196020261297061887 := by
    unfold M; rw [show (139 : ℕ) = (46 + 46) + 47 by rfl, pow_add, pow_add]; norm_num
  have hdvd : 696898287454081973172991196020261297061887 ∣ M 139 := by rw [hm]
  have h : 5 ^ (2 ^ 0) % 696898287454081973172991196020261297061887 = 5 := by decide
  have h := step16 h (b := 636987756068842371297626231253353743866915) (by decide)
  have h := step16 h (b := 685873744048430999167311955298111652029034) (by decide)
  have h := step16 h (b := 300193923382323454838947732367671680289760) (by decide)
  have h := step16 h (b := 668850547255759956425888418820097505282487) (by decide)
  have h := step16 h (b := 496926151855139280092270070693258045722085) (by decide)
  have h := step16 h (b := 370717903053824934821817802439776952319700) (by decide)
  have h := step16 h (b := 447268154330158584311110748744392237331411) (by decide)
  have h := step16 h (b := 407530075517251023281149639736332411715017) (by decide)
  have h := step4 h (b := 243747217437952318439724301986338055647816) (by decide)
  have h := step4 h (b := 658708520147144260913480353612428053196840) (by decide)
  have h := step1 h (b := 358160439161501282801959216503271763694095) (by decide)
  have h := step1 h (b := 130956922671781910120524160681520957909064) (by decide)
  exact finish (n := 139) (by rfl) hdvd hcong h (by decide)

private theorem bad_143 (hcong : 5 ^ M (143 - 1) ≡ 1 [MOD M 143]) : False := by
  have hdvd : 2047 ∣ M 143 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 47) (p2 := 47) (p3 := 49) (r1 := 8) (r2 := 8) (r3 := 32) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 2047 = 5 := by decide
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 625) (by decide)
  have h := step16 h (b := 1669) (by decide)
  have h := step16 h (b := 1084) (by decide)
  have h := step16 h (b := 1076) (by decide)
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 625) (by decide)
  have h := step16 h (b := 1669) (by decide)
  have h := step4 h (b := 625) (by decide)
  have h := step4 h (b := 1990) (by decide)
  have h := step4 h (b := 1076) (by decide)
  have h := step1 h (b := 1221) (by decide)
  have h := step1 h (b := 625) (by decide)
  exact finish (n := 143) (by rfl) hdvd hcong h (by decide)

private theorem bad_145 (hcong : 5 ^ M (145 - 1) ≡ 1 [MOD M 145]) : False := by
  have hdvd : 233 ∣ M 145 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 48) (p2 := 48) (p3 := 49) (r1 := 38) (r2 := 38) (r3 := 76) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 233 = 5 := by decide
  have h := step16 h (b := 148) (by decide)
  have h := step16 h (b := 175) (by decide)
  have h := step16 h (b := 23) (by decide)
  have h := step16 h (b := 204) (by decide)
  have h := step16 h (b := 135) (by decide)
  have h := step16 h (b := 92) (by decide)
  have h := step16 h (b := 19) (by decide)
  have h := step16 h (b := 148) (by decide)
  have h := step16 h (b := 175) (by decide)
  exact finish (n := 145) (by rfl) hdvd hcong h (by decide)

private theorem bad_149 (hcong : 5 ^ M (149 - 1) ≡ 1 [MOD M 149]) : False := by
  have hm : M 149 = 713623846352979940529142984724747568191373311 := by
    unfold M; rw [show (149 : ℕ) = (49 + 49) + 51 by rfl, pow_add, pow_add]; norm_num
  have hdvd : 713623846352979940529142984724747568191373311 ∣ M 149 := by rw [hm]
  have h : 5 ^ (2 ^ 0) % 713623846352979940529142984724747568191373311 = 5 := by decide
  have h := step16 h (b := 597624210146638091588978218965070898407616891) (by decide)
  have h := step16 h (b := 85316738107138883751578554723362617579629154) (by decide)
  have h := step16 h (b := 577853227594382295755295424542960256509560341) (by decide)
  have h := step16 h (b := 404391510401534709129024287944461734807364683) (by decide)
  have h := step16 h (b := 242825911973289480916156232547561820910806049) (by decide)
  have h := step16 h (b := 698448162966275267409572514936791065473087384) (by decide)
  have h := step16 h (b := 146068434208628057493182379827292243306253698) (by decide)
  have h := step16 h (b := 251219981702988627538510180984488637380359894) (by decide)
  have h := step16 h (b := 124345782310696286335738200537298675843689637) (by decide)
  have h := step4 h (b := 210725320624322002636813038264230344626824952) (by decide)
  exact finish (n := 149) (by rfl) hdvd hcong h (by decide)

private theorem bad_151 (hcong : 5 ^ M (151 - 1) ≡ 1 [MOD M 151]) : False := by
  have hdvd : 18121 ∣ M 151 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 50) (p2 := 50) (p3 := 51) (r1 := 15793) (r2 := 15793) (r3 := 13465) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 18121 = 5 := by decide
  have h := step16 h (b := 3971) (by decide)
  have h := step16 h (b := 8366) (by decide)
  have h := step16 h (b := 3004) (by decide)
  have h := step16 h (b := 10125) (by decide)
  have h := step16 h (b := 15033) (by decide)
  have h := step16 h (b := 20) (by decide)
  have h := step16 h (b := 9173) (by decide)
  have h := step16 h (b := 3418) (by decide)
  have h := step16 h (b := 3600) (by decide)
  have h := step4 h (b := 2241) (by decide)
  have h := step1 h (b := 2564) (by decide)
  have h := step1 h (b := 14294) (by decide)
  exact finish (n := 151) (by rfl) hdvd hcong h (by decide)

private theorem bad_155 (hcong : 5 ^ M (155 - 1) ≡ 1 [MOD M 155]) : False := by
  have hdvd : 311 ∣ M 155 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 51) (p2 := 51) (p3 := 53) (r1 := 178) (r2 := 178) (r3 := 90) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 311 = 5 := by decide
  have h := step16 h (b := 56) (by decide)
  have h := step16 h (b := 108) (by decide)
  have h := step16 h (b := 78) (by decide)
  have h := step16 h (b := 81) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 56) (by decide)
  have h := step16 h (b := 108) (by decide)
  have h := step16 h (b := 78) (by decide)
  have h := step16 h (b := 81) (by decide)
  have h := step4 h (b := 78) (by decide)
  have h := step4 h (b := 108) (by decide)
  have h := step1 h (b := 157) (by decide)
  have h := step1 h (b := 80) (by decide)
  exact finish (n := 155) (by rfl) hdvd hcong h (by decide)

private theorem bad_157 (hcong : 5 ^ M (157 - 1) ≡ 1 [MOD M 157]) : False := by
  have hm : M 157 = 182687704666362864775460604089535377456991567871 := by
    unfold M; rw [show (157 : ℕ) = (52 + 52) + 53 by rfl, pow_add, pow_add]; norm_num
  have hdvd : 182687704666362864775460604089535377456991567871 ∣ M 157 := by rw [hm]
  have h : 5 ^ (2 ^ 0) % 182687704666362864775460604089535377456991567871 = 5 := by decide
  have h := step16 h (b := 140118470809340208410662285720681113952557479189) (by decide)
  have h := step16 h (b := 176154170463067921776877373903699209416436409748) (by decide)
  have h := step16 h (b := 62165454566298559813937143180379857166375685430) (by decide)
  have h := step16 h (b := 28596335057730771150666094303311799012204264323) (by decide)
  have h := step16 h (b := 163405933980763410205275671762051545448917096533) (by decide)
  have h := step16 h (b := 151004724523709212211040660332994250533115193146) (by decide)
  have h := step16 h (b := 130321036587310160371080319369621737033034994201) (by decide)
  have h := step16 h (b := 121524359312370898752069172550898790638766331428) (by decide)
  have h := step16 h (b := 112779565034422066065883593235502636073035979093) (by decide)
  have h := step4 h (b := 15182922631448184506942015435299308638969701771) (by decide)
  have h := step4 h (b := 176826827536865699751614538683782548380968959352) (by decide)
  have h := step4 h (b := 117761504062895774302644939600516617157290246835) (by decide)
  exact finish (n := 157) (by rfl) hdvd hcong h (by decide)

private theorem bad_161 (hcong : 5 ^ M (161 - 1) ≡ 1 [MOD M 161]) : False := by
  have hdvd : 127 ∣ M 161 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 53) (p2 := 53) (p3 := 55) (r1 := 16) (r2 := 16) (r3 := 64) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 127 = 5 := by decide
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  exact finish (n := 161) (by rfl) hdvd hcong h (by decide)

private theorem bad_163 (hcong : 5 ^ M (163 - 1) ≡ 1 [MOD M 163]) : False := by
  have hdvd : 150287 ∣ M 163 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 54) (p2 := 54) (p3 := 55) (r1 := 55279) (r2 := 55279) (r3 := 110558) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 150287 = 5 := by decide
  have h := step16 h (b := 104013) (by decide)
  have h := step16 h (b := 51887) (by decide)
  have h := step16 h (b := 62341) (by decide)
  have h := step16 h (b := 83659) (by decide)
  have h := step16 h (b := 89644) (by decide)
  have h := step16 h (b := 3681) (by decide)
  have h := step16 h (b := 88448) (by decide)
  have h := step16 h (b := 43916) (by decide)
  have h := step16 h (b := 110163) (by decide)
  have h := step16 h (b := 62534) (by decide)
  have h := step1 h (b := 33416) (by decide)
  have h := step1 h (b := 146933) (by decide)
  exact finish (n := 163) (by rfl) hdvd hcong h (by decide)

private theorem bad_167 (hcong : 5 ^ M (167 - 1) ≡ 1 [MOD M 167]) : False := by
  have hdvd : 2349023 ∣ M 167 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 55) (p2 := 55) (p3 := 57) (r1 := 170467) (r2 := 170467) (r3 := 681868) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 2349023 = 5 := by decide
  have h := step16 h (b := 1371733) (by decide)
  have h := step16 h (b := 299944) (by decide)
  have h := step16 h (b := 1071224) (by decide)
  have h := step16 h (b := 59996) (by decide)
  have h := step16 h (b := 2014078) (by decide)
  have h := step16 h (b := 1310862) (by decide)
  have h := step16 h (b := 1322811) (by decide)
  have h := step16 h (b := 1519505) (by decide)
  have h := step16 h (b := 1772944) (by decide)
  have h := step16 h (b := 130965) (by decide)
  have h := step4 h (b := 1956978) (by decide)
  have h := step1 h (b := 358112) (by decide)
  have h := step1 h (b := 1642882) (by decide)
  exact finish (n := 167) (by rfl) hdvd hcong h (by decide)

private theorem bad_169 (hcong : 5 ^ M (169 - 1) ≡ 1 [MOD M 169]) : False := by
  have hdvd : 4057 ∣ M 169 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 56) (p2 := 56) (p3 := 57) (r1 := 36) (r2 := 36) (r3 := 72) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 4057 = 5 := by decide
  have h := step16 h (b := 3352) (by decide)
  have h := step16 h (b := 4008) (by decide)
  have h := step16 h (b := 3007) (by decide)
  have h := step16 h (b := 2012) (by decide)
  have h := step16 h (b := 2034) (by decide)
  have h := step16 h (b := 700) (by decide)
  have h := step16 h (b := 1808) (by decide)
  have h := step16 h (b := 1676) (by decide)
  have h := step16 h (b := 2238) (by decide)
  have h := step16 h (b := 2770) (by decide)
  have h := step4 h (b := 429) (by decide)
  have h := step4 h (b := 1277) (by decide)
  exact finish (n := 169) (by rfl) hdvd hcong h (by decide)

private theorem bad_173 (hcong : 5 ^ M (173 - 1) ≡ 1 [MOD M 173]) : False := by
  have hdvd : 730753 ∣ M 173 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 57) (p2 := 57) (p3 := 59) (r1 := 627801) (r2 := 627801) (r3 := 318945) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 730753 = 5 := by decide
  have h := step16 h (b := 387270) (by decide)
  have h := step16 h (b := 389862) (by decide)
  have h := step16 h (b := 708615) (by decide)
  have h := step16 h (b := 88604) (by decide)
  have h := step16 h (b := 475607) (by decide)
  have h := step16 h (b := 562073) (by decide)
  have h := step16 h (b := 302960) (by decide)
  have h := step16 h (b := 603001) (by decide)
  have h := step16 h (b := 304560) (by decide)
  have h := step16 h (b := 663289) (by decide)
  have h := step4 h (b := 487487) (by decide)
  have h := step4 h (b := 274876) (by decide)
  have h := step4 h (b := 418604) (by decide)
  exact finish (n := 173) (by rfl) hdvd hcong h (by decide)

private theorem bad_175 (hcong : 5 ^ M (175 - 1) ≡ 1 [MOD M 175]) : False := by
  have hdvd : 127 ∣ M 175 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 58) (p2 := 58) (p3 := 59) (r1 := 4) (r2 := 4) (r3 := 8) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 127 = 5 := by decide
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step4 h (b := 117) (by decide)
  have h := step4 h (b := 122) (by decide)
  have h := step4 h (b := 94) (by decide)
  have h := step1 h (b := 73) (by decide)
  have h := step1 h (b := 122) (by decide)
  exact finish (n := 175) (by rfl) hdvd hcong h (by decide)

private theorem bad_179 (hcong : 5 ^ M (179 - 1) ≡ 1 [MOD M 179]) : False := by
  have hdvd : 1433 ∣ M 179 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 59) (p2 := 59) (p3 := 61) (r1 := 218) (r2 := 218) (r3 := 872) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 1433 = 5 := by decide
  have h := step16 h (b := 560) (by decide)
  have h := step16 h (b := 1271) (by decide)
  have h := step16 h (b := 550) (by decide)
  have h := step16 h (b := 1334) (by decide)
  have h := step16 h (b := 1096) (by decide)
  have h := step16 h (b := 487) (by decide)
  have h := step16 h (b := 8) (by decide)
  have h := step16 h (b := 677) (by decide)
  have h := step16 h (b := 1053) (by decide)
  have h := step16 h (b := 759) (by decide)
  have h := step16 h (b := 621) (by decide)
  have h := step1 h (b := 164) (by decide)
  have h := step1 h (b := 1102) (by decide)
  exact finish (n := 179) (by rfl) hdvd hcong h (by decide)

private theorem bad_181 (hcong : 5 ^ M (181 - 1) ≡ 1 [MOD M 181]) : False := by
  have hdvd : 43441 ∣ M 181 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 60) (p2 := 60) (p3 := 61) (r1 := 29970) (r2 := 29970) (r3 := 16499) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 43441 = 5 := by decide
  have h := step16 h (b := 25523) (by decide)
  have h := step16 h (b := 33828) (by decide)
  have h := step16 h (b := 34790) (by decide)
  have h := step16 h (b := 14358) (by decide)
  have h := step16 h (b := 14770) (by decide)
  have h := step16 h (b := 20343) (by decide)
  have h := step16 h (b := 35476) (by decide)
  have h := step16 h (b := 43251) (by decide)
  have h := step16 h (b := 34427) (by decide)
  have h := step16 h (b := 29073) (by decide)
  have h := step16 h (b := 4989) (by decide)
  have h := step4 h (b := 25046) (by decide)
  exact finish (n := 181) (by rfl) hdvd hcong h (by decide)

private theorem bad_185 (hcong : 5 ^ M (185 - 1) ≡ 1 [MOD M 185]) : False := by
  have hdvd : 223 ∣ M 185 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 61) (p2 := 61) (p3 := 63) (r1 := 34) (r2 := 34) (r3 := 136) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 223 = 5 := by decide
  have h := step16 h (b := 72) (by decide)
  have h := step16 h (b := 148) (by decide)
  have h := step16 h (b := 109) (by decide)
  have h := step16 h (b := 143) (by decide)
  have h := step16 h (b := 36) (by decide)
  have h := step16 h (b := 9) (by decide)
  have h := step16 h (b := 135) (by decide)
  have h := step16 h (b := 65) (by decide)
  have h := step16 h (b := 218) (by decide)
  have h := step16 h (b := 72) (by decide)
  have h := step16 h (b := 148) (by decide)
  have h := step4 h (b := 218) (by decide)
  have h := step4 h (b := 135) (by decide)
  exact finish (n := 185) (by rfl) hdvd hcong h (by decide)

private theorem bad_187 (hcong : 5 ^ M (187 - 1) ≡ 1 [MOD M 187]) : False := by
  have hdvd : 2047 ∣ M 187 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 62) (p2 := 62) (p3 := 63) (r1 := 128) (r2 := 128) (r3 := 256) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 2047 = 5 := by decide
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 625) (by decide)
  have h := step16 h (b := 1669) (by decide)
  have h := step16 h (b := 1084) (by decide)
  have h := step16 h (b := 1076) (by decide)
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 625) (by decide)
  have h := step16 h (b := 1669) (by decide)
  have h := step16 h (b := 1084) (by decide)
  have h := step16 h (b := 1076) (by decide)
  have h := step16 h (b := 1990) (by decide)
  have h := step4 h (b := 1076) (by decide)
  have h := step4 h (b := 1084) (by decide)
  have h := step1 h (b := 78) (by decide)
  have h := step1 h (b := 1990) (by decide)
  exact finish (n := 187) (by rfl) hdvd hcong h (by decide)

private theorem bad_191 (hcong : 5 ^ M (191 - 1) ≡ 1 [MOD M 191]) : False := by
  have hdvd : 383 ∣ M 191 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 63) (p2 := 63) (p3 := 65) (r1 := 263) (r2 := 263) (r3 := 286) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 383 = 5 := by decide
  have h := step16 h (b := 149) (by decide)
  have h := step16 h (b := 57) (by decide)
  have h := step16 h (b := 2) (by decide)
  have h := step16 h (b := 142) (by decide)
  have h := step16 h (b := 278) (by decide)
  have h := step16 h (b := 25) (by decide)
  have h := step16 h (b := 370) (by decide)
  have h := step16 h (b := 185) (by decide)
  have h := step16 h (b := 4) (by decide)
  have h := step16 h (b := 248) (by decide)
  have h := step16 h (b := 301) (by decide)
  have h := step4 h (b := 225) (by decide)
  have h := step4 h (b := 258) (by decide)
  have h := step4 h (b := 58) (by decide)
  have h := step1 h (b := 300) (by decide)
  have h := step1 h (b := 378) (by decide)
  exact finish (n := 191) (by rfl) hdvd hcong h (by decide)

private theorem bad_193 (hcong : 5 ^ M (193 - 1) ≡ 1 [MOD M 193]) : False := by
  have hdvd : 13821503 ∣ M 193 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 64) (p2 := 64) (p3 := 65) (r1 := 57185) (r2 := 57185) (r3 := 114370) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 13821503 = 5 := by decide
  have h := step16 h (b := 10533182) (by decide)
  have h := step16 h (b := 10963307) (by decide)
  have h := step16 h (b := 12031453) (by decide)
  have h := step16 h (b := 4436910) (by decide)
  have h := step16 h (b := 3047355) (by decide)
  have h := step16 h (b := 8909131) (by decide)
  have h := step16 h (b := 198116) (by decide)
  have h := step16 h (b := 11441830) (by decide)
  have h := step16 h (b := 8647011) (by decide)
  have h := step16 h (b := 9120680) (by decide)
  have h := step16 h (b := 7142885) (by decide)
  have h := step16 h (b := 9721640) (by decide)
  exact finish (n := 193) (by rfl) hdvd hcong h (by decide)

private theorem bad_197 (hcong : 5 ^ M (197 - 1) ≡ 1 [MOD M 197]) : False := by
  have hdvd : 7487 ∣ M 197 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 65) (p2 := 65) (p3 := 67) (r1 := 2760) (r2 := 2760) (r3 := 3553) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 7487 = 5 := by decide
  have h := step16 h (b := 5021) (by decide)
  have h := step16 h (b := 3522) (by decide)
  have h := step16 h (b := 6757) (by decide)
  have h := step16 h (b := 4761) (by decide)
  have h := step16 h (b := 1476) (by decide)
  have h := step16 h (b := 7335) (by decide)
  have h := step16 h (b := 5645) (by decide)
  have h := step16 h (b := 2503) (by decide)
  have h := step16 h (b := 4771) (by decide)
  have h := step16 h (b := 3172) (by decide)
  have h := step16 h (b := 2248) (by decide)
  have h := step16 h (b := 734) (by decide)
  have h := step4 h (b := 5186) (by decide)
  exact finish (n := 197) (by rfl) hdvd hcong h (by decide)

private theorem bad_199 (hcong : 5 ^ M (199 - 1) ≡ 1 [MOD M 199]) : False := by
  have hm : M 199 = 803469022129495137770981046170581301261101496891396417650687 := by
    unfold M; rw [show (199 : ℕ) = (66 + 66) + 67 by rfl, pow_add, pow_add]; norm_num
  have hdvd : 803469022129495137770981046170581301261101496891396417650687 ∣ M 199 := by rw [hm]
  have h : 5 ^ (2 ^ 0) % 803469022129495137770981046170581301261101496891396417650687 = 5 := by decide
  have h := step16 h (b := 392973316952303493861596311590426768161791344447819438388501) (by decide)
  have h := step16 h (b := 737976672778417946192358847171266671784085991373350200944889) (by decide)
  have h := step16 h (b := 464123240353206630990994513494829223022003600715713593489392) (by decide)
  have h := step16 h (b := 55835120857693887822561250567138590049609411570446827174534) (by decide)
  have h := step16 h (b := 439726546180686243859931626761234287324642764768369385123461) (by decide)
  have h := step16 h (b := 481793250538337492052981771568170963312411305226538365953031) (by decide)
  have h := step16 h (b := 212575044593278255488024460257063256416107430765950906959925) (by decide)
  have h := step16 h (b := 529059605673163084922425910392855539518774816320691913163761) (by decide)
  have h := step16 h (b := 384306007407807227482107538136300565558785926855886977911432) (by decide)
  have h := step16 h (b := 453127132393303511390570790682893329527808339057559109611102) (by decide)
  have h := step16 h (b := 243834288291236186241745119807759865149399505374250376659615) (by decide)
  have h := step16 h (b := 346187754342389465157120119978761978652389916129301332797628) (by decide)
  have h := step4 h (b := 180477908749541954079076193305450371093840274012117124421545) (by decide)
  have h := step1 h (b := 435194678496989292105527624842329034890224266247340566007175) (by decide)
  have h := step1 h (b := 613035189755409000737166070262339216288315980323837120534721) (by decide)
  exact finish (n := 199) (by rfl) hdvd hcong h (by decide)

private theorem bad_203 (hcong : 5 ^ M (203 - 1) ≡ 1 [MOD M 203]) : False := by
  have hdvd : 127 ∣ M 203 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 67) (p2 := 67) (p3 := 69) (r1 := 16) (r2 := 16) (r3 := 64) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 127 = 5 := by decide
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step4 h (b := 94) (by decide)
  have h := step4 h (b := 117) (by decide)
  have h := step1 h (b := 100) (by decide)
  have h := step1 h (b := 94) (by decide)
  exact finish (n := 203) (by rfl) hdvd hcong h (by decide)

private theorem bad_205 (hcong : 5 ^ M (205 - 1) ≡ 1 [MOD M 205]) : False := by
  have hdvd : 13367 ∣ M 205 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 68) (p2 := 68) (p3 := 69) (r1 := 13048) (r2 := 13048) (r3 := 12729) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 13367 = 5 := by decide
  have h := step16 h (b := 11954) (by decide)
  have h := step16 h (b := 6764) (by decide)
  have h := step16 h (b := 9177) (by decide)
  have h := step16 h (b := 8729) (by decide)
  have h := step16 h (b := 11183) (by decide)
  have h := step16 h (b := 5072) (by decide)
  have h := step16 h (b := 5091) (by decide)
  have h := step16 h (b := 4590) (by decide)
  have h := step16 h (b := 146) (by decide)
  have h := step16 h (b := 3822) (by decide)
  have h := step16 h (b := 12387) (by decide)
  have h := step16 h (b := 6095) (by decide)
  have h := step4 h (b := 8578) (by decide)
  have h := step4 h (b := 7879) (by decide)
  have h := step4 h (b := 11344) (by decide)
  exact finish (n := 205) (by rfl) hdvd hcong h (by decide)

private theorem bad_209 (hcong : 5 ^ M (209 - 1) ≡ 1 [MOD M 209]) : False := by
  have hdvd : 2047 ∣ M 209 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 69) (p2 := 69) (p3 := 71) (r1 := 8) (r2 := 8) (r3 := 32) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 2047 = 5 := by decide
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 625) (by decide)
  have h := step16 h (b := 1669) (by decide)
  have h := step16 h (b := 1084) (by decide)
  have h := step16 h (b := 1076) (by decide)
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 625) (by decide)
  have h := step16 h (b := 1669) (by decide)
  have h := step16 h (b := 1084) (by decide)
  have h := step16 h (b := 1076) (by decide)
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 625) (by decide)
  have h := step16 h (b := 1669) (by decide)
  exact finish (n := 209) (by rfl) hdvd hcong h (by decide)

private theorem bad_211 (hcong : 5 ^ M (211 - 1) ≡ 1 [MOD M 211]) : False := by
  have hdvd : 15193 ∣ M 211 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 70) (p2 := 70) (p3 := 71) (r1 := 12268) (r2 := 12268) (r3 := 9343) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 15193 = 5 := by decide
  have h := step16 h (b := 802) (by decide)
  have h := step16 h (b := 4193) (by decide)
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 3304) (by decide)
  have h := step16 h (b := 82) (by decide)
  have h := step16 h (b := 4638) (by decide)
  have h := step16 h (b := 9913) (by decide)
  have h := step16 h (b := 3642) (by decide)
  have h := step16 h (b := 545) (by decide)
  have h := step16 h (b := 7179) (by decide)
  have h := step16 h (b := 13874) (by decide)
  have h := step16 h (b := 11954) (by decide)
  have h := step16 h (b := 13741) (by decide)
  have h := step1 h (b := 11670) (by decide)
  have h := step1 h (b := 14041) (by decide)
  exact finish (n := 211) (by rfl) hdvd hcong h (by decide)

private theorem bad_215 (hcong : 5 ^ M (215 - 1) ≡ 1 [MOD M 215]) : False := by
  have hdvd : 431 ∣ M 215 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 71) (p2 := 71) (p3 := 73) (r1 := 36) (r2 := 36) (r3 := 144) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 431 = 5 := by decide
  have h := step16 h (b := 120) (by decide)
  have h := step16 h (b := 357) (by decide)
  have h := step16 h (b := 197) (by decide)
  have h := step16 h (b := 90) (by decide)
  have h := step16 h (b := 283) (by decide)
  have h := step16 h (b := 135) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 120) (by decide)
  have h := step16 h (b := 357) (by decide)
  have h := step16 h (b := 197) (by decide)
  have h := step16 h (b := 90) (by decide)
  have h := step16 h (b := 283) (by decide)
  have h := step16 h (b := 135) (by decide)
  have h := step4 h (b := 120) (by decide)
  have h := step1 h (b := 177) (by decide)
  have h := step1 h (b := 297) (by decide)
  exact finish (n := 215) (by rfl) hdvd hcong h (by decide)

private theorem bad_217 (hcong : 5 ^ M (217 - 1) ≡ 1 [MOD M 217]) : False := by
  have hdvd : 127 ∣ M 217 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 72) (p2 := 72) (p3 := 73) (r1 := 4) (r2 := 4) (r3 := 8) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 127 = 5 := by decide
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step4 h (b := 117) (by decide)
  have h := step4 h (b := 122) (by decide)
  exact finish (n := 217) (by rfl) hdvd hcong h (by decide)

private theorem bad_221 (hcong : 5 ^ M (221 - 1) ≡ 1 [MOD M 221]) : False := by
  have hdvd : 8191 ∣ M 221 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 73) (p2 := 73) (p3 := 75) (r1 := 256) (r2 := 256) (r3 := 1024) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 8191 = 5 := by decide
  have h := step16 h (b := 4150) (by decide)
  have h := step16 h (b := 4621) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 4150) (by decide)
  have h := step16 h (b := 4621) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 4150) (by decide)
  have h := step16 h (b := 4621) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 4150) (by decide)
  have h := step16 h (b := 4621) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 4150) (by decide)
  have h := step4 h (b := 4621) (by decide)
  have h := step4 h (b := 5) (by decide)
  have h := step4 h (b := 4150) (by decide)
  exact finish (n := 221) (by rfl) hdvd hcong h (by decide)

private theorem bad_223 (hcong : 5 ^ M (223 - 1) ≡ 1 [MOD M 223]) : False := by
  have hdvd : 18287 ∣ M 223 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 74) (p2 := 74) (p3 := 75) (r1 := 2194) (r2 := 2194) (r3 := 4388) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 18287 = 5 := by decide
  have h := step16 h (b := 15577) (by decide)
  have h := step16 h (b := 18185) (by decide)
  have h := step16 h (b := 1849) (by decide)
  have h := step16 h (b := 13264) (by decide)
  have h := step16 h (b := 5897) (by decide)
  have h := step16 h (b := 7991) (by decide)
  have h := step16 h (b := 6841) (by decide)
  have h := step16 h (b := 14030) (by decide)
  have h := step16 h (b := 10673) (by decide)
  have h := step16 h (b := 17810) (by decide)
  have h := step16 h (b := 18184) (by decide)
  have h := step16 h (b := 1631) (by decide)
  have h := step16 h (b := 2335) (by decide)
  have h := step4 h (b := 14564) (by decide)
  have h := step4 h (b := 16071) (by decide)
  have h := step4 h (b := 13311) (by decide)
  have h := step1 h (b := 18265) (by decide)
  have h := step1 h (b := 484) (by decide)
  exact finish (n := 223) (by rfl) hdvd hcong h (by decide)

private theorem bad_227 (hcong : 5 ^ M (227 - 1) ≡ 1 [MOD M 227]) : False := by
  have hm : M 227 = 215679573337205118357336120696157045389097155380324579848828881993727 := by
    unfold M; rw [show (227 : ℕ) = (75 + 75) + 77 by rfl, pow_add, pow_add]; norm_num
  have hdvd : 215679573337205118357336120696157045389097155380324579848828881993727 ∣ M 227 := by rw [hm]
  have h : 5 ^ (2 ^ 0) % 215679573337205118357336120696157045389097155380324579848828881993727 = 5 := by decide
  have h := step16 h (b := 203559701035838132873002298675837851675093344953975810271692504256410) (by decide)
  have h := step16 h (b := 43217587017143598943882498779077082281228874997819066329041895403407) (by decide)
  have h := step16 h (b := 211062533892289023144955273074350127434531543425160610289314202514381) (by decide)
  have h := step16 h (b := 75134512785036519328771798464192929098080087646198434746319708429506) (by decide)
  have h := step16 h (b := 164609402705808034467246663005571137493670319124695277102075159040676) (by decide)
  have h := step16 h (b := 130948095465725354157414712355528586461135006943829026121429934427684) (by decide)
  have h := step16 h (b := 132979584072871275596923903419988083441725291963591356922661382321527) (by decide)
  have h := step16 h (b := 86153251313128445766329453008995467020439250991219936006144470475513) (by decide)
  have h := step16 h (b := 2658788159646054857884530609299768724947675343501963250202925246466) (by decide)
  have h := step16 h (b := 122284856121389038239144775968987386928164126801453293559190675114003) (by decide)
  have h := step16 h (b := 24560076158596249890080821639887450445474444396431979609513639634257) (by decide)
  have h := step16 h (b := 114027077047523207858075734334776426590309033898892870753990111969627) (by decide)
  have h := step16 h (b := 174282771550232483526521234618817859693155912464445924206211034322139) (by decide)
  have h := step16 h (b := 151027505413607852444106615534326612112634832652868768265305640259991) (by decide)
  have h := step1 h (b := 45479027105739965314270724257273661446024216389711656186023002740415) (by decide)
  have h := step1 h (b := 210138144771380423084150608469433021653151898073884053603346328804975) (by decide)
  exact finish (n := 227) (by rfl) hdvd hcong h (by decide)

private theorem bad_229 (hcong : 5 ^ M (229 - 1) ≡ 1 [MOD M 229]) : False := by
  have hdvd : 1504073 ∣ M 229 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 76) (p2 := 76) (p3 := 77) (r1 := 923860) (r2 := 923860) (r3 := 343647) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 1504073 = 5 := by decide
  have h := step16 h (b := 51293) (by decide)
  have h := step16 h (b := 764132) (by decide)
  have h := step16 h (b := 981505) (by decide)
  have h := step16 h (b := 1494904) (by decide)
  have h := step16 h (b := 295429) (by decide)
  have h := step16 h (b := 1382510) (by decide)
  have h := step16 h (b := 366642) (by decide)
  have h := step16 h (b := 467941) (by decide)
  have h := step16 h (b := 243123) (by decide)
  have h := step16 h (b := 1128921) (by decide)
  have h := step16 h (b := 1341242) (by decide)
  have h := step16 h (b := 659144) (by decide)
  have h := step16 h (b := 868601) (by decide)
  have h := step16 h (b := 736459) (by decide)
  have h := step4 h (b := 482229) (by decide)
  exact finish (n := 229) (by rfl) hdvd hcong h (by decide)

private theorem bad_233 (hcong : 5 ^ M (233 - 1) ≡ 1 [MOD M 233]) : False := by
  have hdvd : 135607 ∣ M 233 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 77) (p2 := 77) (p3 := 79) (r1 := 101860) (r2 := 101860) (r3 := 619) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 135607 = 5 := by decide
  have h := step16 h (b := 10412) (by decide)
  have h := step16 h (b := 69042) (by decide)
  have h := step16 h (b := 60155) (by decide)
  have h := step16 h (b := 61970) (by decide)
  have h := step16 h (b := 30737) (by decide)
  have h := step16 h (b := 18540) (by decide)
  have h := step16 h (b := 63305) (by decide)
  have h := step16 h (b := 111349) (by decide)
  have h := step16 h (b := 71103) (by decide)
  have h := step16 h (b := 24864) (by decide)
  have h := step16 h (b := 103034) (by decide)
  have h := step16 h (b := 34969) (by decide)
  have h := step16 h (b := 103553) (by decide)
  have h := step16 h (b := 41881) (by decide)
  have h := step4 h (b := 71209) (by decide)
  have h := step4 h (b := 86856) (by decide)
  exact finish (n := 233) (by rfl) hdvd hcong h (by decide)

private theorem bad_235 (hcong : 5 ^ M (235 - 1) ≡ 1 [MOD M 235]) : False := by
  have hdvd : 2351 ∣ M 235 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 78) (p2 := 78) (p3 := 79) (r1 := 314) (r2 := 314) (r3 := 628) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 2351 = 5 := by decide
  have h := step16 h (b := 1104) (by decide)
  have h := step16 h (b := 38) (by decide)
  have h := step16 h (b := 1935) (by decide)
  have h := step16 h (b := 2166) (by decide)
  have h := step16 h (b := 993) (by decide)
  have h := step16 h (b := 552) (by decide)
  have h := step16 h (b := 632) (by decide)
  have h := step16 h (b := 794) (by decide)
  have h := step16 h (b := 1017) (by decide)
  have h := step16 h (b := 1610) (by decide)
  have h := step16 h (b := 103) (by decide)
  have h := step16 h (b := 964) (by decide)
  have h := step16 h (b := 2143) (by decide)
  have h := step16 h (b := 759) (by decide)
  have h := step4 h (b := 397) (by decide)
  have h := step4 h (b := 316) (by decide)
  have h := step1 h (b := 1114) (by decide)
  have h := step1 h (b := 2019) (by decide)
  exact finish (n := 235) (by rfl) hdvd hcong h (by decide)

private theorem bad_239 (hcong : 5 ^ M (239 - 1) ≡ 1 [MOD M 239]) : False := by
  have hdvd : 1913 ∣ M 239 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 79) (p2 := 79) (p3 := 81) (r1 := 488) (r2 := 488) (r3 := 39) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 1913 = 5 := by decide
  have h := step16 h (b := 206) (by decide)
  have h := step16 h (b := 32) (by decide)
  have h := step16 h (b := 135) (by decide)
  have h := step16 h (b := 1319) (by decide)
  have h := step16 h (b := 247) (by decide)
  have h := step16 h (b := 257) (by decide)
  have h := step16 h (b := 1783) (by decide)
  have h := step16 h (b := 522) (by decide)
  have h := step16 h (b := 544) (by decide)
  have h := step16 h (b := 1037) (by decide)
  have h := step16 h (b := 1272) (by decide)
  have h := step16 h (b := 669) (by decide)
  have h := step16 h (b := 1085) (by decide)
  have h := step16 h (b := 1380) (by decide)
  have h := step4 h (b := 1648) (by decide)
  have h := step4 h (b := 1596) (by decide)
  have h := step4 h (b := 1746) (by decide)
  have h := step1 h (b := 1107) (by decide)
  have h := step1 h (b := 1129) (by decide)
  exact finish (n := 239) (by rfl) hdvd hcong h (by decide)

private theorem bad_241 (hcong : 5 ^ M (241 - 1) ≡ 1 [MOD M 241]) : False := by
  have hdvd : 22000409 ∣ M 241 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 80) (p2 := 80) (p3 := 81) (r1 := 20388455) (r2 := 20388455) (r3 := 18776501) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 22000409 = 5 := by decide
  have h := step16 h (b := 5734519) (by decide)
  have h := step16 h (b := 9470018) (by decide)
  have h := step16 h (b := 16593235) (by decide)
  have h := step16 h (b := 2920831) (by decide)
  have h := step16 h (b := 6088536) (by decide)
  have h := step16 h (b := 10189652) (by decide)
  have h := step16 h (b := 2523463) (by decide)
  have h := step16 h (b := 10742367) (by decide)
  have h := step16 h (b := 6709304) (by decide)
  have h := step16 h (b := 16685381) (by decide)
  have h := step16 h (b := 14001206) (by decide)
  have h := step16 h (b := 21725801) (by decide)
  have h := step16 h (b := 8577052) (by decide)
  have h := step16 h (b := 7752702) (by decide)
  have h := step16 h (b := 16598186) (by decide)
  exact finish (n := 241) (by rfl) hdvd hcong h (by decide)

private theorem bad_245 (hcong : 5 ^ M (245 - 1) ≡ 1 [MOD M 245]) : False := by
  have hdvd : 127 ∣ M 245 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 81) (p2 := 81) (p3 := 83) (r1 := 16) (r2 := 16) (r3 := 64) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 127 = 5 := by decide
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step4 h (b := 94) (by decide)
  exact finish (n := 245) (by rfl) hdvd hcong h (by decide)

private theorem bad_247 (hcong : 5 ^ M (247 - 1) ≡ 1 [MOD M 247]) : False := by
  have hdvd : 8191 ∣ M 247 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 82) (p2 := 82) (p3 := 83) (r1 := 16) (r2 := 16) (r3 := 32) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 8191 = 5 := by decide
  have h := step16 h (b := 4150) (by decide)
  have h := step16 h (b := 4621) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 4150) (by decide)
  have h := step16 h (b := 4621) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 4150) (by decide)
  have h := step16 h (b := 4621) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 4150) (by decide)
  have h := step16 h (b := 4621) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 4150) (by decide)
  have h := step16 h (b := 4621) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step4 h (b := 4150) (by decide)
  have h := step1 h (b := 5018) (by decide)
  have h := step1 h (b := 1190) (by decide)
  exact finish (n := 247) (by rfl) hdvd hcong h (by decide)

private theorem bad_251 (hcong : 5 ^ M (251 - 1) ≡ 1 [MOD M 251]) : False := by
  have hdvd : 503 ∣ M 251 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 83) (p2 := 83) (p3 := 85) (r1 := 322) (r2 := 322) (r3 := 282) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 503 = 5 := by decide
  have h := step16 h (b := 392) (by decide)
  have h := step16 h (b := 98) (by decide)
  have h := step16 h (b := 225) (by decide)
  have h := step16 h (b := 158) (by decide)
  have h := step16 h (b := 172) (by decide)
  have h := step16 h (b := 50) (by decide)
  have h := step16 h (b := 236) (by decide)
  have h := step16 h (b := 398) (by decide)
  have h := step16 h (b := 264) (by decide)
  have h := step16 h (b := 316) (by decide)
  have h := step16 h (b := 161) (by decide)
  have h := step16 h (b := 402) (by decide)
  have h := step16 h (b := 396) (by decide)
  have h := step16 h (b := 438) (by decide)
  have h := step16 h (b := 192) (by decide)
  have h := step4 h (b := 264) (by decide)
  have h := step4 h (b := 225) (by decide)
  have h := step1 h (b := 325) (by decide)
  have h := step1 h (b := 498) (by decide)
  exact finish (n := 251) (by rfl) hdvd hcong h (by decide)

private theorem bad_253 (hcong : 5 ^ M (253 - 1) ≡ 1 [MOD M 253]) : False := by
  have hdvd : 2047 ∣ M 253 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 84) (p2 := 84) (p3 := 85) (r1 := 128) (r2 := 128) (r3 := 256) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 2047 = 5 := by decide
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 625) (by decide)
  have h := step16 h (b := 1669) (by decide)
  have h := step16 h (b := 1084) (by decide)
  have h := step16 h (b := 1076) (by decide)
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 625) (by decide)
  have h := step16 h (b := 1669) (by decide)
  have h := step16 h (b := 1084) (by decide)
  have h := step16 h (b := 1076) (by decide)
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 625) (by decide)
  have h := step16 h (b := 1669) (by decide)
  have h := step16 h (b := 1084) (by decide)
  have h := step16 h (b := 1076) (by decide)
  have h := step4 h (b := 1084) (by decide)
  have h := step4 h (b := 1669) (by decide)
  have h := step4 h (b := 625) (by decide)
  exact finish (n := 253) (by rfl) hdvd hcong h (by decide)

private theorem bad_257 (hcong : 5 ^ M (257 - 1) ≡ 1 [MOD M 257]) : False := by
  have hm : M 257 = 231584178474632390847141970017375815706539969331281128078915168015826259279871 := by
    unfold M; rw [show (257 : ℕ) = (85 + 85) + 87 by rfl, pow_add, pow_add]; norm_num
  have hdvd : 231584178474632390847141970017375815706539969331281128078915168015826259279871 ∣ M 257 := by rw [hm]
  have h : 5 ^ (2 ^ 0) % 231584178474632390847141970017375815706539969331281128078915168015826259279871 = 5 := by decide
  have h := step16 h (b := 108434470382828479996458659776673086488225179564412166366370212174433442784465) (by decide)
  have h := step16 h (b := 146595730038795099714328369176019222832285230140397647313921826926235166972944) (by decide)
  have h := step16 h (b := 3081985092060984635341230841155161205489856939003876903947198038789357187591) (by decide)
  have h := step16 h (b := 77960960086392240467943289178972119223001286188126761671918337044480858541423) (by decide)
  have h := step16 h (b := 101245046076522159308785411192520098560663520942406797825098831217012419199773) (by decide)
  have h := step16 h (b := 18619483704180775725777343696994316160624384092365107063263178444269222305371) (by decide)
  have h := step16 h (b := 3185615093723890100684684566740721536544655431228127468498626665324832841365) (by decide)
  have h := step16 h (b := 167360626030090476025194075298439841759239552119425909351293790427498446223950) (by decide)
  have h := step16 h (b := 90144466842776572187457847915495461276514081294221749478999668247228001481194) (by decide)
  have h := step16 h (b := 89604506366387926257610864556854565828842989387221916273849064217477465157981) (by decide)
  have h := step16 h (b := 39940295186853139067018853312873744413849919489315257935290014363823722652289) (by decide)
  have h := step16 h (b := 189744174224551300123014421317546297334113570497296588968868772990406752338251) (by decide)
  have h := step16 h (b := 113296808294287331686192483134291607083815830642676463761673530709260937789046) (by decide)
  have h := step16 h (b := 115492273218727405991025124394927649438978268039131339951406689470766253130861) (by decide)
  have h := step16 h (b := 147995041119138219985172261662054730421043598017603270990387228861543003736669) (by decide)
  have h := step16 h (b := 124014545908027869281919948645365352303624870282240768886756391195649499373649) (by decide)
  exact finish (n := 257) (by rfl) hdvd hcong h (by decide)

private theorem bad_259 (hcong : 5 ^ M (259 - 1) ≡ 1 [MOD M 259]) : False := by
  have hdvd : 127 ∣ M 259 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 86) (p2 := 86) (p3 := 87) (r1 := 4) (r2 := 4) (r3 := 8) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 127 = 5 := by decide
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step1 h (b := 73) (by decide)
  have h := step1 h (b := 122) (by decide)
  exact finish (n := 259) (by rfl) hdvd hcong h (by decide)

private theorem bad_263 (hcong : 5 ^ M (263 - 1) ≡ 1 [MOD M 263]) : False := by
  have hdvd : 23671 ∣ M 263 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 87) (p2 := 87) (p3 := 89) (r1 := 7479) (r2 := 7479) (r3 := 6245) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 23671 = 5 := by decide
  have h := step16 h (b := 19561) (by decide)
  have h := step16 h (b := 6794) (by decide)
  have h := step16 h (b := 19875) (by decide)
  have h := step16 h (b := 11992) (by decide)
  have h := step16 h (b := 14159) (by decide)
  have h := step16 h (b := 11695) (by decide)
  have h := step16 h (b := 16431) (by decide)
  have h := step16 h (b := 18403) (by decide)
  have h := step16 h (b := 2696) (by decide)
  have h := step16 h (b := 15817) (by decide)
  have h := step16 h (b := 1184) (by decide)
  have h := step16 h (b := 10) (by decide)
  have h := step16 h (b := 12177) (by decide)
  have h := step16 h (b := 12107) (by decide)
  have h := step16 h (b := 6161) (by decide)
  have h := step16 h (b := 21616) (by decide)
  have h := step4 h (b := 2466) (by decide)
  have h := step1 h (b := 21380) (by decide)
  have h := step1 h (b := 17390) (by decide)
  exact finish (n := 263) (by rfl) hdvd hcong h (by decide)

private theorem bad_265 (hcong : 5 ^ M (265 - 1) ≡ 1 [MOD M 265]) : False := by
  have hdvd : 6361 ∣ M 265 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 88) (p2 := 88) (p3 := 89) (r1 := 1743) (r2 := 1743) (r3 := 3486) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 6361 = 5 := by decide
  have h := step16 h (b := 1394) (by decide)
  have h := step16 h (b := 648) (by decide)
  have h := step16 h (b := 1671) (by decide)
  have h := step16 h (b := 5081) (by decide)
  have h := step16 h (b := 4007) (by decide)
  have h := step16 h (b := 5168) (by decide)
  have h := step16 h (b := 6184) (by decide)
  have h := step16 h (b := 697) (by decide)
  have h := step16 h (b := 6321) (by decide)
  have h := step16 h (b := 6351) (by decide)
  have h := step16 h (b := 1589) (by decide)
  have h := step16 h (b := 4945) (by decide)
  have h := step16 h (b := 6356) (by decide)
  have h := step16 h (b := 1394) (by decide)
  have h := step16 h (b := 648) (by decide)
  have h := step16 h (b := 1671) (by decide)
  have h := step4 h (b := 6356) (by decide)
  have h := step4 h (b := 6351) (by decide)
  exact finish (n := 265) (by rfl) hdvd hcong h (by decide)

private theorem bad_269 (hcong : 5 ^ M (269 - 1) ≡ 1 [MOD M 269]) : False := by
  have hdvd : 13822297 ∣ M 269 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 89) (p2 := 89) (p3 := 91) (r1 := 858590) (r2 := 858590) (r3 := 3434360) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 13822297 = 5 := by decide
  have h := step16 h (b := 12721095) (by decide)
  have h := step16 h (b := 9809846) (by decide)
  have h := step16 h (b := 8310345) (by decide)
  have h := step16 h (b := 1897415) (by decide)
  have h := step16 h (b := 5247971) (by decide)
  have h := step16 h (b := 9247699) (by decide)
  have h := step16 h (b := 8473073) (by decide)
  have h := step16 h (b := 9626392) (by decide)
  have h := step16 h (b := 12923124) (by decide)
  have h := step16 h (b := 9683766) (by decide)
  have h := step16 h (b := 1901024) (by decide)
  have h := step16 h (b := 6028696) (by decide)
  have h := step16 h (b := 11272739) (by decide)
  have h := step16 h (b := 7550614) (by decide)
  have h := step16 h (b := 6620058) (by decide)
  have h := step16 h (b := 7335240) (by decide)
  have h := step4 h (b := 8693776) (by decide)
  have h := step4 h (b := 1813979) (by decide)
  have h := step4 h (b := 12581190) (by decide)
  exact finish (n := 269) (by rfl) hdvd hcong h (by decide)

private theorem bad_271 (hcong : 5 ^ M (271 - 1) ≡ 1 [MOD M 271]) : False := by
  have hm : M 271 = 3794275180128377091639574036764685364535950857523710002444946112771297432041422847 := by
    unfold M; rw [show (271 : ℕ) = (90 + 90) + 91 by rfl, pow_add, pow_add]; norm_num
  have hdvd : 3794275180128377091639574036764685364535950857523710002444946112771297432041422847 ∣ M 271 := by rw [hm]
  have h : 5 ^ (2 ^ 0) % 3794275180128377091639574036764685364535950857523710002444946112771297432041422847 = 5 := by decide
  have h := step16 h (b := 2241120258567513972695032755316916261995634707605701328231456377640711922786659581) (by decide)
  have h := step16 h (b := 2141110511887820960539108839870220393362803149958111512539212574214154644914850171) (by decide)
  have h := step16 h (b := 1309286222006556469284522713319990823195618459006817067881950878713778779299570424) (by decide)
  have h := step16 h (b := 436412586270655237075503900582108281664347495442952577064373295485336883857467878) (by decide)
  have h := step16 h (b := 1636043598648013582773857837251106484384340230225268610723352514890653373590337116) (by decide)
  have h := step16 h (b := 2026499442583663715167428007485228976090968057585337070801271673024462569699979881) (by decide)
  have h := step16 h (b := 1859135722953665410410614145086133899773257757190894942192400660664894859274994435) (by decide)
  have h := step16 h (b := 2027946423130392851260422354485325439615550209136327172457386430929817543536248398) (by decide)
  have h := step16 h (b := 2751256557777070062914941047714594049013981611519472910080605133188469250598642232) (by decide)
  have h := step16 h (b := 2889008503652687243877782270706542164370371462754010016725688144752401880156619203) (by decide)
  have h := step16 h (b := 466302873474329789197334022699114528617553182283064455459820062879407827059763451) (by decide)
  have h := step16 h (b := 24135262039009442141664249340048484026933961211740576750015570222019498444867866) (by decide)
  have h := step16 h (b := 1158769237857604358927685676341312205073850885154795634638170053365042761194262468) (by decide)
  have h := step16 h (b := 771301259465769681839192987811002046336242192608572890717780360368951691792384968) (by decide)
  have h := step16 h (b := 56059223068089206935301783659044140265927418243149259131971506757878359502808342) (by decide)
  have h := step16 h (b := 1366180787921374161857040571249570768875398452409713404569183334686163937538794010) (by decide)
  have h := step4 h (b := 1913924827257189231545709679712260956864454808937251516757312992639678091580188772) (by decide)
  have h := step4 h (b := 789663138968117315328989991414923255353872914041427820971814925080834865964858232) (by decide)
  have h := step4 h (b := 2477387821828406906855391972595883007016131768268884563659877345684502497544110975) (by decide)
  have h := step1 h (b := 2133528911564058928547439608050005314028859937778489846453346337853474290224220988) (by decide)
  have h := step1 h (b := 1759196905442617549849883763570513803429926183639694827623326868589741245660822761) (by decide)
  exact finish (n := 271) (by rfl) hdvd hcong h (by decide)

private theorem bad_275 (hcong : 5 ^ M (275 - 1) ≡ 1 [MOD M 275]) : False := by
  have hdvd : 2047 ∣ M 275 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 91) (p2 := 91) (p3 := 93) (r1 := 8) (r2 := 8) (r3 := 32) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 2047 = 5 := by decide
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 625) (by decide)
  have h := step16 h (b := 1669) (by decide)
  have h := step16 h (b := 1084) (by decide)
  have h := step16 h (b := 1076) (by decide)
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 625) (by decide)
  have h := step16 h (b := 1669) (by decide)
  have h := step16 h (b := 1084) (by decide)
  have h := step16 h (b := 1076) (by decide)
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 625) (by decide)
  have h := step16 h (b := 1669) (by decide)
  have h := step16 h (b := 1084) (by decide)
  have h := step16 h (b := 1076) (by decide)
  have h := step16 h (b := 1990) (by decide)
  have h := step16 h (b := 625) (by decide)
  have h := step1 h (b := 1695) (by decide)
  have h := step1 h (b := 1084) (by decide)
  exact finish (n := 275) (by rfl) hdvd hcong h (by decide)

private theorem bad_277 (hcong : 5 ^ M (277 - 1) ≡ 1 [MOD M 277]) : False := by
  have hdvd : 1121297 ∣ M 277 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 92) (p2 := 92) (p3 := 93) (r1 := 110119) (r2 := 110119) (r3 := 220238) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 1121297 = 5 := by decide
  have h := step16 h (b := 669598) (by decide)
  have h := step16 h (b := 600023) (by decide)
  have h := step16 h (b := 451915) (by decide)
  have h := step16 h (b := 779931) (by decide)
  have h := step16 h (b := 262889) (by decide)
  have h := step16 h (b := 151830) (by decide)
  have h := step16 h (b := 439003) (by decide)
  have h := step16 h (b := 1034145) (by decide)
  have h := step16 h (b := 184321) (by decide)
  have h := step16 h (b := 352736) (by decide)
  have h := step16 h (b := 680706) (by decide)
  have h := step16 h (b := 1035722) (by decide)
  have h := step16 h (b := 723661) (by decide)
  have h := step16 h (b := 614186) (by decide)
  have h := step16 h (b := 542324) (by decide)
  have h := step16 h (b := 913966) (by decide)
  have h := step16 h (b := 189630) (by decide)
  have h := step4 h (b := 543218) (by decide)
  exact finish (n := 277) (by rfl) hdvd hcong h (by decide)

private theorem bad_281 (hcong : 5 ^ M (281 - 1) ≡ 1 [MOD M 281]) : False := by
  have hdvd : 80929 ∣ M 281 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 93) (p2 := 93) (p3 := 95) (r1 := 62251) (r2 := 62251) (r3 := 6217) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 80929 = 5 := by decide
  have h := step16 h (b := 51792) (by decide)
  have h := step16 h (b := 22051) (by decide)
  have h := step16 h (b := 60596) (by decide)
  have h := step16 h (b := 50006) (by decide)
  have h := step16 h (b := 4011) (by decide)
  have h := step16 h (b := 51775) (by decide)
  have h := step16 h (b := 65460) (by decide)
  have h := step16 h (b := 64212) (by decide)
  have h := step16 h (b := 32777) (by decide)
  have h := step16 h (b := 56178) (by decide)
  have h := step16 h (b := 37300) (by decide)
  have h := step16 h (b := 64223) (by decide)
  have h := step16 h (b := 25532) (by decide)
  have h := step16 h (b := 22860) (by decide)
  have h := step16 h (b := 61084) (by decide)
  have h := step16 h (b := 19382) (by decide)
  have h := step16 h (b := 79285) (by decide)
  have h := step4 h (b := 36451) (by decide)
  have h := step4 h (b := 28465) (by decide)
  exact finish (n := 281) (by rfl) hdvd hcong h (by decide)

private theorem bad_283 (hcong : 5 ^ M (283 - 1) ≡ 1 [MOD M 283]) : False := by
  have hdvd : 9623 ∣ M 283 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 94) (p2 := 94) (p3 := 95) (r1 := 6901) (r2 := 6901) (r3 := 4179) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 9623 = 5 := by decide
  have h := step16 h (b := 4122) (by decide)
  have h := step16 h (b := 4809) (by decide)
  have h := step16 h (b := 7072) (by decide)
  have h := step16 h (b := 4288) (by decide)
  have h := step16 h (b := 9042) (by decide)
  have h := step16 h (b := 2418) (by decide)
  have h := step16 h (b := 1817) (by decide)
  have h := step16 h (b := 1354) (by decide)
  have h := step16 h (b := 4128) (by decide)
  have h := step16 h (b := 221) (by decide)
  have h := step16 h (b := 7861) (by decide)
  have h := step16 h (b := 8214) (by decide)
  have h := step16 h (b := 2921) (by decide)
  have h := step16 h (b := 4836) (by decide)
  have h := step16 h (b := 7234) (by decide)
  have h := step16 h (b := 4988) (by decide)
  have h := step16 h (b := 1032) (by decide)
  have h := step4 h (b := 2095) (by decide)
  have h := step4 h (b := 4876) (by decide)
  have h := step1 h (b := 6566) (by decide)
  have h := step1 h (b := 1316) (by decide)
  exact finish (n := 283) (by rfl) hdvd hcong h (by decide)

private theorem bad_287 (hcong : 5 ^ M (287 - 1) ≡ 1 [MOD M 287]) : False := by
  have hdvd : 127 ∣ M 287 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 95) (p2 := 95) (p3 := 97) (r1 := 16) (r2 := 16) (r3 := 64) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 127 = 5 := by decide
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step4 h (b := 122) (by decide)
  have h := step4 h (b := 94) (by decide)
  have h := step4 h (b := 117) (by decide)
  have h := step1 h (b := 100) (by decide)
  have h := step1 h (b := 94) (by decide)
  exact finish (n := 287) (by rfl) hdvd hcong h (by decide)

private theorem bad_289 (hcong : 5 ^ M (289 - 1) ≡ 1 [MOD M 289]) : False := by
  have hdvd : 12761663 ∣ M 289 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 96) (p2 := 96) (p3 := 97) (r1 := 7379055) (r2 := 7379055) (r3 := 1996447) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 12761663 = 5 := by decide
  have h := step16 h (b := 2380076) (by decide)
  have h := step16 h (b := 3107466) (by decide)
  have h := step16 h (b := 4328341) (by decide)
  have h := step16 h (b := 1873436) (by decide)
  have h := step16 h (b := 4830319) (by decide)
  have h := step16 h (b := 191717) (by decide)
  have h := step16 h (b := 11064232) (by decide)
  have h := step16 h (b := 12226603) (by decide)
  have h := step16 h (b := 8720848) (by decide)
  have h := step16 h (b := 1227415) (by decide)
  have h := step16 h (b := 7070401) (by decide)
  have h := step16 h (b := 12748842) (by decide)
  have h := step16 h (b := 10777483) (by decide)
  have h := step16 h (b := 10185687) (by decide)
  have h := step16 h (b := 7845758) (by decide)
  have h := step16 h (b := 553429) (by decide)
  have h := step16 h (b := 9756734) (by decide)
  have h := step16 h (b := 6098613) (by decide)
  exact finish (n := 289) (by rfl) hdvd hcong h (by decide)

private theorem bad_293 (hcong : 5 ^ M (293 - 1) ≡ 1 [MOD M 293]) : False := by
  have hm : M 293 = 15914343565113172548972231940698266883214596825515126958094847260581103904401068017057791 := by
    unfold M; rw [show (293 : ℕ) = (97 + 97) + 99 by rfl, pow_add, pow_add]; norm_num
  have hdvd : 15914343565113172548972231940698266883214596825515126958094847260581103904401068017057791 ∣ M 293 := by rw [hm]
  have h : 5 ^ (2 ^ 0) % 15914343565113172548972231940698266883214596825515126958094847260581103904401068017057791 = 5 := by decide
  have h := step16 h (b := 12547557027792146580712491586192064150795431438693627137605131694069867364384636673922218) (by decide)
  have h := step16 h (b := 4314766529861550834155881072374870877503549964152051322466976578535063154371110718095091) (by decide)
  have h := step16 h (b := 2897926974106183564846086447567194443215082982970115900354856975859476298251962941150566) (by decide)
  have h := step16 h (b := 8955989121173108664657887920955739608497163887653811530572995253102881805299840638690181) (by decide)
  have h := step16 h (b := 8566232218659829064014477119883507401706180668895556780501006925088779629433691348818551) (by decide)
  have h := step16 h (b := 6116571128953296361789412546833141974336186613327449391282347858249532525335488815040503) (by decide)
  have h := step16 h (b := 3630042149767404983780296280375380351313929065583658780624053056197896408100823527399806) (by decide)
  have h := step16 h (b := 4977524683286787096653262188029806429478795288100303975188234927165896517307478741985407) (by decide)
  have h := step16 h (b := 120173912347715296831851279496475030316622384367698363126968821070990339586200103879759) (by decide)
  have h := step16 h (b := 12970203179531792418875990194837667217338416171379127909203313545695622165760540684756475) (by decide)
  have h := step16 h (b := 15804520350319387177639643393176704254353549904236083074240831234709038642559138464936701) (by decide)
  have h := step16 h (b := 5005030034358305787349144743667248884642180135373095833149668391467780659981701484103289) (by decide)
  have h := step16 h (b := 9995393138376452327283040653039387055911587470585196042657856191966227077824764598062434) (by decide)
  have h := step16 h (b := 2750550819851719857161460838197928392159642459294761680736381112470752406734104271263876) (by decide)
  have h := step16 h (b := 6618074406595943727972546435066089098971752153033681275773471561290608110081033593920705) (by decide)
  have h := step16 h (b := 11983024400151361826343573765187160367635378700039897827708293373039417396119345514945604) (by decide)
  have h := step16 h (b := 12503811257376677593411535655027601924061313797145309527160421323483186611671303519082722) (by decide)
  have h := step16 h (b := 3241763295317940255655404027503959726866883653417059046592437464987004271620341764822795) (by decide)
  have h := step4 h (b := 11986858286422638061641797833033461797636762906197012087580886675965246120144449102829582) (by decide)
  exact finish (n := 293) (by rfl) hdvd hcong h (by decide)

private theorem bad_295 (hcong : 5 ^ M (295 - 1) ≡ 1 [MOD M 295]) : False := by
  have hdvd : 4721 ∣ M 295 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 98) (p2 := 98) (p3 := 99) (r1 := 4199) (r2 := 4199) (r3 := 3677) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 4721 = 5 := by decide
  have h := step16 h (b := 4261) (by decide)
  have h := step16 h (b := 873) (by decide)
  have h := step16 h (b := 4203) (by decide)
  have h := step16 h (b := 1756) (by decide)
  have h := step16 h (b := 197) (by decide)
  have h := step16 h (b := 3541) (by decide)
  have h := step16 h (b := 3925) (by decide)
  have h := step16 h (b := 3374) (by decide)
  have h := step16 h (b := 4117) (by decide)
  have h := step16 h (b := 3666) (by decide)
  have h := step16 h (b := 869) (by decide)
  have h := step16 h (b := 4106) (by decide)
  have h := step16 h (b := 2308) (by decide)
  have h := step16 h (b := 137) (by decide)
  have h := step16 h (b := 2543) (by decide)
  have h := step16 h (b := 1583) (by decide)
  have h := step16 h (b := 3446) (by decide)
  have h := step16 h (b := 1683) (by decide)
  have h := step4 h (b := 869) (by decide)
  have h := step1 h (b := 4522) (by decide)
  have h := step1 h (b := 1833) (by decide)
  exact finish (n := 295) (by rfl) hdvd hcong h (by decide)

private theorem bad_299 (hcong : 5 ^ M (299 - 1) ≡ 1 [MOD M 299]) : False := by
  have hdvd : 8191 ∣ M 299 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 99) (p2 := 99) (p3 := 101) (r1 := 256) (r2 := 256) (r3 := 1024) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 8191 = 5 := by decide
  have h := step16 h (b := 4150) (by decide)
  have h := step16 h (b := 4621) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 4150) (by decide)
  have h := step16 h (b := 4621) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 4150) (by decide)
  have h := step16 h (b := 4621) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 4150) (by decide)
  have h := step16 h (b := 4621) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 4150) (by decide)
  have h := step16 h (b := 4621) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step16 h (b := 4150) (by decide)
  have h := step16 h (b := 4621) (by decide)
  have h := step16 h (b := 5) (by decide)
  have h := step4 h (b := 4150) (by decide)
  have h := step4 h (b := 4621) (by decide)
  have h := step1 h (b := 7895) (by decide)
  have h := step1 h (b := 5706) (by decide)
  exact finish (n := 299) (by rfl) hdvd hcong h (by decide)

private theorem bad_301 (hcong : 5 ^ M (301 - 1) ≡ 1 [MOD M 301]) : False := by
  have hdvd : 127 ∣ M 301 := by
    exact dvd_M_of_mod (by decide) (pow2_mod_split3 (p1 := 100) (p2 := 100) (p3 := 101) (r1 := 4) (r2 := 4) (r3 := 8) rfl (by norm_num) (by norm_num) (by norm_num) (by decide))
  have h : 5 ^ (2 ^ 0) % 127 = 5 := by decide
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step16 h (b := 94) (by decide)
  have h := step16 h (b := 117) (by decide)
  have h := step16 h (b := 122) (by decide)
  have h := step4 h (b := 94) (by decide)
  have h := step4 h (b := 117) (by decide)
  have h := step4 h (b := 122) (by decide)
  exact finish (n := 301) (by rfl) hdvd hcong h (by decide)

private theorem odd_cases (n : ℕ) (hlo : 1 < n) (hhi : n ≤ 301) (_hodd : n % 2 = 1)
    (h3 : n % 3 ≠ 0) (hh : isHit n = false) (hcong : 5 ^ M (n - 1) ≡ 1 [MOD M n]) : False := by
  have hmem : ∀ k : Fin 51,
      let a := 6 * k.val + 1
      let b := 6 * k.val + 5
      (1 < a → a ≤ 301 → isHit a = false → a ∈ [7, 11, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59, 65, 67, 71, 73, 77, 79, 83, 85, 91, 95, 97, 101, 103, 107, 109, 113, 115, 119, 121, 125, 127, 131, 133, 137, 139, 143, 145, 149, 151, 155, 157, 161, 163, 167, 169, 173, 175, 179, 181, 185, 187, 191, 193, 197, 199, 203, 205, 209, 211, 215, 217, 221, 223, 227, 229, 233, 235, 239, 241, 245, 247, 251, 253, 257, 259, 263, 265, 269, 271, 275, 277, 281, 283, 287, 289, 293, 295, 299, 301]) ∧
      (1 < b → b ≤ 301 → isHit b = false → b ∈ [7, 11, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59, 65, 67, 71, 73, 77, 79, 83, 85, 91, 95, 97, 101, 103, 107, 109, 113, 115, 119, 121, 125, 127, 131, 133, 137, 139, 143, 145, 149, 151, 155, 157, 161, 163, 167, 169, 173, 175, 179, 181, 185, 187, 191, 193, 197, 199, 203, 205, 209, 211, 215, 217, 221, 223, 227, 229, 233, 235, 239, 241, 245, 247, 251, 253, 257, 259, 263, 265, 269, 271, 275, 277, 281, 283, 287, 289, 293, 295, 299, 301]) := by
    intro k; fin_cases k <;> decide
  have : n ∈ [7, 11, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59, 65, 67, 71, 73, 77, 79, 83, 85, 91, 95, 97, 101, 103, 107, 109, 113, 115, 119, 121, 125, 127, 131, 133, 137, 139, 143, 145, 149, 151, 155, 157, 161, 163, 167, 169, 173, 175, 179, 181, 185, 187, 191, 193, 197, 199, 203, 205, 209, 211, 215, 217, 221, 223, 227, 229, 233, 235, 239, 241, 245, 247, 251, 253, 257, 259, 263, 265, 269, 271, 275, 277, 281, 283, 287, 289, 293, 295, 299, 301] := by
    have hk : n / 6 < 51 := by omega
    have hmod : n % 6 = 1 ∨ n % 6 = 5 := by omega
    rcases hmod with hm1 | hm5
    · have := (hmem ⟨n / 6, hk⟩).1
      rw [show 6 * (n / 6) + 1 = n by omega] at this
      exact this hlo hhi hh
    · have := (hmem ⟨n / 6, hk⟩).2
      rw [show 6 * (n / 6) + 5 = n by omega] at this
      exact this hlo hhi hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | this
  · exact bad_7 hcong
  rcases this with rfl | this
  · exact bad_11 hcong
  rcases this with rfl | this
  · exact bad_19 hcong
  rcases this with rfl | this
  · exact bad_23 hcong
  rcases this with rfl | this
  · exact bad_25 hcong
  rcases this with rfl | this
  · exact bad_29 hcong
  rcases this with rfl | this
  · exact bad_31 hcong
  rcases this with rfl | this
  · exact bad_35 hcong
  rcases this with rfl | this
  · exact bad_37 hcong
  rcases this with rfl | this
  · exact bad_41 hcong
  rcases this with rfl | this
  · exact bad_43 hcong
  rcases this with rfl | this
  · exact bad_47 hcong
  rcases this with rfl | this
  · exact bad_49 hcong
  rcases this with rfl | this
  · exact bad_53 hcong
  rcases this with rfl | this
  · exact bad_55 hcong
  rcases this with rfl | this
  · exact bad_59 hcong
  rcases this with rfl | this
  · exact bad_65 hcong
  rcases this with rfl | this
  · exact bad_67 hcong
  rcases this with rfl | this
  · exact bad_71 hcong
  rcases this with rfl | this
  · exact bad_73 hcong
  rcases this with rfl | this
  · exact bad_77 hcong
  rcases this with rfl | this
  · exact bad_79 hcong
  rcases this with rfl | this
  · exact bad_83 hcong
  rcases this with rfl | this
  · exact bad_85 hcong
  rcases this with rfl | this
  · exact bad_91 hcong
  rcases this with rfl | this
  · exact bad_95 hcong
  rcases this with rfl | this
  · exact bad_97 hcong
  rcases this with rfl | this
  · exact bad_101 hcong
  rcases this with rfl | this
  · exact bad_103 hcong
  rcases this with rfl | this
  · exact bad_107 hcong
  rcases this with rfl | this
  · exact bad_109 hcong
  rcases this with rfl | this
  · exact bad_113 hcong
  rcases this with rfl | this
  · exact bad_115 hcong
  rcases this with rfl | this
  · exact bad_119 hcong
  rcases this with rfl | this
  · exact bad_121 hcong
  rcases this with rfl | this
  · exact bad_125 hcong
  rcases this with rfl | this
  · exact bad_127 hcong
  rcases this with rfl | this
  · exact bad_131 hcong
  rcases this with rfl | this
  · exact bad_133 hcong
  rcases this with rfl | this
  · exact bad_137 hcong
  rcases this with rfl | this
  · exact bad_139 hcong
  rcases this with rfl | this
  · exact bad_143 hcong
  rcases this with rfl | this
  · exact bad_145 hcong
  rcases this with rfl | this
  · exact bad_149 hcong
  rcases this with rfl | this
  · exact bad_151 hcong
  rcases this with rfl | this
  · exact bad_155 hcong
  rcases this with rfl | this
  · exact bad_157 hcong
  rcases this with rfl | this
  · exact bad_161 hcong
  rcases this with rfl | this
  · exact bad_163 hcong
  rcases this with rfl | this
  · exact bad_167 hcong
  rcases this with rfl | this
  · exact bad_169 hcong
  rcases this with rfl | this
  · exact bad_173 hcong
  rcases this with rfl | this
  · exact bad_175 hcong
  rcases this with rfl | this
  · exact bad_179 hcong
  rcases this with rfl | this
  · exact bad_181 hcong
  rcases this with rfl | this
  · exact bad_185 hcong
  rcases this with rfl | this
  · exact bad_187 hcong
  rcases this with rfl | this
  · exact bad_191 hcong
  rcases this with rfl | this
  · exact bad_193 hcong
  rcases this with rfl | this
  · exact bad_197 hcong
  rcases this with rfl | this
  · exact bad_199 hcong
  rcases this with rfl | this
  · exact bad_203 hcong
  rcases this with rfl | this
  · exact bad_205 hcong
  rcases this with rfl | this
  · exact bad_209 hcong
  rcases this with rfl | this
  · exact bad_211 hcong
  rcases this with rfl | this
  · exact bad_215 hcong
  rcases this with rfl | this
  · exact bad_217 hcong
  rcases this with rfl | this
  · exact bad_221 hcong
  rcases this with rfl | this
  · exact bad_223 hcong
  rcases this with rfl | this
  · exact bad_227 hcong
  rcases this with rfl | this
  · exact bad_229 hcong
  rcases this with rfl | this
  · exact bad_233 hcong
  rcases this with rfl | this
  · exact bad_235 hcong
  rcases this with rfl | this
  · exact bad_239 hcong
  rcases this with rfl | this
  · exact bad_241 hcong
  rcases this with rfl | this
  · exact bad_245 hcong
  rcases this with rfl | this
  · exact bad_247 hcong
  rcases this with rfl | this
  · exact bad_251 hcong
  rcases this with rfl | this
  · exact bad_253 hcong
  rcases this with rfl | this
  · exact bad_257 hcong
  rcases this with rfl | this
  · exact bad_259 hcong
  rcases this with rfl | this
  · exact bad_263 hcong
  rcases this with rfl | this
  · exact bad_265 hcong
  rcases this with rfl | this
  · exact bad_269 hcong
  rcases this with rfl | this
  · exact bad_271 hcong
  rcases this with rfl | this
  · exact bad_275 hcong
  rcases this with rfl | this
  · exact bad_277 hcong
  rcases this with rfl | this
  · exact bad_281 hcong
  rcases this with rfl | this
  · exact bad_283 hcong
  rcases this with rfl | this
  · exact bad_287 hcong
  rcases this with rfl | this
  · exact bad_289 hcong
  rcases this with rfl | this
  · exact bad_293 hcong
  rcases this with rfl | this
  · exact bad_295 hcong
  rcases this with rfl | this
  · exact bad_299 hcong
  subst this
  exact bad_301 hcong

theorem OMA.solution : OMA.R_oeis_a145040_R1_H2_R1.H1 := by
  intro n hlo hhi hcong
  by_cases hev : n % 2 = 0
  · exact (even_impossible hlo hev hcong).elim
  · by_cases h3 : n % 3 = 0
    · exact (mod3_impossible hlo h3 hcong).elim
    · by_cases hh : isHit n = true
      · exact inSeq_of_isHit hh
      · exact (odd_cases n hlo hhi (by omega) h3 (Bool.eq_false_iff.mpr hh) hcong).elim
