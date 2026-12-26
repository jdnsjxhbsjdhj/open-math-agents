import OMAReductions.R_oeis_a294730_R1_H2_R1
import Mathlib

open OMA.S_oeis_a294730

private lemma eleven_div (q : ℕ) : 11 ∣ 2 * 3 ^ (30 * q + 18) + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  have hpow : (3 : ℕ) ^ (30 * q + 18) ≡ 5 [MOD 11] := by
    rw [show 30 * q + 18 = 5 * (6 * q + 3) + 3 by omega, pow_add, pow_mul]
    have h1 := ((show (3 : ℕ) ^ 5 ≡ 1 [MOD 11] by decide).pow (6 * q + 3)).mul
      (show (3 : ℕ) ^ 3 ≡ 5 [MOD 11] by decide)
    rwa [one_pow, one_mul] at h1
  change 3 ^ (30 * q + 18) % 11 = 5 at hpow
  omega

private lemma seventeen_div_sub (q : ℕ) : 17 ∣ 2 * 3 ^ (48 * q + 18) - 1 := by
  apply Nat.dvd_of_mod_eq_zero
  have hpow : (3 : ℕ) ^ (48 * q + 18) ≡ 9 [MOD 17] := by
    rw [show 48 * q + 18 = 16 * (3 * q + 1) + 2 by omega, pow_add, pow_mul]
    have h1 := ((show (3 : ℕ) ^ 16 ≡ 1 [MOD 17] by decide).pow (3 * q + 1)).mul
      (show (3 : ℕ) ^ 2 ≡ 9 [MOD 17] by decide)
    rwa [one_pow, one_mul] at h1
  change 3 ^ (48 * q + 18) % 17 = 9 at hpow
  have hge : 1 ≤ 3 ^ (48 * q + 18) := Nat.one_le_pow _ _ (by decide)
  omega

private lemma seventeen_div_add (q : ℕ) : 17 ∣ 2 * 3 ^ (48 * q + 42) + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  have hpow : (3 : ℕ) ^ (48 * q + 42) ≡ 8 [MOD 17] := by
    rw [show 48 * q + 42 = 16 * (3 * q + 2) + 10 by omega, pow_add, pow_mul]
    have h1 := ((show (3 : ℕ) ^ 16 ≡ 1 [MOD 17] by decide).pow (3 * q + 2)).mul
      (show (3 : ℕ) ^ 10 ≡ 8 [MOD 17] by decide)
    rwa [one_pow, one_mul] at h1
  change 3 ^ (48 * q + 42) % 17 = 8 at hpow
  omega

theorem OMA.solution : OMA.R_oeis_a294730_R1_H2_R1.H1 := by
  intro n hp h6 hres htw
  rcases hres with h5 | h24
  · have hn18 : 19 ≤ n := by omega
    have hexp : n - 1 = 30 * ((n - 1) / 30) + 18 := by omega
    have hd : 11 ∣ 2 * 3 ^ (n - 1) + 1 := hexp ▸ eleven_div ((n - 1) / 30)
    have hbig : 3 ^ 18 ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rcases (Nat.dvd_prime htw.2).mp hd with h | h
    · omega
    · norm_num at hbig; omega
  · have hn19 : 19 ≤ n := by omega
    have h48 : n % 48 = 19 ∨ n % 48 = 43 := by omega
    rcases h48 with ha | hb
    · have hexp : n - 1 = 48 * ((n - 1) / 48) + 18 := by omega
      have hd : 17 ∣ 2 * 3 ^ (n - 1) - 1 := hexp ▸ seventeen_div_sub ((n - 1) / 48)
      have hbig : 3 ^ 18 ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      rcases (Nat.dvd_prime htw.1).mp hd with h | h
      · omega
      · norm_num at hbig; omega
    · have hexp : n - 1 = 48 * ((n - 1) / 48) + 42 := by omega
      have hd : 17 ∣ 2 * 3 ^ (n - 1) + 1 := hexp ▸ seventeen_div_add ((n - 1) / 48)
      have hbig : 3 ^ 18 ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      rcases (Nat.dvd_prime htw.2).mp hd with h | h
      · omega
      · norm_num at hbig; omega
