import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
For `512 < n ≤ 812` with `n = 2 * m ^ 2`, we have `17 ≤ m ≤ 20`, so `n ∈ {578, 648, 722, 800}`.
We verify that the `σ₁ - 1` orbit from each of these four values reaches a prime:
- `578` reaches `6719` in 10 steps,
- `648` reaches `3119` in 3 steps,
- `722` reaches `2399` in 3 steps,
- `800` reaches `16103` in 11 steps.
-/

private abbrev f (m : ℕ) : ℕ := ArithmeticFunction.sigma 1 m - 1

private def noDvd (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | k + 2 => (n % (k + 2) != 0) && noDvd n (k + 1)

private lemma noDvd_sound {n : ℕ} : ∀ s, noDvd n s = true → ∀ d, 2 ≤ d → d ≤ s → ¬ d ∣ n
  | 0, _, _, hd, hle => by omega
  | 1, _, _, hd, hle => by omega
  | k + 2, h, d, hd, hle => by
    simp only [noDvd, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact fun hdvd => h.1 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact noDvd_sound (k + 1) h.2 d hd (by omega)

private lemma prime_of_noDvd {n s : ℕ} (h1 : 2 ≤ n) (hs : n < (s + 1) ^ 2)
    (h : noDvd n s = true) : n.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨h1, fun d hd2 hdlt hdvd => ?_⟩
  by_cases hds : d ≤ s
  · exact noDvd_sound s h d hd2 hds hdvd
  · have hq_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hdvd
    have hq_mul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hq2 : 2 ≤ n / d := by nlinarith
    have hqs : n / d ≤ s := by nlinarith
    exact noDvd_sound s h (n / d) hq2 hqs hq_dvd

private lemma f_pp2 {p q a b n m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcop : Nat.Coprime (p ^ a) (q ^ b))
    (hn : n = p ^ a * q ^ b)
    (hm : (∑ j ∈ Finset.range (a + 1), p ^ j) * (∑ j ∈ Finset.range (b + 1), q ^ j) - 1 = m) :
    f n = m := by
  unfold f
  rw [hn, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_apply_prime_pow hp, ArithmeticFunction.sigma_apply_prime_pow hq]
  simpa using hm

private lemma f_pp3 {p q r a b c n m : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hcop1 : Nat.Coprime (p ^ a * q ^ b) (r ^ c)) (hcop2 : Nat.Coprime (p ^ a) (q ^ b))
    (hn : n = p ^ a * q ^ b * r ^ c)
    (hm : (∑ j ∈ Finset.range (a + 1), p ^ j) * (∑ j ∈ Finset.range (b + 1), q ^ j) *
      (∑ j ∈ Finset.range (c + 1), r ^ j) - 1 = m) :
    f n = m := by
  unfold f
  rw [hn, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2,
    ArithmeticFunction.sigma_apply_prime_pow hp, ArithmeticFunction.sigma_apply_prime_pow hq,
    ArithmeticFunction.sigma_apply_prime_pow hr]
  simpa using hm

private lemma orbit_578 : (f^[10] 578).Prime := by
  have h0 : f 578 = 920 := f_pp2 (p := 2) (q := 17) (a := 1) (b := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : f 920 = 2159 := f_pp3 (p := 2) (q := 5) (r := 23) (a := 3) (b := 1) (c := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : f 2159 = 2303 := f_pp2 (p := 17) (q := 127) (a := 1) (b := 1)
    (by decide) (prime_of_noDvd (s := 11) (by decide) (by decide) rfl)
    (by decide) (by decide) (by decide)
  have h3 : f 2303 = 2735 := f_pp2 (p := 7) (q := 47) (a := 2) (b := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : f 2735 = 3287 := f_pp2 (p := 5) (q := 547) (a := 1) (b := 1)
    (by decide) (prime_of_noDvd (s := 23) (by decide) (by decide) rfl)
    (by decide) (by decide) (by decide)
  have h5 : f 3287 = 3479 := f_pp2 (p := 19) (q := 173) (a := 1) (b := 1)
    (by decide) (prime_of_noDvd (s := 13) (by decide) (by decide) rfl)
    (by decide) (by decide) (by decide)
  have h6 : f 3479 = 4103 := f_pp2 (p := 7) (q := 71) (a := 2) (b := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7 : f 4103 = 4487 := f_pp2 (p := 11) (q := 373) (a := 1) (b := 1)
    (by decide) (prime_of_noDvd (s := 19) (by decide) (by decide) rfl)
    (by decide) (by decide) (by decide)
  have h8 : f 4487 = 5135 := f_pp2 (p := 7) (q := 641) (a := 1) (b := 1)
    (by decide) (prime_of_noDvd (s := 25) (by decide) (by decide) rfl)
    (by decide) (by decide) (by decide)
  have h9 : f 5135 = 6719 := f_pp3 (p := 5) (q := 13) (r := 79) (a := 1) (b := 1) (c := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  exact prime_of_noDvd (s := 81) (by decide) (by decide) rfl

private lemma orbit_648 : (f^[3] 648).Prime := by
  have h0 : f 648 = 1814 := f_pp2 (p := 2) (q := 3) (a := 3) (b := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : f 1814 = 2723 := f_pp2 (p := 2) (q := 907) (a := 1) (b := 1)
    (by decide) (prime_of_noDvd (s := 30) (by decide) (by decide) rfl)
    (by decide) (by decide) (by decide)
  have h2 : f 2723 = 3119 := f_pp2 (p := 7) (q := 389) (a := 1) (b := 1)
    (by decide) (prime_of_noDvd (s := 19) (by decide) (by decide) rfl)
    (by decide) (by decide) (by decide)
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, h0, h1, h2]
  exact prime_of_noDvd (s := 55) (by decide) (by decide) rfl

private lemma orbit_722 : (f^[3] 722).Prime := by
  have h0 : f 722 = 1142 := f_pp2 (p := 2) (q := 19) (a := 1) (b := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : f 1142 = 1715 := f_pp2 (p := 2) (q := 571) (a := 1) (b := 1)
    (by decide) (prime_of_noDvd (s := 23) (by decide) (by decide) rfl)
    (by decide) (by decide) (by decide)
  have h2 : f 1715 = 2399 := f_pp2 (p := 5) (q := 7) (a := 1) (b := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, h0, h1, h2]
  exact prime_of_noDvd (s := 48) (by decide) (by decide) rfl

private lemma orbit_800 : (f^[11] 800).Prime := by
  have h0 : f 800 = 1952 := f_pp2 (p := 2) (q := 5) (a := 5) (b := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : f 1952 = 3905 := f_pp2 (p := 2) (q := 61) (a := 5) (b := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : f 3905 = 5183 := f_pp3 (p := 5) (q := 11) (r := 71) (a := 1) (b := 1) (c := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : f 5183 = 5327 := f_pp2 (p := 71) (q := 73) (a := 1) (b := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : f 5327 = 6095 := f_pp2 (p := 7) (q := 761) (a := 1) (b := 1)
    (by decide) (prime_of_noDvd (s := 27) (by decide) (by decide) rfl)
    (by decide) (by decide) (by decide)
  have h5 : f 6095 = 7775 := f_pp3 (p := 5) (q := 23) (r := 53) (a := 1) (b := 1) (c := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 : f 7775 = 9671 := f_pp2 (p := 5) (q := 311) (a := 2) (b := 1)
    (by decide) (prime_of_noDvd (s := 17) (by decide) (by decide) rfl)
    (by decide) (by decide) (by decide)
  have h7 : f 9671 = 10199 := f_pp2 (p := 19) (q := 509) (a := 1) (b := 1)
    (by decide) (prime_of_noDvd (s := 22) (by decide) (by decide) rfl)
    (by decide) (by decide) (by decide)
  have h8 : f 10199 = 12287 := f_pp3 (p := 7) (q := 31) (r := 47) (a := 1) (b := 1) (c := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9 : f 12287 = 13415 := f_pp2 (p := 11) (q := 1117) (a := 1) (b := 1)
    (by decide) (prime_of_noDvd (s := 33) (by decide) (by decide) rfl)
    (by decide) (by decide) (by decide)
  have h10 : f 13415 = 16103 := f_pp2 (p := 5) (q := 2683) (a := 1) (b := 1)
    (by decide) (prime_of_noDvd (s := 51) (by decide) (by decide) rfl)
    (by decide) (by decide) (by decide)
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  exact prime_of_noDvd (s := 126) (by decide) (by decide) rfl

theorem OMA.solution :
    OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro n hlo hhi _ _ hm
  rcases hm with ⟨m, rfl⟩
  have hm_lo : 17 ≤ m := by nlinarith
  have hm_hi : m ≤ 20 := by nlinarith
  interval_cases m
  · exact ⟨10, orbit_578⟩
  · exact ⟨3, orbit_648⟩
  · exact ⟨3, orbit_722⟩
  · exact ⟨11, orbit_800⟩
