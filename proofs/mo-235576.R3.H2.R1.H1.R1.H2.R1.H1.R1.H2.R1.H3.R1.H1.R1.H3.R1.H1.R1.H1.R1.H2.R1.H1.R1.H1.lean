import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @longvvy

/-!
# Eliminating `p1 = 101, p2 = 103, p3 = 131` in `ω(m) = 6`

Proof of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1`.

Key deductions:
* For `p1 = 101`, `e1 = 1` gives `10303 ∣ σ(m^2)` with `10303` prime and `3^5151 ≡ -1 (mod 10303)`,
  contradicting the Euler-criterion hypothesis; `e1 = 2` gives `5 ∣ σ(101^4) ∣ σ(m^2)`. Thus `e1 ≥ 3`.
* For `p2 = 103`, `103 ≡ 1 (mod 3)` forces `e2 ≥ 2`.
* For `p3 = 131`, `e3 = 2` gives `5 ∣ σ(131^4) ∣ σ(m^2)`, so either `e3 = 1` or `e3 ≥ 3`.
* Splitting into the 4 cases `(e2 = 2 ∨ e2 ≥ 3) × (e3 = 1 ∨ e3 ≥ 3)` yields fixed-point bounds
  on `σ(p1^{2e1} p2^{2e2} p3^{2e3}) / (p1^{2e1} p2^{2e2} p3^{2e3})` with scale `B = 10^12` narrow
  enough to rule out all triples `(p4, p5, p6)` via kernel-verified interval arithmetic, together
  with `p4 = 173 ⇒ e4 ≥ 2` (`σ(173^2) = 30103` prime, `3^15051 ≡ -1`), `p5 = 269 ⇒ e5 ≥ 2`
  (`151 ∣ σ(269^2) = 72631`, `3^75 ≡ -1`), and `p ≡ 1 (mod 5) ∧ e ≥ 2 ⇒ e ≥ 3` (`5 ∣ σ(p^4)`).
-/

open ArithmeticFunction

private abbrev B : ℕ := 1000000000000

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma zmul_mod {q a b c : ℕ} (h : (a * b) % q = c) :
    (a : ZMod q) * (b : ZMod q) = (c : ZMod q) := by
  calc ((a : ZMod q) * (b : ZMod q)) = (((a * b : ℕ) : ZMod q)) := by push_cast; rfl
    _ = ((((a * b) % q : ℕ) : ZMod q)) := (ZMod.natCast_mod (a * b) q).symm
    _ = (c : ZMod q) := by rw [h]

private lemma euler_bad_10303 : (3 : ZMod 10303) ^ ((10303 - 1) / 2) ≠ 1 := by
  have : NeZero 10303 := ⟨by norm_num⟩
  have p2 : (3 : ZMod 10303) ^ 2 = (9 : ZMod 10303) := by
    rw [sq]; exact zmul_mod (by decide : (3 * 3) % 10303 = 9)
  have p4 : (3 : ZMod 10303) ^ 4 = (81 : ZMod 10303) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, p2]
    exact zmul_mod (by decide : (9 * 9) % 10303 = 81)
  have p8 : (3 : ZMod 10303) ^ 8 = (6561 : ZMod 10303) := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, p4]
    exact zmul_mod (by decide : (81 * 81) % 10303 = 6561)
  have p16 : (3 : ZMod 10303) ^ 16 = (787 : ZMod 10303) := by
    rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, p8]
    exact zmul_mod (by decide : (6561 * 6561) % 10303 = 787)
  have p32 : (3 : ZMod 10303) ^ 32 = (1189 : ZMod 10303) := by
    rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, p16]
    exact zmul_mod (by decide : (787 * 787) % 10303 = 1189)
  have p64 : (3 : ZMod 10303) ^ 64 = (2210 : ZMod 10303) := by
    rw [show (64 : ℕ) = 32 + 32 by rfl, pow_add, p32]
    exact zmul_mod (by decide : (1189 * 1189) % 10303 = 2210)
  have p128 : (3 : ZMod 10303) ^ 128 = (478 : ZMod 10303) := by
    rw [show (128 : ℕ) = 64 + 64 by rfl, pow_add, p64]
    exact zmul_mod (by decide : (2210 * 2210) % 10303 = 478)
  have p256 : (3 : ZMod 10303) ^ 256 = (1818 : ZMod 10303) := by
    rw [show (256 : ℕ) = 128 + 128 by rfl, pow_add, p128]
    exact zmul_mod (by decide : (478 * 478) % 10303 = 1818)
  have p512 : (3 : ZMod 10303) ^ 512 = (8164 : ZMod 10303) := by
    rw [show (512 : ℕ) = 256 + 256 by rfl, pow_add, p256]
    exact zmul_mod (by decide : (1818 * 1818) % 10303 = 8164)
  have p1024 : (3 : ZMod 10303) ^ 1024 = (789 : ZMod 10303) := by
    rw [show (1024 : ℕ) = 512 + 512 by rfl, pow_add, p512]
    exact zmul_mod (by decide : (8164 * 8164) % 10303 = 789)
  have p2048 : (3 : ZMod 10303) ^ 2048 = (4341 : ZMod 10303) := by
    rw [show (2048 : ℕ) = 1024 + 1024 by rfl, pow_add, p1024]
    exact zmul_mod (by decide : (789 * 789) % 10303 = 4341)
  have p4096 : (3 : ZMod 10303) ^ 4096 = (94 : ZMod 10303) := by
    rw [show (4096 : ℕ) = 2048 + 2048 by rfl, pow_add, p2048]
    exact zmul_mod (by decide : (4341 * 4341) % 10303 = 94)
  have hval : (3 : ZMod 10303) ^ ((10303 - 1) / 2) = (10302 : ZMod 10303) := by
    have hexp : (10303 - 1) / 2 = 1 + 2 + 4 + 8 + 16 + 1024 + 4096 := by decide
    rw [hexp, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
      pow_one, p2, p4, p8, p16, p1024, p4096]
    rw [show (3 : ZMod 10303) * (9 : ZMod 10303) = (27 : ZMod 10303) from
      zmul_mod (by decide : (3 * 9) % 10303 = 27)]
    rw [show (27 : ZMod 10303) * (81 : ZMod 10303) = (2187 : ZMod 10303) from
      zmul_mod (by decide : (27 * 81) % 10303 = 2187)]
    rw [show (2187 : ZMod 10303) * (6561 : ZMod 10303) = (7131 : ZMod 10303) from
      zmul_mod (by decide : (2187 * 6561) % 10303 = 7131)]
    rw [show (7131 : ZMod 10303) * (787 : ZMod 10303) = (7265 : ZMod 10303) from
      zmul_mod (by decide : (7131 * 787) % 10303 = 7265)]
    rw [show (7265 : ZMod 10303) * (789 : ZMod 10303) = (3617 : ZMod 10303) from
      zmul_mod (by decide : (7265 * 789) % 10303 = 3617)]
    exact zmul_mod (by decide : (3617 * 94) % 10303 = 10302)
  intro h
  rw [hval] at h
  change ((10302 : ℕ) : ZMod 10303) = ((1 : ℕ) : ZMod 10303) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_30103 : (3 : ZMod 30103) ^ ((30103 - 1) / 2) ≠ 1 := by
  have : NeZero 30103 := ⟨by norm_num⟩
  have p2 : (3 : ZMod 30103) ^ 2 = (9 : ZMod 30103) := by
    rw [sq]; exact zmul_mod (by decide : (3 * 3) % 30103 = 9)
  have p4 : (3 : ZMod 30103) ^ 4 = (81 : ZMod 30103) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, p2]
    exact zmul_mod (by decide : (9 * 9) % 30103 = 81)
  have p8 : (3 : ZMod 30103) ^ 8 = (6561 : ZMod 30103) := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, p4]
    exact zmul_mod (by decide : (81 * 81) % 30103 = 6561)
  have p16 : (3 : ZMod 30103) ^ 16 = (29534 : ZMod 30103) := by
    rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, p8]
    exact zmul_mod (by decide : (6561 * 6561) % 30103 = 29534)
  have p32 : (3 : ZMod 30103) ^ 32 = (22731 : ZMod 30103) := by
    rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, p16]
    exact zmul_mod (by decide : (29534 * 29534) % 30103 = 22731)
  have p64 : (3 : ZMod 30103) ^ 64 = (10469 : ZMod 30103) := by
    rw [show (64 : ℕ) = 32 + 32 by rfl, pow_add, p32]
    exact zmul_mod (by decide : (22731 * 22731) % 30103 = 10469)
  have p128 : (3 : ZMod 30103) ^ 128 = (25041 : ZMod 30103) := by
    rw [show (128 : ℕ) = 64 + 64 by rfl, pow_add, p64]
    exact zmul_mod (by decide : (10469 * 10469) % 30103 = 25041)
  have p256 : (3 : ZMod 30103) ^ 256 = (6191 : ZMod 30103) := by
    rw [show (256 : ℕ) = 128 + 128 by rfl, pow_add, p128]
    exact zmul_mod (by decide : (25041 * 25041) % 30103 = 6191)
  have p512 : (3 : ZMod 30103) ^ 512 = (7362 : ZMod 30103) := by
    rw [show (512 : ℕ) = 256 + 256 by rfl, pow_add, p256]
    exact zmul_mod (by decide : (6191 * 6191) % 30103 = 7362)
  have p1024 : (3 : ZMod 30103) ^ 1024 = (13644 : ZMod 30103) := by
    rw [show (1024 : ℕ) = 512 + 512 by rfl, pow_add, p512]
    exact zmul_mod (by decide : (7362 * 7362) % 30103 = 13644)
  have p2048 : (3 : ZMod 30103) ^ 2048 = (1784 : ZMod 30103) := by
    rw [show (2048 : ℕ) = 1024 + 1024 by rfl, pow_add, p1024]
    exact zmul_mod (by decide : (13644 * 13644) % 30103 = 1784)
  have p4096 : (3 : ZMod 30103) ^ 4096 = (21841 : ZMod 30103) := by
    rw [show (4096 : ℕ) = 2048 + 2048 by rfl, pow_add, p2048]
    exact zmul_mod (by decide : (1784 * 1784) % 30103 = 21841)
  have p8192 : (3 : ZMod 30103) ^ 8192 = (17143 : ZMod 30103) := by
    rw [show (8192 : ℕ) = 4096 + 4096 by rfl, pow_add, p4096]
    exact zmul_mod (by decide : (21841 * 21841) % 30103 = 17143)
  have hval : (3 : ZMod 30103) ^ ((30103 - 1) / 2) = (30102 : ZMod 30103) := by
    have hexp : (30103 - 1) / 2 = 1 + 2 + 8 + 64 + 128 + 512 + 2048 + 4096 + 8192 := by decide
    rw [hexp, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
      pow_one, p2, p8, p64, p128, p512, p2048, p4096, p8192]
    rw [show (3 : ZMod 30103) * (9 : ZMod 30103) = (27 : ZMod 30103) from
      zmul_mod (by decide : (3 * 9) % 30103 = 27)]
    rw [show (27 : ZMod 30103) * (6561 : ZMod 30103) = (26632 : ZMod 30103) from
      zmul_mod (by decide : (27 * 6561) % 30103 = 26632)]
    rw [show (26632 : ZMod 30103) * (10469 : ZMod 30103) = (26525 : ZMod 30103) from
      zmul_mod (by decide : (26632 * 10469) % 30103 = 26525)]
    rw [show (26525 : ZMod 30103) * (25041 : ZMod 30103) = (19933 : ZMod 30103) from
      zmul_mod (by decide : (26525 * 25041) % 30103 = 19933)]
    rw [show (19933 : ZMod 30103) * (7362 : ZMod 30103) = (24724 : ZMod 30103) from
      zmul_mod (by decide : (19933 * 7362) % 30103 = 24724)]
    rw [show (24724 : ZMod 30103) * (1784 : ZMod 30103) = (6721 : ZMod 30103) from
      zmul_mod (by decide : (24724 * 1784) % 30103 = 6721)]
    rw [show (6721 : ZMod 30103) * (21841 : ZMod 30103) = (11133 : ZMod 30103) from
      zmul_mod (by decide : (6721 * 21841) % 30103 = 11133)]
    exact zmul_mod (by decide : (11133 * 17143) % 30103 = 30102)
  intro h
  rw [hval] at h
  change ((30102 : ℕ) : ZMod 30103) = ((1 : ℕ) : ZMod 30103) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_151 : (3 : ZMod 151) ^ ((151 - 1) / 2) ≠ 1 := by
  have : NeZero 151 := ⟨by norm_num⟩
  have p2 : (3 : ZMod 151) ^ 2 = (9 : ZMod 151) := by
    rw [sq]; exact zmul_mod (by decide : (3 * 3) % 151 = 9)
  have p4 : (3 : ZMod 151) ^ 4 = (81 : ZMod 151) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, p2]
    exact zmul_mod (by decide : (9 * 9) % 151 = 81)
  have p8 : (3 : ZMod 151) ^ 8 = (68 : ZMod 151) := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, p4]
    exact zmul_mod (by decide : (81 * 81) % 151 = 68)
  have p16 : (3 : ZMod 151) ^ 16 = (94 : ZMod 151) := by
    rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, p8]
    exact zmul_mod (by decide : (68 * 68) % 151 = 94)
  have p32 : (3 : ZMod 151) ^ 32 = (78 : ZMod 151) := by
    rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, p16]
    exact zmul_mod (by decide : (94 * 94) % 151 = 78)
  have p64 : (3 : ZMod 151) ^ 64 = (44 : ZMod 151) := by
    rw [show (64 : ℕ) = 32 + 32 by rfl, pow_add, p32]
    exact zmul_mod (by decide : (78 * 78) % 151 = 44)
  have hval : (3 : ZMod 151) ^ ((151 - 1) / 2) = (150 : ZMod 151) := by
    have hexp : (151 - 1) / 2 = 1 + 2 + 8 + 64 := by decide
    rw [hexp, pow_add, pow_add, pow_add, pow_one, p2, p8, p64]
    rw [show (3 : ZMod 151) * (9 : ZMod 151) = (27 : ZMod 151) from
      zmul_mod (by decide : (3 * 9) % 151 = 27)]
    rw [show (27 : ZMod 151) * (68 : ZMod 151) = (24 : ZMod 151) from
      zmul_mod (by decide : (27 * 68) % 151 = 24)]
    exact zmul_mod (by decide : (24 * 44) % 151 = 150)
  intro h
  rw [hval] at h
  change ((150 : ℕ) : ZMod 151) = ((1 : ℕ) : ZMod 151) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma mul_sub_one_sigma_prime_pow (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hpk, hpk2]
    ring

private lemma sigma_prime_pow_val (p k v : ℕ) (hp : p.Prime)
    (hv : (p - 1) * v = p ^ (k + 1) - 1) : sigma 1 (p ^ k) = v := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hpos ((mul_sub_one_sigma_prime_pow p k hp).trans hv.symm)

private lemma five_dvd_sigma_four {p : ℕ} (hp : p.Prime) (hmod : p % 5 = 1) :
    5 ∣ sigma 1 (p ^ 4) := by
  have hval : sigma 1 (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    refine sigma_prime_pow_val p 4 _ hp ?_
    have hp1 : 1 ≤ p := hp.one_le
    have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
    zify [hp1, hp5]
    ring
  rw [hval]
  have hpow : ∀ k : ℕ, p ^ k % 5 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hmod]
  apply Nat.dvd_of_mod_eq_zero
  have h2 := hpow 2
  have h3 := hpow 3
  have h4 := hpow 4
  omega

private lemma sigma_prime_pow_mul_sub_lt (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) < p * p ^ k := by
  rw [mul_sub_one_sigma_prime_pow p k hp, pow_succ']
  have hpos : 0 < p * p ^ k := Nat.mul_pos hp.pos (pow_pos hp.pos k)
  omega

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) ≤ p * p ^ k :=
  (sigma_prime_pow_mul_sub_lt p k hp).le

private lemma up_mono {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [le_of_lt hM1, le_of_lt (lt_of_lt_of_le hM1 hMp)]; linarith
  have hsig := sigma_prime_pow_mul_sub_le p (2 * e) hp
  have hMpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

private lemma sigma_prime_pow_mono (p a b : ℕ) (hp : p.Prime) (hab : a ≤ b) :
    sigma 1 (p ^ a) * p ^ b ≤ sigma 1 (p ^ b) * p ^ a := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  have ha := mul_sub_one_sigma_prime_pow p a hp
  have hb := mul_sub_one_sigma_prime_pow p b hp
  rw [← mul_assoc, ha, ← mul_assoc, hb]
  have hpow_le : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp.pos hab
  have h1a : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have h1b : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  zify [h1a, h1b]
  have hpow_le_z : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast hpow_le
  have hring : (p : ℤ) ^ (a + 1) * (p : ℤ) ^ b = (p : ℤ) ^ (b + 1) * (p : ℤ) ^ a := by ring
  nlinarith

private lemma prime_pow_sigma_lb {p e a v : ℕ} (hp : p.Prime) (hae : a ≤ e)
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1) :
    v * p ^ (2 * e) ≤ p ^ (2 * a) * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_prime_pow_mono p (2 * a) (2 * e) hp (by omega)
  rw [sigma_prime_pow_val p (2 * a) v hp hv] at h
  linarith only [h]

private lemma prime_pow_sigma_lower2 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  zify [hp1, hp3]; ring

private lemma prime_pow_sigma_lower4 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
  zify [hp1, hp5]; ring

private lemma prime_pow_sigma_lower6 {p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) :
    (p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤
      p ^ 6 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp7 : 1 ≤ p ^ 7 := Nat.one_le_pow 7 p hp.pos
  zify [hp1, hp7]; ring

private lemma prime_pow_sigma_ub1 {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    p ^ 2 * sigma 1 (p ^ (2 * e)) ≤ (p ^ 2 + p + 1) * p ^ (2 * e) := by
  subst he
  have hval : sigma 1 (p ^ (2 * 1)) = p ^ 2 + p + 1 := by
    refine sigma_prime_pow_val p 2 _ hp ?_
    have hp1 : 1 ≤ p := hp.one_le
    have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
    zify [hp1, hp3]; ring
  rw [hval, mul_comm]

private lemma prime_pow_sigma_ub2 {p e : ℕ} (hp : p.Prime) (he : e = 2) :
    p ^ 4 * sigma 1 (p ^ (2 * e)) ≤ (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) := by
  subst he
  have hval : sigma 1 (p ^ (2 * 2)) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    refine sigma_prime_pow_val p 4 _ hp ?_
    have hp1 : 1 ≤ p := hp.one_le
    have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
    zify [hp1, hp5]; ring
  rw [hval, mul_comm]

private lemma quad_ratio_mono {p u : ℕ} (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ 2 ≤ u ^ 2 * (p ^ 2 + p + 1) := by
  have hA : u * p ^ 2 ≤ u ^ 2 * p := by
    calc u * p ^ 2 = (u * p) * p := by ring
      _ ≤ (u * p) * u := Nat.mul_le_mul_left _ hpu
      _ = u ^ 2 * p := by ring
  have hB : p ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hpu 2
  linarith only [hA, hB]

private def lbStep (L num den : ℕ) : ℕ := (L * num) / den

private def ubStep (U num den : ℕ) : ℕ := (U * num + den - 1) / den

private lemma lbStep_spec {L A SA num den X SX : ℕ}
    (hL : L * A ≤ B * SA) (hX : num * X ≤ den * SX) (hden : 0 < den) :
    lbStep L num den * (A * X) ≤ B * (SA * SX) := by
  have hdiv : lbStep L num den * den ≤ L * num := Nat.div_mul_le_self (L * num) den
  have hmul : lbStep L num den * (A * X) * den ≤ B * (SA * SX) * den := by
    calc lbStep L num den * (A * X) * den
        = (lbStep L num den * den) * (A * X) := by ring
      _ ≤ (L * num) * (A * X) := Nat.mul_le_mul_right _ hdiv
      _ = (L * A) * (num * X) := by ring
      _ ≤ (B * SA) * (den * SX) := Nat.mul_le_mul hL hX
      _ = B * (SA * SX) * den := by ring
  exact Nat.le_of_mul_le_mul_right hmul hden

private lemma ubStep_spec {U A SA num den X SX : ℕ}
    (hU : B * SA ≤ U * A) (hX : den * SX ≤ num * X) (hden : 0 < den) :
    B * (SA * SX) ≤ ubStep U num den * (A * X) := by
  have hdiv : U * num ≤ ubStep U num den * den := by
    unfold ubStep
    have hdm := Nat.div_add_mod (U * num + den - 1) den
    have hlt := Nat.mod_lt (U * num + den - 1) hden
    have hcomm : den * ((U * num + den - 1) / den) = ((U * num + den - 1) / den) * den :=
      mul_comm _ _
    omega
  have hmul : B * (SA * SX) * den ≤ ubStep U num den * (A * X) * den := by
    calc B * (SA * SX) * den
        = (B * SA) * (den * SX) := by ring
      _ ≤ (U * A) * (num * X) := Nat.mul_le_mul hU hX
      _ = (U * num) * (A * X) := by ring
      _ ≤ (ubStep U num den * den) * (A * X) := Nat.mul_le_mul_right _ hdiv
      _ = ubStep U num den * (A * X) * den := by ring
  exact Nat.le_of_mul_le_mul_right hmul hden

private lemma elim_lower27 {m N D : ℕ} (hm0 : m ≠ 0) (hD : 0 < D)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hL : N * m ^ 2 ≤ D * sigma 1 (m ^ 2)) (hND : 27 * D ≤ 26 * N) : False := by
  have h27m : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have hlt : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by omega
  have h1 : 26 * N * m ^ 2 ≤ D * (26 * sigma 1 (m ^ 2)) := by linarith only [hL]
  have h2 : D * (26 * sigma 1 (m ^ 2)) < D * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 27 * D * m ^ 2 ≤ 26 * N * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  linarith only [h1, h2, h3]

private lemma elim_upper27 {m N D : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hDm : D < m ^ 2)
    (hU : D * sigma 1 (m ^ 2) ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have h27m : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [heq]; zify [h27m]; ring
  linarith only [h1, h2, h3, hDm]

private lemma upper_ratio_of_strict {m M N : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hM_lt : M < m ^ 2)
    (hbound : M * sigma 1 (m ^ 2) < N * m ^ 2) :
    27 * M ≤ 26 * N := by
  have h27m : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : M * (27 * m ^ 2 - 1) < 26 * N * m ^ 2 := by
    calc M * (27 * m ^ 2 - 1) = M * (26 * sigma 1 (m ^ 2)) := by rw [heq]
      _ = 26 * (M * sigma 1 (m ^ 2)) := by ring
      _ < 26 * (N * m ^ 2) := Nat.mul_lt_mul_of_pos_left hbound (by decide)
      _ = 26 * N * m ^ 2 := by ring
  by_contra hbad
  have hge : 26 * N + 1 ≤ 27 * M := by omega
  have hge_m : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * M * m ^ 2 := by
    have := Nat.mul_le_mul_right (m ^ 2) hge
    linarith only [this]
  have hdiff : M * (27 * m ^ 2 - 1) + M = 27 * M * m ^ 2 := by
    zify [h27m]; ring
  linarith only [h1, hge_m, hdiff, hM_lt]

private def hasSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => (d < n && n % d == 0) || hasSmallDiv n ds

private lemma not_prime_of_hasSmallDiv {n : ℕ} {ds : List ℕ}
    (h : hasSmallDiv n ds = true) (hds : ∀ d ∈ ds, 2 ≤ d) : ¬ n.Prime := by
  induction ds with
  | nil => simp [hasSmallDiv] at h
  | cons d ds ih =>
    simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · intro hp
      have hd2 : 2 ≤ d := hds d (by simp)
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih hrest (fun x hx => hds x (by simp [hx]))

private def smallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 73]

private lemma smallDivs_ge2 : ∀ d ∈ smallDivs, 2 ≤ d := by decide

private def expGe2Mod (p : ℕ) : Bool :=
  (p % 3 == 1) || (p % 7 == 2) || (p % 7 == 4)

private def allOdd (f : ℕ → Bool) (hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < hi then f lo else true
  | d + 1, lo =>
    if hi ≤ lo then true
    else allOdd f hi d lo && allOdd f hi d (lo + 2 ^ (d + 1))

private lemma of_allOdd {f : ℕ → Bool} {hi : ℕ} :
    ∀ (d lo p : ℕ), allOdd f hi d lo = true →
      lo ≤ p → p < lo + 2 ^ (d + 1) → lo % 2 = p % 2 → p < hi →
      f p = true := by
  intro d
  induction d with
  | zero =>
    intro lo p h hlo hpow hpar hhi
    have heq : p = lo := by omega
    subst heq
    simp only [allOdd, hhi, ↓reduceIte] at h
    exact h
  | succ d ih =>
    intro lo p h hlo hpow hpar hhi
    have hnot : ¬ hi ≤ lo := by omega
    simp only [allOdd, hnot, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p < lo + 2 ^ (d + 1)
    · exact ih lo p h.1 hlo hlt hpar hhi
    · have hpow' : p < (lo + 2 ^ (d + 1)) + 2 ^ (d + 1) := by
        have : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
        omega
      have hpar' : (lo + 2 ^ (d + 1)) % 2 = p % 2 := by
        have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      exact ih (lo + 2 ^ (d + 1)) p h.2 (by omega) hpow' hpar' hhi

private def checkP6Loop (L p5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, u =>
    if u ≤ p5 then true
    else if decide (27 * B * u ^ 2 ≤ 26 * L * (u ^ 2 + u + 1)) then true
    else hasSmallDiv u smallDivs && checkP6Loop L p5 fuel (u - 2)

private lemma false_of_checkP6Loop {L p5 p6 : ℕ}
    (hp6 : p6.Prime) (hp6o : p6 % 2 = 1) (h56 : p5 < p6)
    (hlo : 26 * L * (p6 ^ 2 + p6 + 1) < 27 * B * p6 ^ 2) :
    ∀ (fuel u : ℕ), p6 ≤ u → u % 2 = 1 → checkP6Loop L p5 fuel u = true → False := by
  intro fuel
  induction fuel with
  | zero => intro u _ _ h; simp [checkP6Loop] at h
  | succ fuel ih =>
    intro u hpu huo hchk
    unfold checkP6Loop at hchk
    have hnotle : ¬ u ≤ p5 := by omega
    simp only [hnotle, ↓reduceIte] at hchk
    have hfail : ¬ (27 * B * u ^ 2 ≤ 26 * L * (u ^ 2 + u + 1)) := by
      apply not_le_of_gt
      have hq := quad_ratio_mono hpu
      have h1 : 26 * L * (u ^ 2 + u + 1) * p6 ^ 2 ≤ 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 := by
        calc 26 * L * (u ^ 2 + u + 1) * p6 ^ 2
            = (26 * L) * ((u ^ 2 + u + 1) * p6 ^ 2) := by ring
          _ ≤ (26 * L) * (u ^ 2 * (p6 ^ 2 + p6 + 1)) := Nat.mul_le_mul_left _ hq
          _ = 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 := by ring
      have h2 : 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 < 27 * B * p6 ^ 2 * u ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp6.pos hpu) 2)
      have h3 : 26 * L * (u ^ 2 + u + 1) * p6 ^ 2 < 27 * B * u ^ 2 * p6 ^ 2 := by
        have : 27 * B * p6 ^ 2 * u ^ 2 = 27 * B * u ^ 2 * p6 ^ 2 := by ring
        exact lt_of_le_of_lt h1 (this ▸ h2)
      exact Nat.lt_of_mul_lt_mul_right h3
    have hfail' : decide (27 * B * u ^ 2 ≤ 26 * L * (u ^ 2 + u + 1)) = false :=
      decide_eq_false hfail
    rw [hfail'] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    have hne : p6 ≠ u := fun h => not_prime_of_hasSmallDiv hchk.1 smallDivs_ge2 (h ▸ hp6)
    have h2u : 2 < u := by have := hp6.two_le; omega
    exact ih (u - 2) (by omega) (by omega) hchk.2

private def checkP6 (U L p5 : ℕ) : Bool :=
  if decide (27 * B ≤ 26 * L) then true
  else if decide (27 * B ≤ 26 * U) then false
  else
    let hi := (27 * B) / (27 * B - 26 * U)
    let u := if hi % 2 == 0 then hi - 1 else hi
    checkP6Loop L p5 8 u

private lemma false_of_checkP6 {m A SA p5 p6 e6 U L : ℕ}
    (hm0 : m ≠ 0) (hp6 : p6.Prime) (hp6o : p6 % 2 = 1) (h56 : p5 < p6) (he6 : 1 ≤ e6)
    (hBA : B < A)
    (hU : B * SA ≤ U * A) (hL : L * A ≤ B * SA)
    (hm2 : m ^ 2 = A * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = SA * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP6 U L p5 = true) : False := by
  unfold checkP6 at hchk
  by_cases hlb_imm : 27 * B ≤ 26 * L
  · have hself : p6 ^ (2 * e6) ≤ sigma 1 (p6 ^ (2 * e6)) :=
      self_le_sigma_one (pow_ne_zero _ hp6.ne_zero)
    have hcomb : L * m ^ 2 ≤ B * sigma 1 (m ^ 2) := by
      calc L * m ^ 2 = (L * A) * p6 ^ (2 * e6) := by rw [hm2]; ring
        _ ≤ (B * SA) * sigma 1 (p6 ^ (2 * e6)) := Nat.mul_le_mul hL hself
        _ = B * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lower27 hm0 (by decide) heq hcomb hlb_imm
  have hlb_imm' : decide (27 * B ≤ 26 * L) = false := decide_eq_false hlb_imm
  rw [hlb_imm'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hub_bad : 27 * B ≤ 26 * U
  · simp [hub_bad] at hchk
  have hub_bad' : decide (27 * B ≤ 26 * U) = false := decide_eq_false hub_bad
  rw [hub_bad'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hApos : 0 < A := by omega
  have hUpos : 0 < U := by
    by_contra h0
    have hU0 : U = 0 := by omega
    rw [hU0, zero_mul] at hU
    have hSApos : 0 < SA := by
      have hm2pos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
      have hsigpos : 0 < sigma 1 (m ^ 2) :=
        lt_of_lt_of_le hm2pos (self_le_sigma_one (pow_ne_zero 2 hm0))
      rw [hsig] at hsigpos
      exact Nat.pos_of_mul_pos_right hsigpos
    have : 0 < B * SA := Nat.mul_pos (by decide) hSApos
    omega
  have hstrict : (B * (p6 - 1)) * sigma 1 (m ^ 2) < (U * p6) * m ^ 2 := by
    have hlt6 := sigma_prime_pow_mul_sub_lt p6 (2 * e6) hp6
    calc (B * (p6 - 1)) * sigma 1 (m ^ 2)
        = (B * SA) * ((p6 - 1) * sigma 1 (p6 ^ (2 * e6))) := by rw [hsig]; ring
      _ ≤ (U * A) * ((p6 - 1) * sigma 1 (p6 ^ (2 * e6))) := Nat.mul_le_mul_right _ hU
      _ < (U * A) * (p6 * p6 ^ (2 * e6)) :=
          Nat.mul_lt_mul_of_pos_left hlt6 (Nat.mul_pos hUpos hApos)
      _ = (U * p6) * m ^ 2 := by rw [hm2]; ring
  have hMlt : B * (p6 - 1) < m ^ 2 := by
    have h6le : p6 - 1 ≤ p6 ^ (2 * e6) :=
      le_trans (Nat.sub_le p6 1) (Nat.le_self_pow (by omega) p6)
    rw [hm2]
    exact Nat.mul_lt_mul_of_lt_of_le hBA h6le (pow_pos hp6.pos _)
  have hup : 27 * B * (p6 - 1) ≤ 26 * U * p6 := by
    have := upper_ratio_of_strict hm0 heq hMlt hstrict
    linarith only [this]
  have hden_pos : 0 < 27 * B - 26 * U := by omega
  have hmul : (27 * B - 26 * U) * p6 ≤ 27 * B := by
    have hp6_1 : 1 ≤ p6 := hp6.one_le
    have hgt : 26 * U ≤ 27 * B := by omega
    zify [hp6_1, hgt] at hup ⊢
    nlinarith only [hup]
  set hi := (27 * B) / (27 * B - 26 * U)
  have hp6_hi : p6 ≤ hi := (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
  set u := if hi % 2 == 0 then hi - 1 else hi
  have hp6_u : p6 ≤ u := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev; omega
    · exact hp6_hi
  have hu_odd : u % 2 = 1 := by
    have : 2 ≤ hi := le_trans hp6.two_le hp6_hi
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev; omega
    · simp only [beq_iff_eq] at hev; omega
  have hlo : 26 * L * (p6 ^ 2 + p6 + 1) < 27 * B * p6 ^ 2 := by
    by_contra hge
    have hl6 := prime_pow_sigma_lower2 hp6 he6
    have hcomb : (L * (p6 ^ 2 + p6 + 1)) * m ^ 2 ≤ (B * p6 ^ 2) * sigma 1 (m ^ 2) := by
      calc (L * (p6 ^ 2 + p6 + 1)) * m ^ 2
          = (L * A) * ((p6 ^ 2 + p6 + 1) * p6 ^ (2 * e6)) := by rw [hm2]; ring
        _ ≤ (B * SA) * (p6 ^ 2 * sigma 1 (p6 ^ (2 * e6))) := Nat.mul_le_mul hL hl6
        _ = (B * p6 ^ 2) * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lower27 hm0 (Nat.mul_pos (by decide) (pow_pos hp6.pos 2)) heq hcomb
      (by linarith only [Nat.le_of_not_lt hge])
  exact false_of_checkP6Loop hp6 hp6o h56 hlo 8 u hp6_u hu_odd hchk

private def p5Elim (U4 L4 p5 : ℕ) : Bool :=
  if hasSmallDiv p5 smallDivs then true
  else
    let s1 := p5 ^ 2 + p5 + 1
    let k1 := p5 ^ 2
    let s2 := p5 ^ 4 + p5 ^ 3 + p5 ^ 2 + p5 + 1
    let k2 := p5 ^ 4
    if expGe2Mod p5 || (p5 == 269) then
      checkP6 (ubStep U4 p5 (p5 - 1)) (lbStep L4 s2 k2) p5
    else
      let U5 := ubStep U4 p5 (p5 - 1)
      let L5 := lbStep L4 s1 k1
      if checkP6 U5 L5 p5 then true
      else
        checkP6 (ubStep U4 s1 k1) L5 p5 &&
        checkP6 U5 (lbStep L4 s2 k2) p5

private lemma false_of_p5Elim {m A SA p5 p6 e5 e6 U4 L4 : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp6o : p6 % 2 = 1)
    (h56 : p5 < p6) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (h269 : p5 = 269 → 2 ≤ e5)
    (hBA : B < A)
    (hU4 : B * SA ≤ U4 * A) (hL4 : L4 * A ≤ B * SA)
    (hm2 : m ^ 2 = (A * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : p5Elim U4 L4 p5 = true) : False := by
  unfold p5Elim at hchk
  by_cases hdiv : hasSmallDiv p5 smallDivs = true
  · exact absurd hp5 (not_prime_of_hasSmallDiv hdiv smallDivs_ge2)
  have hdiv' : hasSmallDiv p5 smallDivs = false := Bool.eq_false_iff.mpr hdiv
  rw [hdiv'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hBA5 : B < A * p5 ^ (2 * e5) :=
    lt_of_lt_of_le hBA (Nat.le_mul_of_pos_right A (pow_pos hp5.pos _))
  have hp5_sub_pos : 0 < p5 - 1 := by have := hp5.two_le; omega
  have hU5_gen := ubStep_spec hU4 (sigma_prime_pow_mul_sub_le p5 (2 * e5) hp5) hp5_sub_pos
  by_cases hmod : (expGe2Mod p5 || (p5 == 269)) = true
  · rw [hmod] at hchk
    simp only [↓reduceIte] at hchk
    have he5_2 : 2 ≤ e5 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hmod
      rcases hmod with hm | h2
      · exact hge2_5 hm
      · exact h269 h2
    have hL5_2 := lbStep_spec hL4 (prime_pow_sigma_lower4 hp5 he5_2) (pow_pos hp5.pos 4)
    exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hBA5 hU5_gen hL5_2 hm2 hsig heq hchk
  · have hmod' : (expGe2Mod p5 || (p5 == 269)) = false := Bool.eq_false_iff.mpr hmod
    rw [hmod'] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hL5_1 := lbStep_spec hL4 (prime_pow_sigma_lower2 hp5 he5) (pow_pos hp5.pos 2)
    by_cases hfast : checkP6 (ubStep U4 p5 (p5 - 1))
        (lbStep L4 (p5 ^ 2 + p5 + 1) (p5 ^ 2)) p5 = true
    · exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hBA5 hU5_gen hL5_1 hm2 hsig heq hfast
    have hfast' : checkP6 (ubStep U4 p5 (p5 - 1))
        (lbStep L4 (p5 ^ 2 + p5 + 1) (p5 ^ 2)) p5 = false := Bool.eq_false_iff.mpr hfast
    simp only [hfast', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    by_cases he5_1 : e5 = 1
    · have hU5_1 := ubStep_spec hU4 (prime_pow_sigma_ub1 hp5 he5_1) (pow_pos hp5.pos 2)
      exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hBA5 hU5_1 hL5_1 hm2 hsig heq hchk.1
    · have he5_2 : 2 ≤ e5 := by omega
      have hL5_2 := lbStep_spec hL4 (prime_pow_sigma_lower4 hp5 he5_2) (pow_pos hp5.pos 4)
      exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hBA5 hU5_gen hL5_2 hm2 hsig heq hchk.2

private def checkP5Range (U4 L4 p4 : ℕ) : Bool :=
  if decide (27 * B ≤ 26 * L4) then true
  else if decide (27 * B ≤ 26 * U4) then false
  else
    let h := 27 * B - 26 * U4
    let M0 := max (p4 + 2) ((52 * U4) / h + 2)
    let M1 := if M0 % 2 == 0 then M0 + 1 else M0
    let M := if decide (26 * U4 * M1 * (M1 + 2) < 27 * B * (M1 - 1) * (M1 + 1)) then M1 else M1 + 2
    decide (2 ≤ M) &&
    decide (26 * U4 * M * (M + 2) < 27 * B * (M - 1) * (M + 1)) &&
    decide (M ≤ p4 + 2 + 2 ^ 10) &&
    allOdd (p5Elim U4 L4) M 9 (p4 + 2)

private lemma false_of_checkP5Range {m A SA p4 p5 p6 e5 e6 U4 L4 : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h45 : p4 < p5) (h56 : p5 < p6) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (h269 : p5 = 269 → 2 ≤ e5)
    (hBA : B < A)
    (hU4 : B * SA ≤ U4 * A) (hL4 : L4 * A ≤ B * SA)
    (hm2 : m ^ 2 = (A * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP5Range U4 L4 p4 = true) : False := by
  unfold checkP5Range at hchk
  by_cases hlb_imm : 27 * B ≤ 26 * L4
  · have h5 := self_le_sigma_one (pow_ne_zero (2 * e5) hp5.ne_zero)
    have h6 := self_le_sigma_one (pow_ne_zero (2 * e6) hp6.ne_zero)
    have hcomb : L4 * m ^ 2 ≤ B * sigma 1 (m ^ 2) := by
      calc L4 * m ^ 2 = ((L4 * A) * p5 ^ (2 * e5)) * p6 ^ (2 * e6) := by rw [hm2]; ring
        _ ≤ ((B * SA) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hL4 h5) h6
        _ = B * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lower27 hm0 (by decide) heq hcomb hlb_imm
  have hlb_imm' : decide (27 * B ≤ 26 * L4) = false := decide_eq_false hlb_imm
  rw [hlb_imm'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hub_bad : 27 * B ≤ 26 * U4
  · simp [hub_bad] at hchk
  have hub_bad' : decide (27 * B ≤ 26 * U4) = false := decide_eq_false hub_bad
  rw [hub_bad'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set h := 27 * B - 26 * U4
  set M0 := max (p4 + 2) ((52 * U4) / h + 2)
  set M1 := if M0 % 2 == 0 then M0 + 1 else M0
  set M := if decide (26 * U4 * M1 * (M1 + 2) < 27 * B * (M1 - 1) * (M1 + 1)) then M1 else M1 + 2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hM2, hMub⟩, hMcov⟩, hall⟩
  have hp5_lt : p5 < M := by
    by_contra hge
    have hp5M : M ≤ p5 := by omega
    have hp6M : M + 2 ≤ p6 := by omega
    have hu5 := up_mono (e := e5) hp5 (by omega) hp5M
    have hu6 := up_mono (e := e6) hp6 (by omega) hp6M
    have hU : (B * (M - 1) * (M + 1)) * sigma 1 (m ^ 2) ≤ (U4 * M * (M + 2)) * m ^ 2 := by
      calc (B * (M - 1) * (M + 1)) * sigma 1 (m ^ 2)
          = ((B * SA) * ((M - 1) * sigma 1 (p5 ^ (2 * e5)))) *
              ((M + 1) * sigma 1 (p6 ^ (2 * e6))) := by rw [hsig]; ring
        _ ≤ ((U4 * A) * (M * p5 ^ (2 * e5))) * ((M + 2) * p6 ^ (2 * e6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hU4 hu5) hu6
        _ = (U4 * M * (M + 2)) * m ^ 2 := by rw [hm2]; ring
    have hDm : B * (M - 1) * (M + 1) < m ^ 2 := by
      have h5le : M - 1 ≤ p5 ^ (2 * e5) :=
        le_trans (le_trans (Nat.sub_le M 1) hp5M) (Nat.le_self_pow (by omega) p5)
      have h6le : M + 1 ≤ p6 ^ (2 * e6) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p6)
      rw [hm2]
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le hBA h5le (pow_pos hp5.pos _))
        h6le (pow_pos hp6.pos _)
    exact elim_upper27 hm0 heq hDm hU (by linarith only [hMub])
  have helim := of_allOdd 9 (p4 + 2) p5 hall (by omega)
    (lt_of_lt_of_le hp5_lt hMcov) (by omega) hp5_lt
  exact false_of_p5Elim hm0 hp5 hp6 hp6o h56 he5 he6 hge2_5 h269 hBA hU4 hL4 hm2 hsig heq helim

private def p4Elim (U3 L3 p4 : ℕ) : Bool :=
  if hasSmallDiv p4 smallDivs then true
  else
    let s1 := p4 ^ 2 + p4 + 1
    let k1 := p4 ^ 2
    let s2 := p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1
    let k2 := p4 ^ 4
    let s3 := p4 ^ 6 + p4 ^ 5 + p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1
    let k3 := p4 ^ 6
    let U4 := ubStep U3 p4 (p4 - 1)
    if expGe2Mod p4 then
      if p4 % 5 == 1 then
        checkP5Range U4 (lbStep L3 s3 k3) p4
      else
        checkP5Range U4 (lbStep L3 s2 k2) p4
    else if p4 == 173 then
      checkP5Range U4 (lbStep L3 s2 k2) p4
    else
      let L4 := lbStep L3 s1 k1
      if checkP5Range U4 L4 p4 then true
      else
        checkP5Range (ubStep U3 s1 k1) L4 p4 &&
        checkP5Range U4 (lbStep L3 s2 k2) p4

private lemma false_of_p4Elim {m A SA p4 p5 p6 e4 e5 e6 U3 L3 : ℕ}
    (hm0 : m ≠ 0) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h45 : p4 < p5) (h56 : p5 < p6) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_4 : expGe2Mod p4 = true → 2 ≤ e4)
    (hne2_4 : p4 % 5 = 1 → e4 ≠ 2)
    (h173 : p4 = 173 → 2 ≤ e4)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (h269 : p5 = 269 → 2 ≤ e5)
    (hBA : B < A)
    (hU3 : B * SA ≤ U3 * A) (hL3 : L3 * A ≤ B * SA)
    (hm2 : m ^ 2 = ((A * p4 ^ (2 * e4)) * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) =
      ((SA * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : p4Elim U3 L3 p4 = true) : False := by
  unfold p4Elim at hchk
  by_cases hdiv : hasSmallDiv p4 smallDivs = true
  · exact absurd hp4 (not_prime_of_hasSmallDiv hdiv smallDivs_ge2)
  have hdiv' : hasSmallDiv p4 smallDivs = false := Bool.eq_false_iff.mpr hdiv
  rw [hdiv'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hBA4 : B < A * p4 ^ (2 * e4) :=
    lt_of_lt_of_le hBA (Nat.le_mul_of_pos_right A (pow_pos hp4.pos _))
  have hp4_sub_pos : 0 < p4 - 1 := by have := hp4.two_le; omega
  have hU4_gen := ubStep_spec hU3 (sigma_prime_pow_mul_sub_le p4 (2 * e4) hp4) hp4_sub_pos
  by_cases hmod : expGe2Mod p4 = true
  · rw [hmod] at hchk
    simp only [↓reduceIte] at hchk
    have he4_2 := hge2_4 hmod
    by_cases hm5 : (p4 % 5 == 1) = true
    · rw [hm5] at hchk
      simp only [↓reduceIte] at hchk
      simp only [beq_iff_eq] at hm5
      have hne2 := hne2_4 hm5
      have he4_3 : 3 ≤ e4 := by omega
      have hL4_3 := lbStep_spec hL3 (prime_pow_sigma_lower6 hp4 he4_3) (pow_pos hp4.pos 6)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 h269
        hBA4 hU4_gen hL4_3 hm2 hsig heq hchk
    · have hm5' : (p4 % 5 == 1) = false := Bool.eq_false_iff.mpr hm5
      rw [hm5'] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hL4_2 := lbStep_spec hL3 (prime_pow_sigma_lower4 hp4 he4_2) (pow_pos hp4.pos 4)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 h269
        hBA4 hU4_gen hL4_2 hm2 hsig heq hchk
  · have hmod' : expGe2Mod p4 = false := Bool.eq_false_iff.mpr hmod
    rw [hmod'] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases h173b : (p4 == 173) = true
    · rw [h173b] at hchk
      simp only [↓reduceIte] at hchk
      simp only [beq_iff_eq] at h173b
      have he4_2 := h173 h173b
      have hL4_2 := lbStep_spec hL3 (prime_pow_sigma_lower4 hp4 he4_2) (pow_pos hp4.pos 4)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 h269
        hBA4 hU4_gen hL4_2 hm2 hsig heq hchk
    · have h173b' : (p4 == 173) = false := Bool.eq_false_iff.mpr h173b
      rw [h173b'] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hL4_1 := lbStep_spec hL3 (prime_pow_sigma_lower2 hp4 he4) (pow_pos hp4.pos 2)
      by_cases hfast : checkP5Range (ubStep U3 p4 (p4 - 1))
          (lbStep L3 (p4 ^ 2 + p4 + 1) (p4 ^ 2)) p4 = true
      · exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 h269
          hBA4 hU4_gen hL4_1 hm2 hsig heq hfast
      have hfast' : checkP5Range (ubStep U3 p4 (p4 - 1))
          (lbStep L3 (p4 ^ 2 + p4 + 1) (p4 ^ 2)) p4 = false := Bool.eq_false_iff.mpr hfast
      simp only [hfast', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      by_cases he4_1 : e4 = 1
      · have hU4_1 := ubStep_spec hU3 (prime_pow_sigma_ub1 hp4 he4_1) (pow_pos hp4.pos 2)
        exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 h269
          hBA4 hU4_1 hL4_1 hm2 hsig heq hchk.1
      · have he4_2 : 2 ≤ e4 := by omega
        have hL4_2 := lbStep_spec hL3 (prime_pow_sigma_lower4 hp4 he4_2) (pow_pos hp4.pos 4)
        exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 h269
          hBA4 hU4_gen hL4_2 hm2 hsig heq hchk.2

private def checkP4Range (U3 L3 : ℕ) : Bool :=
  let M := 289
  allOdd (p4Elim U3 L3) M 7 133

private lemma false_of_checkP4Range {m A SA p4 p5 p6 e4 e5 e6 U3 L3 : ℕ}
    (hm0 : m ≠ 0) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h34 : 131 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_4 : expGe2Mod p4 = true → 2 ≤ e4)
    (hne2_4 : p4 % 5 = 1 → e4 ≠ 2)
    (h173 : p4 = 173 → 2 ≤ e4)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (h269 : p5 = 269 → 2 ≤ e5)
    (hBA : B < A)
    (hU3 : B * SA ≤ U3 * A) (hL3 : L3 * A ≤ B * SA)
    (hm2 : m ^ 2 = ((A * p4 ^ (2 * e4)) * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) =
      ((SA * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hMub : 26 * U3 * 289 * 291 * 293 < 27 * B * 288 * 290 * 292)
    (hchk : checkP4Range U3 L3 = true) : False := by
  have hp4_lt : p4 < 289 := by
    by_contra hge
    have hp4M : 289 ≤ p4 := by omega
    have hp5M : 291 ≤ p5 := by omega
    have hp6M : 293 ≤ p6 := by omega
    have hu4 := up_mono (e := e4) hp4 (by decide) hp4M
    have hu5 := up_mono (e := e5) hp5 (by decide) hp5M
    have hu6 := up_mono (e := e6) hp6 (by decide) hp6M
    have hU : (B * 288 * 290 * 292) * sigma 1 (m ^ 2) ≤ (U3 * 289 * 291 * 293) * m ^ 2 := by
      calc (B * 288 * 290 * 292) * sigma 1 (m ^ 2)
          = (((B * SA) * (288 * sigma 1 (p4 ^ (2 * e4)))) *
              (290 * sigma 1 (p5 ^ (2 * e5)))) *
              (292 * sigma 1 (p6 ^ (2 * e6))) := by rw [hsig]; ring
        _ ≤ (((U3 * A) * (289 * p4 ^ (2 * e4))) * (291 * p5 ^ (2 * e5))) *
              (293 * p6 ^ (2 * e6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hU3 hu4) hu5) hu6
        _ = (U3 * 289 * 291 * 293) * m ^ 2 := by rw [hm2]; ring
    have hDm : B * 288 * 290 * 292 < m ^ 2 := by
      have h4le : 288 ≤ p4 ^ (2 * e4) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p4)
      have h5le : 290 ≤ p5 ^ (2 * e5) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p5)
      have h6le : 292 ≤ p6 ^ (2 * e6) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p6)
      rw [hm2]
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le hBA h4le (pow_pos hp4.pos _))
          h5le (pow_pos hp5.pos _))
        h6le (pow_pos hp6.pos _)
    exact elim_upper27 hm0 heq hDm hU (by linarith only [hMub])
  have helim := of_allOdd 7 133 p4 hchk (by omega) (by omega) (by omega) hp4_lt
  exact false_of_p4Elim hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4 he5 he6
    hge2_4 hne2_4 h173 hge2_5 h269 hBA hU3 hL3 hm2 hsig heq helim

private lemma factor_m6 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6}) :
    m ^ 2 = ((((p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3)) * p4 ^ (2 * m.factorization p4)) *
      p5 ^ (2 * m.factorization p5)) * p6 ^ (2 * m.factorization p6) ∧
    sigma 1 (m ^ 2) = ((((sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2))) * sigma 1 (p3 ^ (2 * m.factorization p3))) *
      sigma 1 (p4 ^ (2 * m.factorization p4))) * sigma 1 (p5 ^ (2 * m.factorization p5))) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 *
      p5 ^ m.factorization p5 * p6 ^ m.factorization p6 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn4 : p4 ∉ ({p5, p6} : Finset ℕ) := by simp; omega
    have hn5 : p5 ∉ ({p6} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
      Finset.prod_insert hn4, Finset.prod_insert hn5, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = ((((p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3)) * p4 ^ (2 * m.factorization p4)) *
      p5 ^ (2 * m.factorization p5)) * p6 ^ (2 * m.factorization p6) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 := h12.trans h23; have h14 := h13.trans h34; have h15 := h14.trans h45
  have h16 := h15.trans h56; have h24 := h23.trans h34; have h25 := h24.trans h45
  have h26 := h25.trans h56; have h35 := h34.trans h45; have h36 := h35.trans h56
  have h46 := h45.trans h56
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)) (hcop hp1 hp5 h15 _ _))
      (hcop hp1 hp6 h16 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)) (hcop hp2 hp5 h25 _ _))
      (hcop hp2 hp6 h26 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3))
      (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 h35 _ _)) (hcop hp3 hp6 h36 _ _)
  have c4 : Nat.Coprime (p4 ^ (2 * m.factorization p4))
      (p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (hcop hp4 hp5 h45 _ _) (hcop hp4 hp6 h46 _ _)
  have c5 : Nat.Coprime (p5 ^ (2 * m.factorization p5)) (p6 ^ (2 * m.factorization p6)) :=
    hcop hp5 hp6 h56 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c4),
    isMultiplicative_sigma.map_mul_of_coprime c5]

private lemma omega6_decompose {m : ℕ} (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧ p6 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd0 hsorted <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
  have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ m.primeFactors := by
    intro q
    have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5, p6] := by
      rw [← hL]; exact (Finset.mem_sort (r := (· ≤ ·))).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    exact hs.symm
  have hpf_eq : m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    Finset.ext fun q => (hmem q).symm
  have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq), Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
  have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp); have h3 := hpr p3 (by simp)
  have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp); have h6 := hpr p6 (by simp)
  exact ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf_eq⟩

private lemma h_chk_2_1 : checkP4Range 1027746903231 1027746903228 = true := by decide
private lemma h_chk_2_3 : checkP4Range 1027747360395 1027747360392 = true := by decide
private lemma h_chk_3_1 : checkP4Range 1027746903319 1027746903316 = true := by decide
private lemma h_chk_3_3 : checkP4Range 1027747360484 1027747360481 = true := by decide

theorem OMA.solution :
    OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro m hodd hc6 hge101 h101d h103d hgt103 hle131 hm3 hm7 _h841 _h6889 hs_e
    _hs3 hs5 _hs7 _hs17 _hs19 _hs29 _hs31 _hs41 _hs43 _hs53 _hs67 _h13 _h4 heq_raw
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := by omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, h27m, hsig_ge] at heq_raw ⊢
    linarith only [heq_raw]
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hc6
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp4_o := hodd_p hp4 h4d
  have hp5_o := hodd_p hp5 h5d
  have hp6_o := hodd_p hp6 h6d
  have hmem_p : ∀ {x : ℕ}, x.Prime → x ∣ m → x ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
    intro x hxp hxd; rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hxp, hxd, hm0⟩
  have hp1_eq : p1 = 101 := by
    have hm1' := hmem_p (by norm_num) h101d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1'
    have hle : p1 ≤ 101 := by
      rcases hm1' with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge101 p1 hp1 h1d)
  subst hp1_eq
  have hp2_eq : p2 = 103 := by
    have hm2' := hmem_p (by norm_num) h103d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2'
    have hle : p2 ≤ 103 := by
      rcases hm2' with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hle (by
      by_contra hlt; push Not at hlt
      have hlt2 : p2 < 103 := hlt
      interval_cases p2; exact absurd hp2 (by norm_num))
  subst hp2_eq
  have hp3_eq : p3 = 131 := by
    have hlo : 131 ≤ p3 := hgt103 p3 hp3 h3d h23
    obtain ⟨q, hqp, hqd, hgtq, hqhi⟩ := hle131
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    have hhi : p3 ≤ 131 := by
      rcases hqm with h | h | h | h | h | h <;> linarith only [h, h12, hgtq, hqhi, h34, h45, h56]
    exact le_antisymm hhi hlo
  subst hp3_eq
  obtain ⟨hm2, hsig⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have he_ge1 : ∀ {p : ℕ}, p.Prime → p ∣ m → 1 ≤ m.factorization p := fun hp hd =>
    (hp.dvd_iff_one_le_factorization hm0).mp hd
  have he1_1 := he_ge1 hp1 h1d
  have he3_1 := he_ge1 hp3 h3d
  have he4_1 := he_ge1 hp4 h4d
  have he5_1 := he_ge1 hp5 h5d
  have he6_1 := he_ge1 hp6 h6d
  have hne2_mod5 : ∀ {p : ℕ}, p.Prime → p % 5 = 1 →
      sigma 1 (p ^ (2 * m.factorization p)) ∣ sigma 1 (m ^ 2) → m.factorization p ≠ 2 := by
    intro p hp hmod hd he2
    rw [he2] at hd
    have h5d : 5 ∣ sigma 1 (p ^ 4) := five_dvd_sigma_four hp hmod
    exact hs5 (dvd_trans h5d hd)
  have hd1_sig : sigma 1 (101 ^ (2 * m.factorization 101)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _
  have hd3_sig : sigma 1 (131 ^ (2 * m.factorization 131)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_left _ _) _) _) _
  have hd4_sig : sigma 1 (p4 ^ (2 * m.factorization p4)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hd5_sig : sigma 1 (p5 ^ (2 * m.factorization p5)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have he1_2 : 2 ≤ m.factorization 101 := by
    by_contra hlt
    have he1_eq : m.factorization 101 = 1 := by omega
    have hnot10303 : ¬ 10303 ∣ sigma 1 (m ^ 2) :=
      hs_e 10303 (by norm_num) (by norm_num) euler_bad_10303
    have hd1 := hd1_sig
    rw [he1_eq] at hd1
    have hval : sigma 1 (101 ^ (2 * 1)) = 10303 :=
      sigma_prime_pow_val 101 2 10303 hp1 (by norm_num)
    rw [hval] at hd1
    exact hnot10303 hd1
  have he1_3 : 3 ≤ m.factorization 101 := by
    have hne2 := hne2_mod5 hp1 (by decide) hd1_sig
    omega
  have he2_2 : 2 ≤ m.factorization 103 :=
    (hp2.pow_dvd_iff_le_factorization hm0).mp (hm3 103 hp2 h2d (by decide))
  have hge2_p : ∀ {p : ℕ}, p.Prime → p ∣ m → expGe2Mod p = true → 2 ≤ m.factorization p := by
    intro p hp hd hmod
    simp only [expGe2Mod, Bool.or_eq_true, beq_iff_eq] at hmod
    have hsq : p ^ 2 ∣ m := by
      rcases hmod with (h3 | h72) | h74
      · exact hm3 p hp hd h3
      · exact hm7 p hp hd (Or.inl h72)
      · exact hm7 p hp hd (Or.inr h74)
    exact (hp.pow_dvd_iff_le_factorization hm0).mp hsq
  have hge2_4 := hge2_p hp4 h4d
  have hne2_4 : p4 % 5 = 1 → m.factorization p4 ≠ 2 := fun hmod => hne2_mod5 hp4 hmod hd4_sig
  have h173 : p4 = 173 → 2 ≤ m.factorization p4 := by
    intro hp4eq
    by_contra hlt
    have he4_eq : m.factorization p4 = 1 := by omega
    have hnot30103 : ¬ 30103 ∣ sigma 1 (m ^ 2) :=
      hs_e 30103 (by norm_num) (by norm_num) euler_bad_30103
    have hd4 := hd4_sig
    rw [he4_eq, hp4eq] at hd4
    have hval : sigma 1 (173 ^ (2 * 1)) = 30103 :=
      sigma_prime_pow_val 173 2 30103 (by norm_num) (by norm_num)
    rw [hval] at hd4
    exact hnot30103 hd4
  have hge2_5 := hge2_p hp5 h5d
  have h269 : p5 = 269 → 2 ≤ m.factorization p5 := by
    intro hp5eq
    by_contra hlt
    have he5_eq : m.factorization p5 = 1 := by omega
    have hnot151 : ¬ 151 ∣ sigma 1 (m ^ 2) :=
      hs_e 151 (by norm_num) (by norm_num) euler_bad_151
    have hd5 := hd5_sig
    rw [he5_eq, hp5eq] at hd5
    have hval : sigma 1 (269 ^ (2 * 1)) = 72631 :=
      sigma_prime_pow_val 269 2 72631 (by norm_num) (by norm_num)
    rw [hval] at hd5
    exact hnot151 (dvd_trans ⟨481, by norm_num⟩ hd5)
  set A0 := (101 ^ (2 * m.factorization 101) * 103 ^ (2 * m.factorization 103)) *
    131 ^ (2 * m.factorization 131)
  set SA0 := (sigma 1 (101 ^ (2 * m.factorization 101)) *
    sigma 1 (103 ^ (2 * m.factorization 103))) * sigma 1 (131 ^ (2 * m.factorization 131))
  have hBA0 : B < A0 := by
    have h1 : 101 ^ 6 ≤ 101 ^ (2 * m.factorization 101) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 103 ^ 4 ≤ 103 ^ (2 * m.factorization 103) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 131 ^ 2 ≤ 131 ^ (2 * m.factorization 131) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hprod : (101 ^ 6 * 103 ^ 4) * 131 ^ 2 ≤ A0 :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hB_lt : B < (101 ^ 6 * 103 ^ 4) * 131 ^ 2 := by norm_num
    exact lt_of_lt_of_le hB_lt hprod
  have h0 : B * 1 ≤ B * 1 := le_rfl
  have hU1 := ubStep_spec h0 (sigma_prime_pow_mul_sub_le 101 (2 * m.factorization 101) hp1) (by decide)
  have hL1 := lbStep_spec h0 (prime_pow_sigma_lower6 hp1 he1_3) (by decide)
  have hU1_eq : ubStep B 101 (101 - 1) = 1010000000000 := by decide
  have hL1_eq : lbStep B (101 ^ 6 + 101 ^ 5 + 101 ^ 4 + 101 ^ 3 + 101 ^ 2 + 101 + 1) (101 ^ 6) =
      1009999999999 := by decide
  rw [hU1_eq] at hU1
  rw [hL1_eq] at hL1
  by_cases he2_eq2 : m.factorization 103 = 2
  · have hU2 := ubStep_spec hU1 (prime_pow_sigma_ub2 hp2 he2_eq2) (by decide)
    have hL2 := lbStep_spec hL1 (prime_pow_sigma_lower4 hp2 he2_2) (by decide)
    have hU2_eq : ubStep 1010000000000 (103 ^ 4 + 103 ^ 3 + 103 ^ 2 + 103 + 1) (103 ^ 4) =
        1019901960697 := by decide
    have hL2_eq : lbStep 1009999999999 (103 ^ 4 + 103 ^ 3 + 103 ^ 2 + 103 + 1) (103 ^ 4) =
        1019901960695 := by decide
    rw [hU2_eq] at hU2; rw [hL2_eq] at hL2
    by_cases he3_eq1 : m.factorization 131 = 1
    · have hU3 := ubStep_spec hU2 (prime_pow_sigma_ub1 hp3 he3_eq1) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower2 hp3 he3_1) (by decide)
      have hU3_eq : ubStep 1019901960697 (131 ^ 2 + 131 + 1) (131 ^ 2) = 1027746903231 := by decide
      have hL3_eq : lbStep 1019901960695 (131 ^ 2 + 131 + 1) (131 ^ 2) = 1027746903228 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hne2_4 h173 hge2_5 h269 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by norm_num) h_chk_2_1
    · have hne2_3 : m.factorization 131 ≠ 2 := hne2_mod5 hp3 (by decide) hd3_sig
      have he3_3 : 3 ≤ m.factorization 131 := by omega
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 131 (2 * m.factorization 131) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower6 hp3 he3_3) (by decide)
      have hU3_eq : ubStep 1019901960697 131 (131 - 1) = 1027747360395 := by decide
      have hL3_eq : lbStep 1019901960695 (131 ^ 6 + 131 ^ 5 + 131 ^ 4 + 131 ^ 3 + 131 ^ 2 + 131 + 1)
          (131 ^ 6) = 1027747360392 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hne2_4 h173 hge2_5 h269 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by norm_num) h_chk_2_3
  · have he2_3 : 3 ≤ m.factorization 103 := by omega
    have hU2 := ubStep_spec hU1 (sigma_prime_pow_mul_sub_le 103 (2 * m.factorization 103) hp2) (by decide)
    have hL2 := lbStep_spec hL1 (prime_pow_sigma_lower6 hp2 he2_3) (by decide)
    have hU2_eq : ubStep 1010000000000 103 (103 - 1) = 1019901960785 := by decide
    have hL2_eq : lbStep 1009999999999 (103 ^ 6 + 103 ^ 5 + 103 ^ 4 + 103 ^ 3 + 103 ^ 2 + 103 + 1)
        (103 ^ 6) = 1019901960783 := by decide
    rw [hU2_eq] at hU2; rw [hL2_eq] at hL2
    by_cases he3_eq1 : m.factorization 131 = 1
    · have hU3 := ubStep_spec hU2 (prime_pow_sigma_ub1 hp3 he3_eq1) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower2 hp3 he3_1) (by decide)
      have hU3_eq : ubStep 1019901960785 (131 ^ 2 + 131 + 1) (131 ^ 2) = 1027746903319 := by decide
      have hL3_eq : lbStep 1019901960783 (131 ^ 2 + 131 + 1) (131 ^ 2) = 1027746903316 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hne2_4 h173 hge2_5 h269 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by norm_num) h_chk_3_1
    · have hne2_3 : m.factorization 131 ≠ 2 := hne2_mod5 hp3 (by decide) hd3_sig
      have he3_3 : 3 ≤ m.factorization 131 := by omega
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 131 (2 * m.factorization 131) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower6 hp3 he3_3) (by decide)
      have hU3_eq : ubStep 1019901960785 131 (131 - 1) = 1027747360484 := by decide
      have hL3_eq : lbStep 1019901960783 (131 ^ 6 + 131 ^ 5 + 131 ^ 4 + 131 ^ 3 + 131 ^ 2 + 131 + 1)
          (131 ^ 6) = 1027747360481 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hne2_4 h173 hge2_5 h269 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by norm_num) h_chk_3_3
