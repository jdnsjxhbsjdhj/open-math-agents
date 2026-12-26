import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

open ArithmeticFunction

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

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) ≤ p * p ^ k := by
  rw [mul_comm, mul_sub_one_sigma_prime_pow p k hp, pow_succ']
  exact Nat.sub_le _ _

private lemma sigma_prime_pow_mono (p a b : ℕ) (hp : p.Prime) (hab : a ≤ b) :
    sigma 1 (p ^ a) * p ^ b ≤ sigma 1 (p ^ b) * p ^ a := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  have ha : (p - 1) * sigma 1 (p ^ a) = p ^ (a + 1) - 1 := mul_sub_one_sigma_prime_pow p a hp
  have hb : (p - 1) * sigma 1 (p ^ b) = p ^ (b + 1) - 1 := mul_sub_one_sigma_prime_pow p b hp
  rw [← mul_assoc, ha, ← mul_assoc, hb]
  have hpow_le : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp.pos hab
  have h1a : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have h1b : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  zify [h1a, h1b]
  have hpow_le_z : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast hpow_le
  have hring : (p : ℤ) ^ (a + 1) * (p : ℤ) ^ b = (p : ℤ) ^ (b + 1) * (p : ℤ) ^ a := by ring
  nlinarith

private lemma quad_ratio_mono {a b : ℕ} (hab : a ≤ b) :
    (b ^ 2 + b + 1) * a ^ 2 ≤ b ^ 2 * (a ^ 2 + a + 1) := by
  have a1 : b * a ^ 2 ≤ b ^ 2 * a := by
    calc b * a ^ 2 = (b * a) * a := by ring
      _ ≤ (b * b) * a := Nat.mul_le_mul_right a (Nat.mul_le_mul_left b hab)
      _ = b ^ 2 * a := by ring
  have a2 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
  linarith only [a1, a2]

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma ub_eq_factor {p e k v : ℕ} (hp : p.Prime) (hek : e = k)
    (hv : (p - 1) * v = p ^ (2 * k + 1) - 1) :
    sigma 1 (p ^ (2 * e)) * p ^ (2 * k) ≤ v * p ^ (2 * e) := by
  rw [hek, sigma_prime_pow_val p (2 * k) v hp hv]

private lemma ub_eq_factor_d {p e k v d : ℕ} (hp : p.Prime) (hek : e = k)
    (hd : d = p ^ (2 * k)) (hv : (p - 1) * v = p ^ (2 * k + 1) - 1) :
    sigma 1 (p ^ (2 * e)) * d ≤ v * p ^ (2 * e) := by
  rw [hd]; exact ub_eq_factor hp hek hv

private lemma ub_gen_factor (p e : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ (2 * e)) * (p - 1) ≤ p * p ^ (2 * e) :=
  sigma_prime_pow_mul_sub_le p (2 * e) hp

private lemma ub_q_factor {q eq Q : ℕ} (hq : q.Prime) (hQ1 : 1 < Q) (hQq : Q ≤ q) :
    sigma 1 (q ^ (2 * eq)) * (Q - 1) ≤ Q * q ^ (2 * eq) := by
  have hsub : (Q - 1) * q ≤ Q * (q - 1) := by
    zify [le_of_lt hQ1, le_of_lt (lt_of_lt_of_le hQ1 hQq)]; linarith
  have hsig := sigma_prime_pow_mul_sub_le q (2 * eq) hq
  have hqpos : 0 < q - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hQ1 hQq)
  have hmul : sigma 1 (q ^ (2 * eq)) * (Q - 1) * (q - 1) ≤ Q * q ^ (2 * eq) * (q - 1) := by
    calc sigma 1 (q ^ (2 * eq)) * (Q - 1) * (q - 1)
        = (sigma 1 (q ^ (2 * eq)) * (q - 1)) * (Q - 1) := by ring
      _ ≤ (q * q ^ (2 * eq)) * (Q - 1) := Nat.mul_le_mul_right _ hsig
      _ = ((Q - 1) * q) * q ^ (2 * eq) := by ring
      _ ≤ (Q * (q - 1)) * q ^ (2 * eq) := Nat.mul_le_mul_right _ hsub
      _ = Q * q ^ (2 * eq) * (q - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hqpos

private lemma lb_ge_factor {p e k v : ℕ} (hp : p.Prime) (hek : k ≤ e)
    (hv : (p - 1) * v = p ^ (2 * k + 1) - 1) :
    v * p ^ (2 * e) ≤ p ^ (2 * k) * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_prime_pow_mono p (2 * k) (2 * e) hp (by omega)
  rw [sigma_prime_pow_val p (2 * k) v hp hv] at h
  simpa [mul_comm] using h

private lemma lb_ge_factor_d {p e k v d : ℕ} (hp : p.Prime) (hek : k ≤ e)
    (hd : d = p ^ (2 * k)) (hv : (p - 1) * v = p ^ (2 * k + 1) - 1) :
    v * p ^ (2 * e) ≤ d * sigma 1 (p ^ (2 * e)) := by
  rw [hd]; exact lb_ge_factor hp hek hv

private lemma lb_q_factor {q eq Q : ℕ} (hq : q.Prime) (he1 : 1 ≤ eq) (hqQ : q ≤ Q) :
    (Q ^ 2 + Q + 1) * q ^ (2 * eq) ≤ Q ^ 2 * sigma 1 (q ^ (2 * eq)) := by
  have hsig2 : sigma 1 (q ^ 2) = q ^ 2 + q + 1 := by
    apply sigma_prime_pow_val q 2 (q ^ 2 + q + 1) hq
    have hq1 : 1 ≤ q := hq.one_le
    have hq3 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ hq.pos
    zify [hq1, hq3]
    ring
  have hm := sigma_prime_pow_mono q 2 (2 * eq) hq (by omega)
  rw [hsig2] at hm
  have hineq := quad_ratio_mono hqQ
  have hmul : (Q ^ 2 + Q + 1) * q ^ (2 * eq) * q ^ 2 ≤ Q ^ 2 * sigma 1 (q ^ (2 * eq)) * q ^ 2 := by
    calc (Q ^ 2 + Q + 1) * q ^ (2 * eq) * q ^ 2
        = ((Q ^ 2 + Q + 1) * q ^ 2) * q ^ (2 * eq) := by ring
      _ ≤ (Q ^ 2 * (q ^ 2 + q + 1)) * q ^ (2 * eq) := Nat.mul_le_mul_right _ hineq
      _ = Q ^ 2 * ((q ^ 2 + q + 1) * q ^ (2 * eq)) := by ring
      _ ≤ Q ^ 2 * (sigma 1 (q ^ (2 * eq)) * q ^ 2) := Nat.mul_le_mul_left _ hm
      _ = Q ^ 2 * sigma 1 (q ^ (2 * eq)) * q ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hq.pos 2)

private lemma lb_weaken {N0 D0 N D B S : ℕ} (hD : 0 < D)
    (h : N * B ≤ D * S) (hle : N0 * D ≤ N * D0) : N0 * B ≤ D0 * S := by
  have h1 : N0 * B * D ≤ D0 * S * D := by
    calc N0 * B * D = (N0 * D) * B := by ring
      _ ≤ (N * D0) * B := Nat.mul_le_mul_right B hle
      _ = D0 * (N * B) := by ring
      _ ≤ D0 * (D * S) := Nat.mul_le_mul_left D0 h
      _ = D0 * S * D := by ring
  exact Nat.le_of_mul_le_mul_right h1 hD

private lemma lo_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma up_step {U0 M0 B0 S0 num den B1 S1 : ℕ}
    (h0 : S0 * M0 ≤ U0 * B0) (h1 : S1 * den ≤ num * B1) :
    (S0 * S1) * (M0 * den) ≤ (U0 * num) * (B0 * B1) := by
  calc (S0 * S1) * (M0 * den) = (S0 * M0) * (S1 * den) := by ring
    _ ≤ (U0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (U0 * num) * (B0 * B1) := by ring

private lemma contradict_of_upper_bound {b M N : ℕ} (hb0 : b ≠ 0)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2 : M < b ^ 2) (hbound : sigma 1 (b ^ 2) * M ≤ N * b ^ 2)
    (hgap : 2 * N < 3 * M) : False := by
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0); omega
  have h2s : 2 * sigma 1 (b ^ 2) + 1 = 3 * b ^ 2 := by omega
  nlinarith

private lemma contradict_of_lower_bound {b D N : ℕ} (hb0 : b ≠ 0)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hDpos : 0 < D) (hbound : N * b ^ 2 ≤ D * sigma 1 (b ^ 2))
    (hge : 3 * D ≤ 2 * N) : False := by
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0); omega
  have h2s : 2 * sigma 1 (b ^ 2) + 1 = 3 * b ^ 2 := by omega
  nlinarith

private lemma sub_one_le_pow {p e : ℕ} (_hp : p.Prime) (he : 1 ≤ e) : p - 1 ≤ p ^ (2 * e) :=
  le_trans (Nat.sub_le p 1) (Nat.le_self_pow (by omega) p)

private lemma sub_one_lt_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : p - 1 < p ^ (2 * e) :=
  lt_of_lt_of_le (Nat.sub_lt hp.pos zero_lt_one) (Nat.le_self_pow (by omega) p)

private lemma p5_ge_of_lb {b P5 S5 p5 p6 e5 e6 N0 D0 : ℕ} (lo5 : ℕ)
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp5o : p5 % 2 = 1) (hlo_o : lo5 % 2 = 1)
    (he5 : 1 ≤ e5)
    (hb2 : b ^ 2 = P5 * p5 ^ (2 * e5) * p6 ^ (2 * e6))
    (hsig : sigma 1 (b ^ 2) = S5 * sigma 1 (p5 ^ (2 * e5)) * sigma 1 (p6 ^ (2 * e6)))
    (hL5 : N0 * P5 ≤ D0 * S5) (hD0 : 0 < D0) (hlo2 : 2 < lo5)
    (hfail : 3 * (D0 * (lo5 - 2) ^ 2 * 1) ≤ 2 * (N0 * ((lo5 - 2) ^ 2 + (lo5 - 2) + 1) * 1)) :
    lo5 ≤ p5 := by
  by_contra hlt
  have hle : p5 ≤ lo5 - 2 := by omega
  have hl5 := lb_q_factor hp5 he5 hle
  have hl6 : 1 * p6 ^ (2 * e6) ≤ 1 * sigma 1 (p6 ^ (2 * e6)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hp6.ne_zero)
  have hL := lo_step (lo_step hL5 hl5) hl6
  rw [← hb2, ← hsig] at hL
  have hDpos : 0 < D0 * (lo5 - 2) ^ 2 * 1 := by
    have : 0 < lo5 - 2 := by omega
    positivity
  exact contradict_of_lower_bound hb0 heq hDpos hL hfail

private lemma p5_le_of_ub {b P5 S5 p5 p6 e5 e6 U0 V0 : ℕ} (hi5 : ℕ)
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (h56 : p5 < p6)
    (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1) (hhi_o : hi5 % 2 = 1)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hb2 : b ^ 2 = P5 * p5 ^ (2 * e5) * p6 ^ (2 * e6))
    (hsig : sigma 1 (b ^ 2) = S5 * sigma 1 (p5 ^ (2 * e5)) * sigma 1 (p6 ^ (2 * e6)))
    (hU5 : S5 * V0 ≤ U0 * P5) (hV0 : V0 ≤ P5)
    (hfail : 2 * (U0 * (hi5 + 2) * (hi5 + 4)) < 3 * (V0 * (hi5 + 2 - 1) * (hi5 + 4 - 1))) :
    p5 ≤ hi5 := by
  by_contra hgt
  have hge5 : hi5 + 2 ≤ p5 := by omega
  have hge6 : hi5 + 4 ≤ p6 := by omega
  have hu5 := ub_q_factor (eq := e5) hp5 (by omega) hge5
  have hu6 := ub_q_factor (eq := e6) hp6 (by omega) hge6
  have hU := up_step (up_step hU5 hu5) hu6
  rw [← hb2, ← hsig] at hU
  have hP5pos : 0 < P5 := by
    by_contra h0
    have hP0 : P5 = 0 := by omega
    rw [hP0, zero_mul, zero_mul] at hb2
    have : 0 < b ^ 2 := pow_pos (Nat.pos_of_ne_zero hb0) 2
    omega
  have h5le : hi5 + 2 - 1 ≤ p5 ^ (2 * e5) :=
    le_trans (Nat.sub_le _ 1) (le_trans hge5 (Nat.le_self_pow (by omega) p5))
  have h6lt : hi5 + 4 - 1 < p6 ^ (2 * e6) :=
    lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
      (le_trans hge6 (Nat.le_self_pow (by omega) p6))
  have hMlt : V0 * (hi5 + 2 - 1) * (hi5 + 4 - 1) < b ^ 2 := by
    rw [hb2]
    have h05 : V0 * (hi5 + 2 - 1) ≤ P5 * p5 ^ (2 * e5) := Nat.mul_le_mul hV0 h5le
    have hpos : 0 < P5 * p5 ^ (2 * e5) := Nat.mul_pos hP5pos (pow_pos hp5.pos _)
    calc V0 * (hi5 + 2 - 1) * (hi5 + 4 - 1) ≤ (P5 * p5 ^ (2 * e5)) * (hi5 + 4 - 1) :=
          Nat.mul_le_mul_right _ h05
      _ < (P5 * p5 ^ (2 * e5)) * p6 ^ (2 * e6) := Nat.mul_lt_mul_of_pos_left h6lt hpos
  exact contradict_of_upper_bound hb0 heq hMlt hU hfail

private lemma close_p6_split {b P6 S6 p6 e6 L6 D6 U6 M6 : ℕ}
    (Klo Khi : ℕ)
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hp6 : p6.Prime) (he6 : 1 ≤ e6)
    (hb2 : b ^ 2 = P6 * p6 ^ (2 * e6))
    (hsig : sigma 1 (b ^ 2) = S6 * sigma 1 (p6 ^ (2 * e6)))
    (hL6 : L6 * P6 ≤ D6 * S6) (hD6 : 0 < D6)
    (hU6 : S6 * M6 ≤ U6 * P6) (hM6 : M6 ≤ P6)
    (hKhi1 : 1 < Khi) (hsplit : p6 ≤ Klo ∨ Khi ≤ p6)
    (hlo : 3 * (D6 * Klo ^ 2) ≤ 2 * (L6 * (Klo ^ 2 + Klo + 1)))
    (hup : 2 * (U6 * Khi) < 3 * (M6 * (Khi - 1))) : False := by
  rcases hsplit with hle | hge
  · have hl6 := lb_q_factor hp6 he6 hle
    have hL := lo_step hL6 hl6
    rw [← hb2, ← hsig] at hL
    have hKpos : 0 < Klo := lt_of_lt_of_le hp6.pos hle
    exact contradict_of_lower_bound hb0 heq (by positivity) hL hlo
  · have hu6 := ub_q_factor (eq := e6) hp6 hKhi1 hge
    have hU := up_step hU6 hu6
    rw [← hb2, ← hsig] at hU
    have hP6pos : 0 < P6 := by
      by_contra h0
      have hP0 : P6 = 0 := by omega
      rw [hP0, zero_mul] at hb2
      have : 0 < b ^ 2 := pow_pos (Nat.pos_of_ne_zero hb0) 2
      omega
    have hKlt : Khi - 1 < p6 ^ (2 * e6) :=
      lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
        (le_trans hge (Nat.le_self_pow (by omega) p6))
    have hMlt : M6 * (Khi - 1) < b ^ 2 := by
      rw [hb2]
      calc M6 * (Khi - 1) ≤ P6 * (Khi - 1) := Nat.mul_le_mul_right _ hM6
        _ < P6 * p6 ^ (2 * e6) := Nat.mul_lt_mul_of_pos_left hKlt hP6pos
    exact contradict_of_upper_bound hb0 heq hMlt hU hup

private def modPowAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e == 0 then 1 % m
    else
      let half := modPowAux a m fuel (e / 2)
      let sq := (half * half) % m
      if e % 2 == 0 then sq else (sq * a) % m

private lemma modPowAux_cast (a m : ℕ) :
    ∀ fuel e : ℕ, e < 2 ^ fuel → ((modPowAux a m fuel e : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0
    simp [modPowAux]
  | succ fuel ih =>
    intro e he
    unfold modPowAux
    split_ifs with h0 hev
    · simp only [beq_iff_eq] at h0; subst h0; simp
    · simp only [beq_iff_eq] at hev
      have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      have h2 : e / 2 + e / 2 = e := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ih (e / 2) hhalf, ← pow_add, h2]
    · simp only [beq_iff_eq] at hev
      have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      have h2 : e / 2 + e / 2 + 1 = e := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul,
        ih (e / 2) hhalf, ← pow_add, ← pow_succ, h2]

private lemma modPowAux_lt (a m fuel e : ℕ) (hm : 0 < m) : modPowAux a m fuel e < m := by
  cases fuel with
  | zero => simp only [modPowAux]; exact Nat.mod_lt _ hm
  | succ fuel =>
    unfold modPowAux
    split_ifs <;> exact Nat.mod_lt _ hm

private lemma not_dvd_sigma_euler3 {b : ℕ} (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hflt_lt : (q - 1) / 2 < 2 ^ 25)
    (hbad : modPowAux 3 q 25 ((q - 1) / 2) ≠ 1) : ¬ q ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0); omega
  have hnat : 3 * b ^ 2 = 1 + q * (2 * k) := by
    rw [hk] at heq; zify [h3b1] at heq ⊢; linarith only [heq]
  have h3b : (3 : ZMod q) * (b : ZMod q) ^ 2 = 1 := by
    have hz := congrArg (Nat.cast : ℕ → ZMod q) hnat
    push_cast at hz
    simpa using hz
  have hbz : (b : ZMod q) ≠ 0 := fun hb => by rw [hb] at h3b; simp at h3b
  have hflt : (b : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hbz
  have hodd_q : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  have h2k : 2 * ((q - 1) / 2) = q - 1 := by omega
  have hpow := congrArg (fun x : ZMod q => x ^ ((q - 1) / 2)) h3b
  rw [mul_pow, ← pow_mul, h2k, hflt, mul_one, one_pow] at hpow
  change ((3 : ℕ) : ZMod q) ^ ((q - 1) / 2) = 1 at hpow
  rw [← modPowAux_cast 3 q 25 ((q - 1) / 2) hflt_lt] at hpow
  have hv := congrArg ZMod.val hpow
  have hlt := modPowAux_lt 3 q 25 ((q - 1) / 2) hq.pos
  rw [ZMod.val_natCast, ZMod.val_one, Nat.mod_eq_of_lt hlt] at hv
  exact hbad hv

private lemma dvd_sigma_of_factorization_eq {b p q k : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
    (hfa : b.factorization p = k) (hq : q ∣ sigma 1 (p ^ (2 * k))) : q ∣ sigma 1 (b ^ 2) := by
  let r := b / p ^ k
  have hbr : b = p ^ k * r := by
    dsimp [r]; rw [← hfa]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd b p)).symm
  have hpnd : ¬ p ∣ r := by simpa [r, hfa] using Nat.not_dvd_ordCompl hp hb0
  have hcop2 : Nat.Coprime (p ^ (2 * k)) (r ^ 2) := by
    convert (Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpnd)).pow 2 2 using 1; ring
  have hbsq : b ^ 2 = p ^ (2 * k) * r ^ 2 := by rw [hbr]; ring
  rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  exact dvd_mul_of_dvd_left hq _

private lemma not_fact_eq_of_bad_dvd {b p k r qf : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
    (hbad : ¬ r ∣ sigma 1 (b ^ 2))
    (hv : (p - 1) * (r * qf) = p ^ (2 * k + 1) - 1) :
    b.factorization p ≠ k := by
  intro hfa
  have hsig : sigma 1 (p ^ (2 * k)) = r * qf := sigma_prime_pow_val p (2 * k) (r * qf) hp hv
  exact hbad (dvd_sigma_of_factorization_eq hb0 hp hfa (hsig ▸ ⟨qf, rfl⟩))

private lemma omega7_decompose {b : ℕ} (hcard : b.primeFactors.card = 7) :
    ∃ p0 p1 p2 p3 p4 p5 p6 : ℕ,
      p0 < p1 ∧ p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p0.Prime ∧ p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p0 ∣ b ∧ p1 ∣ b ∧ p2 ∣ b ∧ p3 ∣ b ∧ p4 ∣ b ∧ p5 ∣ b ∧ p6 ∣ b ∧
      b.primeFactors = ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := b.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 7 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := b.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · have ht : t = [] := by
      rw [hL] at hlen; simp only [List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst ht
    rw [hL] at hnd0 hsorted
    have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
      (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
    have h12 : p1 < p2 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
    have h23 : p2 < p3 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
    have h34 : p3 < p4 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p4 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
    have h45 : p4 < p5 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p5 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
    have h56 : p5 < p6 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).2).1 p6 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).2).1 (by simp [h]))
    have hmem : ∀ q, q ∈ ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ b.primeFactors := by
      intro q
      have hs : q ∈ b.primeFactors ↔ q ∈ [p0, p1, p2, p3, p4, p5, p6] := by
        rw [← hL, Finset.mem_sort (r := (· ≤ ·))]
      rw [hs]; simp [Finset.mem_insert, eq_comm]
    have hpf_eq : b.primeFactors = ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
      Finset.ext fun q => (hmem q).symm
    have hpr : ∀ q ∈ ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ b := fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq),
       Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
    have h0 := hpr p0 (by simp); have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp)
    have h3 := hpr p3 (by simp); have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp)
    have h6 := hpr p6 (by simp)
    exact ⟨p0, p1, p2, p3, p4, p5, p6, h01, h12, h23, h34, h45, h56,
      h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h0.2, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf_eq⟩

private lemma factor_b7 {b p0 p1 p2 p3 p4 p5 p6 : ℕ} (hb0 : b ≠ 0)
    (hpf : b.primeFactors = ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ))
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) :
    b ^ 2 = p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
      p2 ^ (2 * b.factorization p2) * p3 ^ (2 * b.factorization p3) *
      p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5) *
      p6 ^ (2 * b.factorization p6) ∧
    sigma 1 (b ^ 2) = sigma 1 (p0 ^ (2 * b.factorization p0)) *
      sigma 1 (p1 ^ (2 * b.factorization p1)) * sigma 1 (p2 ^ (2 * b.factorization p2)) *
      sigma 1 (p3 ^ (2 * b.factorization p3)) * sigma 1 (p4 ^ (2 * b.factorization p4)) *
      sigma 1 (p5 ^ (2 * b.factorization p5)) * sigma 1 (p6 ^ (2 * b.factorization p6)) := by
  have hb_prod : b = ∏ p ∈ b.primeFactors, p ^ (b.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hb0).symm
  have h10 : p0 ∉ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
  have h11 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
  have h12' : p2 ∉ ({p3, p4, p5, p6} : Finset ℕ) := by simp; omega
  have h13 : p3 ∉ ({p4, p5, p6} : Finset ℕ) := by simp; omega
  have h14 : p4 ∉ ({p5, p6} : Finset ℕ) := by simp; omega
  have h15 : p5 ∉ ({p6} : Finset ℕ) := by simp; omega
  rw [hpf, Finset.prod_insert h10, Finset.prod_insert h11, Finset.prod_insert h12',
    Finset.prod_insert h13, Finset.prod_insert h14, Finset.prod_insert h15,
    Finset.prod_singleton] at hb_prod
  have hbsq : b ^ 2 = p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
      p2 ^ (2 * b.factorization p2) * p3 ^ (2 * b.factorization p3) *
      p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5) *
      p6 ^ (2 * b.factorization p6) := by
    conv_lhs => rw [hb_prod]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2, ← mul_assoc]
  have hcop : ∀ {a c : ℕ}, a.Prime → c.Prime → a < c → ∀ x y, Nat.Coprime (a ^ x) (c ^ y) :=
    fun ha hc hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hc).mp hd; omega)).pow x y)
  have hsig : sigma 1 (b ^ 2) = sigma 1 (p0 ^ (2 * b.factorization p0)) *
      sigma 1 (p1 ^ (2 * b.factorization p1)) * sigma 1 (p2 ^ (2 * b.factorization p2)) *
      sigma 1 (p3 ^ (2 * b.factorization p3)) * sigma 1 (p4 ^ (2 * b.factorization p4)) *
      sigma 1 (p5 ^ (2 * b.factorization p5)) * sigma 1 (p6 ^ (2 * b.factorization p6)) := by
    rw [hbsq]
    have hc0 : Nat.Coprime (p0 ^ (2 * b.factorization p0))
        (p1 ^ (2 * b.factorization p1) * p2 ^ (2 * b.factorization p2) *
         p3 ^ (2 * b.factorization p3) * p4 ^ (2 * b.factorization p4) *
         p5 ^ (2 * b.factorization p5) * p6 ^ (2 * b.factorization p6)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right (Nat.Coprime.mul_right
          (hcop hp0 hp1 h01 _ _) (hcop hp0 hp2 (by omega) _ _))
          (hcop hp0 hp3 (by omega) _ _)) (hcop hp0 hp4 (by omega) _ _))
          (hcop hp0 hp5 (by omega) _ _)) (hcop hp0 hp6 (by omega) _ _)
    have hc1 : Nat.Coprime (p1 ^ (2 * b.factorization p1))
        (p2 ^ (2 * b.factorization p2) * p3 ^ (2 * b.factorization p3) *
         p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5) *
         p6 ^ (2 * b.factorization p6)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right
          (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 (by omega) _ _))
          (hcop hp1 hp4 (by omega) _ _)) (hcop hp1 hp5 (by omega) _ _))
          (hcop hp1 hp6 (by omega) _ _)
    have hc2 : Nat.Coprime (p2 ^ (2 * b.factorization p2))
        (p3 ^ (2 * b.factorization p3) * p4 ^ (2 * b.factorization p4) *
         p5 ^ (2 * b.factorization p5) * p6 ^ (2 * b.factorization p6)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 (by omega) _ _))
        (hcop hp2 hp5 (by omega) _ _)) (hcop hp2 hp6 (by omega) _ _)
    have hc3 : Nat.Coprime (p3 ^ (2 * b.factorization p3))
        (p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5) *
         p6 ^ (2 * b.factorization p6)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 (by omega) _ _)) (hcop hp3 hp6 (by omega) _ _)
    have hc4 : Nat.Coprime (p4 ^ (2 * b.factorization p4))
        (p5 ^ (2 * b.factorization p5) * p6 ^ (2 * b.factorization p6)) :=
      Nat.Coprime.mul_right (hcop hp4 hp5 h45 _ _) (hcop hp4 hp6 (by omega) _ _)
    have hc5 : Nat.Coprime (p5 ^ (2 * b.factorization p5)) (p6 ^ (2 * b.factorization p6)) :=
      hcop hp5 hp6 h56 _ _
    simp only [mul_assoc]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using hc0),
      isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using hc1),
      isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using hc2),
      isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using hc3),
      isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using hc4),
      isMultiplicative_sigma.map_mul_of_coprime hc5]
  exact ⟨hbsq, hsig⟩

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

private def p5SmallDivs : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
private def p6SmallDivs : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private lemma p5SmallDivs_ge2 : ∀ d ∈ p5SmallDivs, 2 ≤ d := by decide
private lemma p6SmallDivs_ge2 : ∀ d ∈ p6SmallDivs, 2 ≤ d := by decide

private def lbFails (N0 D0 p5 w : ℕ) : Bool :=
  decide (3 * D0 * p5 ^ 2 * w ^ 2 ≤ 2 * N0 * (p5 ^ 2 + p5 + 1) * (w ^ 2 + w + 1))

private def p5Elim (U0 V0 N0 D0 : ℕ) (S : List ℕ) (p5 : ℕ) : Bool :=
  if S.contains p5 then true
  else if hasSmallDiv p5 p5SmallDivs then true
  else if 3 * D0 * p5 ^ 2 ≤ 2 * N0 * (p5 ^ 2 + p5 + 1) then true
  else
    let num := 3 * V0 * (p5 - 1)
    let prod := 2 * U0 * p5
    if num ≤ prod then false
    else
      let den := num - prod
      let u0 := num / den
      let u := if u0 % 2 == 0 then u0 - 1 else u0
      if u ≤ p5 then true
      else if lbFails N0 D0 p5 u then true
      else if hasSmallDiv u p6SmallDivs && 2 < u && lbFails N0 D0 p5 (u - 2) then true
      else if hasSmallDiv u p6SmallDivs && hasSmallDiv (u - 2) p6SmallDivs &&
          4 < u && lbFails N0 D0 p5 (u - 4) then true
      else false

private lemma mem_of_p5Elim {U0 V0 N0 D0 p5 p6 : ℕ} {S : List ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (h56 : p5 < p6) (hp6o : p6 % 2 = 1)
    (hup : 3 * V0 * (p5 - 1) * (p6 - 1) ≤ 2 * U0 * p5 * p6)
    (hlo : 2 * N0 * (p5 ^ 2 + p5 + 1) * (p6 ^ 2 + p6 + 1) < 3 * D0 * p5 ^ 2 * p6 ^ 2)
    (hcheck : p5Elim U0 V0 N0 D0 S p5 = true) :
    p5 ∈ S := by
  unfold p5Elim at hcheck
  by_cases hS : S.contains p5 = true
  · exact List.contains_iff_mem.mp hS
  have hS' : S.contains p5 = false := Bool.eq_false_iff.mpr hS
  rw [hS'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases hdiv5 : hasSmallDiv p5 p5SmallDivs = true
  · exact absurd hp5 (not_prime_of_hasSmallDiv hdiv5 p5SmallDivs_ge2)
  have hdiv5' : hasSmallDiv p5 p5SmallDivs = false := Bool.eq_false_iff.mpr hdiv5
  rw [hdiv5'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hlo5 : 2 * N0 * (p5 ^ 2 + p5 + 1) < 3 * D0 * p5 ^ 2 := by
    have hmul : 2 * N0 * (p5 ^ 2 + p5 + 1) * p6 ^ 2 < 3 * D0 * p5 ^ 2 * p6 ^ 2 :=
      lt_of_le_of_lt
        (Nat.mul_le_mul_left _ (show p6 ^ 2 ≤ p6 ^ 2 + p6 + 1 by omega)) hlo
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hnot5 : ¬ (3 * D0 * p5 ^ 2 ≤ 2 * N0 * (p5 ^ 2 + p5 + 1)) := by omega
  simp only [hnot5, ↓reduceIte] at hcheck
  set num := 3 * V0 * (p5 - 1)
  set prod := 2 * U0 * p5
  by_cases hle : num ≤ prod
  · simp [hle] at hcheck
  simp only [hle, ↓reduceIte] at hcheck
  have hgt : prod < num := Nat.lt_of_not_ge hle
  set den := num - prod
  have hden_pos : 0 < den := by omega
  have hmul : den * p6 ≤ num := by
    have hp6_1 : 1 ≤ p6 := hp6.one_le
    have hmul' : (num - prod) * p6 ≤ num := by
      zify [hp6_1, hgt.le] at hup ⊢
      nlinarith only [hup]
    exact hmul'
  set u0 := num / den
  have hp6_le_u0 : p6 ≤ u0 :=
    (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
  set u := if u0 % 2 == 0 then u0 - 1 else u0
  have hp6_le_u : p6 ≤ u := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev; omega
    · exact hp6_le_u0
  have hu_odd : u % 2 = 1 := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev
      have : 1 ≤ u0 := le_trans hp6.one_le hp6_le_u0
      omega
    · simp only [beq_iff_eq] at hev; omega
  have hu_gt : ¬ (u ≤ p5) := by omega
  simp only [hu_gt, ↓reduceIte] at hcheck
  have hmono_fail : ∀ w : ℕ, p6 ≤ w → lbFails N0 D0 p5 w = false := by
    intro w hpw
    simp only [lbFails, decide_eq_false_iff_not, not_le]
    have hq := quad_ratio_mono hpw
    have h1 : 2 * N0 * (p5 ^ 2 + p5 + 1) * (w ^ 2 + w + 1) * p6 ^ 2 ≤
        2 * N0 * (p5 ^ 2 + p5 + 1) * (p6 ^ 2 + p6 + 1) * w ^ 2 := by
      calc 2 * N0 * (p5 ^ 2 + p5 + 1) * (w ^ 2 + w + 1) * p6 ^ 2
          = (2 * N0 * (p5 ^ 2 + p5 + 1)) * ((w ^ 2 + w + 1) * p6 ^ 2) := by ring
        _ ≤ (2 * N0 * (p5 ^ 2 + p5 + 1)) * (w ^ 2 * (p6 ^ 2 + p6 + 1)) :=
            Nat.mul_le_mul_left _ hq
        _ = 2 * N0 * (p5 ^ 2 + p5 + 1) * (p6 ^ 2 + p6 + 1) * w ^ 2 := by ring
    have h2 : 2 * N0 * (p5 ^ 2 + p5 + 1) * (p6 ^ 2 + p6 + 1) * w ^ 2 <
        3 * D0 * p5 ^ 2 * p6 ^ 2 * w ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp6.pos hpw) 2)
    have h3 : 2 * N0 * (p5 ^ 2 + p5 + 1) * (w ^ 2 + w + 1) * p6 ^ 2 <
        3 * D0 * p5 ^ 2 * w ^ 2 * p6 ^ 2 := by
      have : 3 * D0 * p5 ^ 2 * p6 ^ 2 * w ^ 2 = 3 * D0 * p5 ^ 2 * w ^ 2 * p6 ^ 2 := by ring
      exact lt_of_le_of_lt h1 (this ▸ h2)
    exact Nat.lt_of_mul_lt_mul_right h3
  rw [hmono_fail u hp6_le_u] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases hc1 : (hasSmallDiv u p6SmallDivs && decide (2 < u) && lbFails N0 D0 p5 (u - 2)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
    rcases hc1 with ⟨⟨hdiv2, h2u⟩, hlb2⟩
    have hne_u : p6 ≠ u := fun h => not_prime_of_hasSmallDiv hdiv2 p6SmallDivs_ge2 (h ▸ hp6)
    have hfalse := hmono_fail (u - 2) (by omega)
    rw [hfalse] at hlb2; simp at hlb2
  have hc1' : (hasSmallDiv u p6SmallDivs && decide (2 < u) && lbFails N0 D0 p5 (u - 2)) = false :=
    Bool.eq_false_iff.mpr hc1
  rw [hc1'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hc2 : (hasSmallDiv u p6SmallDivs && hasSmallDiv (u - 2) p6SmallDivs &&
      decide (4 < u) && lbFails N0 D0 p5 (u - 4)) = true := by
    by_contra hf
    simp only [Bool.not_eq_true] at hf
    rw [hf] at hcheck; simp at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
  rcases hc2 with ⟨⟨⟨hdiv2, hdiv4⟩, h4u⟩, hlb4⟩
  have hne_u : p6 ≠ u := fun h => not_prime_of_hasSmallDiv hdiv2 p6SmallDivs_ge2 (h ▸ hp6)
  have hne_u2 : p6 ≠ u - 2 := fun h => not_prime_of_hasSmallDiv hdiv4 p6SmallDivs_ge2 (h ▸ hp6)
  have hfalse := hmono_fail (u - 4) (by omega)
  rw [hfalse] at hlb4; simp at hlb4

private def allP5ElimOddPow (U0 V0 N0 D0 : ℕ) (S : List ℕ) (hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < hi then p5Elim U0 V0 N0 D0 S lo else true
  | d + 1, lo =>
    allP5ElimOddPow U0 V0 N0 D0 S hi d lo &&
    allP5ElimOddPow U0 V0 N0 D0 S hi d (lo + 2 * 2 ^ d)

private lemma p5Elim_of_allP5ElimOddPow {U0 V0 N0 D0 hi : ℕ} {S : List ℕ} :
    ∀ (d lo k : ℕ), allP5ElimOddPow U0 V0 N0 D0 S hi d lo = true →
      k < 2 ^ d → lo + 2 * k < hi → p5Elim U0 V0 N0 D0 S (lo + 2 * k) = true := by
  intro d
  induction d with
  | zero =>
    intro lo k h hk hhi
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Nat.mul_zero, Nat.add_zero] at hhi ⊢
    simp only [allP5ElimOddPow, hhi, ↓reduceIte] at h
    exact h
  | succ d ih =>
    intro lo k h hk hhi
    simp only [allP5ElimOddPow, Bool.and_eq_true] at h
    by_cases hlt : k < 2 ^ d
    · exact ih lo k h.1 hlt hhi
    · have h1 := ih (lo + 2 * 2 ^ d) (k - 2 ^ d) h.2 (by rw [pow_succ] at hk; omega) (by omega)
      have heq : lo + 2 * 2 ^ d + 2 * (k - 2 ^ d) = lo + 2 * k := by omega
      rwa [heq] at h1

private lemma p5_in_list {b P5 S5 p5 p6 e5 e6 U0 V0 N0 D0 : ℕ} {S : List ℕ}
    (lo5 hi5 depth : ℕ)
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (h56 : p5 < p6)
    (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1) (hlo5o : lo5 % 2 = 1)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hlo5 : lo5 ≤ p5) (hhi5 : p5 ≤ hi5) (hdep : (hi5 - lo5) / 2 < 2 ^ depth)
    (hb2 : b ^ 2 = P5 * p5 ^ (2 * e5) * p6 ^ (2 * e6))
    (hsig : sigma 1 (b ^ 2) = S5 * sigma 1 (p5 ^ (2 * e5)) * sigma 1 (p6 ^ (2 * e6)))
    (hL5 : N0 * P5 ≤ D0 * S5) (hD0 : 0 < D0)
    (hU5 : S5 * V0 ≤ U0 * P5) (hV0 : V0 ≤ P5)
    (hall : allP5ElimOddPow U0 V0 N0 D0 S (hi5 + 1) depth lo5 = true) :
    p5 ∈ S := by
  have hP5pos : 0 < P5 := by
    by_contra h0
    have hP0 : P5 = 0 := by omega
    rw [hP0, zero_mul, zero_mul] at hb2
    have : 0 < b ^ 2 := pow_pos (Nat.pos_of_ne_zero hb0) 2
    omega
  have hup : 3 * V0 * (p5 - 1) * (p6 - 1) ≤ 2 * U0 * p5 * p6 := by
    by_contra hlt
    have hgap : 2 * (U0 * p5 * p6) < 3 * (V0 * (p5 - 1) * (p6 - 1)) := by
      have : 2 * (U0 * p5 * p6) = 2 * U0 * p5 * p6 := by ring
      have : 3 * (V0 * (p5 - 1) * (p6 - 1)) = 3 * V0 * (p5 - 1) * (p6 - 1) := by ring
      omega
    have hU := up_step (up_step hU5 (ub_gen_factor p5 e5 hp5)) (ub_gen_factor p6 e6 hp6)
    rw [← hb2, ← hsig] at hU
    have hMlt : V0 * (p5 - 1) * (p6 - 1) < b ^ 2 := by
      rw [hb2]
      have h5 := sub_one_le_pow hp5 he5
      have h6 := sub_one_lt_pow hp6 he6
      have h05 : V0 * (p5 - 1) ≤ P5 * p5 ^ (2 * e5) := Nat.mul_le_mul hV0 h5
      have hpos : 0 < P5 * p5 ^ (2 * e5) := Nat.mul_pos hP5pos (pow_pos hp5.pos _)
      calc V0 * (p5 - 1) * (p6 - 1) ≤ (P5 * p5 ^ (2 * e5)) * (p6 - 1) :=
            Nat.mul_le_mul_right _ h05
        _ < (P5 * p5 ^ (2 * e5)) * p6 ^ (2 * e6) := Nat.mul_lt_mul_of_pos_left h6 hpos
    exact contradict_of_upper_bound hb0 heq hMlt hU hgap
  have hlo : 2 * N0 * (p5 ^ 2 + p5 + 1) * (p6 ^ 2 + p6 + 1) < 3 * D0 * p5 ^ 2 * p6 ^ 2 := by
    by_contra hge
    have hL := lo_step (lo_step hL5 (lb_q_factor hp5 he5 le_rfl)) (lb_q_factor hp6 he6 le_rfl)
    rw [← hb2, ← hsig] at hL
    have hDpos : 0 < D0 * p5 ^ 2 * p6 ^ 2 :=
      Nat.mul_pos (Nat.mul_pos hD0 (pow_pos hp5.pos 2)) (pow_pos hp6.pos 2)
    have hge' : 3 * (D0 * p5 ^ 2 * p6 ^ 2) ≤ 2 * (N0 * (p5 ^ 2 + p5 + 1) * (p6 ^ 2 + p6 + 1)) := by
      have : 3 * (D0 * p5 ^ 2 * p6 ^ 2) = 3 * D0 * p5 ^ 2 * p6 ^ 2 := by ring
      have : 2 * (N0 * (p5 ^ 2 + p5 + 1) * (p6 ^ 2 + p6 + 1)) =
          2 * N0 * (p5 ^ 2 + p5 + 1) * (p6 ^ 2 + p6 + 1) := by ring
      omega
    exact contradict_of_lower_bound hb0 heq hDpos hL hge'
  have hk_eq : lo5 + 2 * ((p5 - lo5) / 2) = p5 := by omega
  have hk_lt : (p5 - lo5) / 2 < 2 ^ depth := lt_of_le_of_lt (Nat.div_le_div_right (by omega)) hdep
  have hcheck := p5Elim_of_allP5ElimOddPow depth lo5 ((p5 - lo5) / 2) hall hk_lt (by omega)
  rw [hk_eq] at hcheck
  exact mem_of_p5Elim hp5 hp6 h56 hp6o hup hlo hcheck

private lemma hall_71_1_2 :
    allP5ElimOddPow 454186465733 303141139920 1498267328044 1000000000000 [877, 883, 1129] 1736 9 867 = true := by
  decide

private lemma hall_71_1_5 :
    allP5ElimOddPow 87007921 58072320 1498268383269 1000000000000 [877, 883, 887, 929] 1736 9 867 = true := by
  decide

private lemma hall_71_4_2 :
    allP5ElimOddPow 6306911611 4209458400 1498271514201 1000000000000 [877, 881, 907, 919] 1736 9 867 = true := by
  decide

private lemma hall_71_4_5 :
    allP5ElimOddPow 1208207 806400 1498272569428 1000000000000 [877, 887] 1736 9 867 = true := by
  decide

private lemma hall_73_3_2 :
    allP5ElimOddPow 6484571093 4329728640 1497685335987 1000000000000 [653, 659, 797] 1296 9 649 = true := by
  decide

private lemma hall_73_3_5 :
    allP5ElimOddPow 1242241 829440 1497686390802 1000000000000 [653, 659, 661, 853] 1296 9 649 = true := by
  decide

private lemma prime_7 : Nat.Prime 7 := by decide
private lemma prime_11 : Nat.Prime 11 := by decide
private lemma prime_13 : Nat.Prime 13 := by decide
private lemma prime_17 : Nat.Prime 17 := by decide
private lemma prime_71 : Nat.Prime 71 := by decide
private lemma prime_73 : Nat.Prime 73 := by decide

private lemma lb_7_6 {e : ℕ} (h : 6 ≤ e) :
    16148168401 * 7 ^ (2 * e) ≤ 13841287201 * sigma 1 (7 ^ (2 * e)) :=
  lb_ge_factor_d prime_7 h (by decide) (by decide)

private lemma lb_11_6 {e : ℕ} (h : 6 ≤ e) :
    3452271214393 * 11 ^ (2 * e) ≤ 3138428376721 * sigma 1 (11 ^ (2 * e)) :=
  lb_ge_factor_d prime_11 h (by decide) (by decide)

private lemma lb_13_7 {e : ℕ} (h : 7 ≤ e) :
    4265491084507563 * 13 ^ (2 * e) ≤ 3937376385699289 * sigma 1 (13 ^ (2 * e)) :=
  lb_ge_factor_d prime_13 h (by decide) (by decide)

private lemma lb_17_2 {e : ℕ} (h : 2 ≤ e) :
    88741 * 17 ^ (2 * e) ≤ 83521 * sigma 1 (17 ^ (2 * e)) :=
  lb_ge_factor_d prime_17 h (by decide) (by decide)

private lemma ub_17_2 {e : ℕ} (h : e = 2) :
    sigma 1 (17 ^ (2 * e)) * 83521 ≤ 88741 * 17 ^ (2 * e) :=
  ub_eq_factor_d prime_17 h (by decide) (by decide)

private lemma lb_17_5 {e : ℕ} (h : 5 ≤ e) :
    2141993519227 * 17 ^ (2 * e) ≤ 2015993900449 * sigma 1 (17 ^ (2 * e)) :=
  lb_ge_factor_d prime_17 h (by decide) (by decide)

private lemma lb_71_1 {e : ℕ} (h : 1 ≤ e) :
    5113 * 71 ^ (2 * e) ≤ 5041 * sigma 1 (71 ^ (2 * e)) :=
  lb_ge_factor_d prime_71 h (by decide) (by decide)

private lemma ub_71_1 {e : ℕ} (h : e = 1) :
    sigma 1 (71 ^ (2 * e)) * 5041 ≤ 5113 * 71 ^ (2 * e) :=
  ub_eq_factor_d prime_71 h (by decide) (by decide)

private lemma lb_71_4 {e : ℕ} (h : 4 ≤ e) :
    654978581692129 * 71 ^ (2 * e) ≤ 645753531245761 * sigma 1 (71 ^ (2 * e)) :=
  lb_ge_factor_d prime_71 h (by decide) (by decide)

private lemma lb_73_3 {e : ℕ} (h : 3 ≤ e) :
    153436090543 * 73 ^ (2 * e) ≤ 151334226289 * sigma 1 (73 ^ (2 * e)) :=
  lb_ge_factor_d prime_73 h (by decide) (by decide)

private lemma mul_le_mul_5 {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℕ}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) :
    a0 * a1 * a2 * a3 * a4 ≤ b0 * b1 * b2 * b3 * b4 := by
  gcongr

private lemma ge_of_ne {e k : ℕ} (h1 : k ≤ e) (h2 : e ≠ k) : k + 1 ≤ e :=
  Nat.lt_of_le_of_ne h1 (Ne.symm h2)

private lemma extract_primes {b : ℕ} (hodd : Odd b) (hnd3 : ¬ 3 ∣ b) (hnd5 : ¬ 5 ∣ b)
    (hcard : b.primeFactors.card = 7) (h49 : 49 ∣ b) (h11 : 11 ∣ b) (h13 : 13 ∣ b)
    (h17 : 17 ∣ b) (hgt17 : ∀ p : ℕ, p.Prime → 17 < p → p ∣ b → 71 ≤ p)
    (h71_73 : 71 ∣ b ∨ 73 ∣ b) :
    ∃ p4 p5 p6 : ℕ,
      (p4 = 71 ∨ p4 = 73) ∧
      p4.Prime ∧ p5.Prime ∧ p6.Prime ∧ p4 < p5 ∧ p5 < p6 ∧
      p5 % 2 = 1 ∧ p6 % 2 = 1 ∧ p4 ∣ b ∧ p5 ∣ b ∧ p6 ∣ b ∧
      b.primeFactors = ({7, 11, 13, 17, p4, p5, p6} : Finset ℕ) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hodd_mod : b % 2 = 1 := Nat.odd_iff.mp hodd
  have hnd2 : ¬ 2 ∣ b := Nat.dvd_iff_mod_eq_zero.not.mpr (by rw [hodd_mod]; decide)
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, h01, h12, h23, h34, h45, h56,
    hp0, hp1, hp2, hp3, hp4, hp5, hp6, hd0, _hd1, _hd2, _hd3, hd4, hd5, hd6, hpf⟩ :=
    omega7_decompose hcard
  have h7d : 7 ∣ b := dvd_trans (by decide : 7 ∣ 49) h49
  have hmem_pf : ∀ q, q.Prime → q ∣ b →
      q = p0 ∨ q = p1 ∨ q = p2 ∨ q = p3 ∨ q = p4 ∨ q = p5 ∨ q = p6 := by
    intro q hqp hqd
    have hm : q ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hb0⟩
    rw [hpf] at hm
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  have hp0_ge7 : 7 ≤ p0 := by
    have h2 : p0 ≠ 2 := fun h => hnd2 (h ▸ hd0)
    have h3 : p0 ≠ 3 := fun h => hnd3 (h ▸ hd0)
    have h5 : p0 ≠ 5 := fun h => hnd5 (h ▸ hd0)
    have h4 : p0 ≠ 4 := fun h => by rw [h] at hp0; exact absurd hp0 (by decide)
    have h6 : p0 ≠ 6 := fun h => by rw [h] at hp0; exact absurd hp0 (by decide)
    have hge2 : 2 ≤ p0 := hp0.two_le
    clear hodd hnd3 hnd5 h49 h11 h13 h17 hgt17 h71_73 hodd_mod hnd2 h7d hd0 _hd1 _hd2 _hd3 hd4 hd5 hd6 hpf hmem_pf
    omega
  have hm7 := hmem_pf 7 prime_7 h7d
  have hm11 := hmem_pf 11 prime_11 h11
  have hm13 := hmem_pf 13 prime_13 h13
  have hm17 := hmem_pf 17 prime_17 h17
  have hp0_eq : p0 = 7 := by
    clear hodd hnd3 hnd5 h49 h11 h13 h17 hgt17 h71_73 hodd_mod hnd2 h7d hd0 _hd1 _hd2 _hd3 hd4 hd5 hd6 hpf hmem_pf
    rcases hm7 with h | h | h | h | h | h | h <;> omega
  subst hp0_eq
  have hp1_eq : p1 = 11 := by
    clear hodd hnd3 hnd5 h49 h11 h13 h17 hgt17 h71_73 hodd_mod hnd2 h7d hd0 _hd1 _hd2 _hd3 hd4 hd5 hd6 hpf hmem_pf
    have hle : p1 ≤ 11 := by rcases hm11 with h | h | h | h | h | h | h <;> omega
    rcases (by omega : p1 = 8 ∨ p1 = 9 ∨ p1 = 10 ∨ p1 = 11) with rfl | rfl | rfl | rfl
    · exact absurd hp1 (by decide)
    · exact absurd hp1 (by decide)
    · exact absurd hp1 (by decide)
    · rfl
  subst hp1_eq
  have hp2_eq : p2 = 13 := by
    clear hodd hnd3 hnd5 h49 h11 h13 h17 hgt17 h71_73 hodd_mod hnd2 h7d hd0 _hd1 _hd2 _hd3 hd4 hd5 hd6 hpf hmem_pf
    have hle : p2 ≤ 13 := by rcases hm13 with h | h | h | h | h | h | h <;> omega
    rcases (by omega : p2 = 12 ∨ p2 = 13) with rfl | rfl
    · exact absurd hp2 (by decide)
    · rfl
  subst hp2_eq
  have hp3_eq : p3 = 17 := by
    clear hodd hnd3 hnd5 h49 h11 h13 h17 hgt17 h71_73 hodd_mod hnd2 h7d hd0 _hd1 _hd2 _hd3 hd4 hd5 hd6 hpf hmem_pf
    have hle : p3 ≤ 17 := by rcases hm17 with h | h | h | h | h | h | h <;> omega
    rcases (by omega : p3 = 14 ∨ p3 = 15 ∨ p3 = 16 ∨ p3 = 17) with rfl | rfl | rfl | rfl
    · exact absurd hp3 (by decide)
    · exact absurd hp3 (by decide)
    · exact absurd hp3 (by decide)
    · rfl
  subst hp3_eq
  have hp4_ge : 71 ≤ p4 := hgt17 p4 hp4 h34 hd4
  have hp4_cases : p4 = 71 ∨ p4 = 73 := by
    rcases h71_73 with h71 | h73
    · have hm71 := hmem_pf 71 prime_71 h71
      clear hodd hnd3 hnd5 h49 h11 h13 h17 hgt17 h71 hodd_mod hnd2 h7d hd0 _hd1 _hd2 _hd3 hd4 hd5 hd6 hpf hmem_pf
      have hle : p4 ≤ 71 := by rcases hm71 with h | h | h | h | h | h | h <;> omega
      left; omega
    · have hm73 := hmem_pf 73 prime_73 h73
      clear hodd hnd3 hnd5 h49 h11 h13 h17 hgt17 h73 hodd_mod hnd2 h7d hd0 _hd1 _hd2 _hd3 hd4 hd5 hd6 hpf hmem_pf
      have hle : p4 ≤ 73 := by rcases hm73 with h | h | h | h | h | h | h <;> omega
      rcases (by omega : p4 = 71 ∨ p4 = 72 ∨ p4 = 73) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hp4 (by decide)
      · exact Or.inr rfl
  have hp5o : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by
    clear hodd hnd3 hnd5 h49 h11 h13 h17 hgt17 h71_73 hodd_mod hnd2 h7d hd0 _hd1 _hd2 _hd3 hd4 hd5 hd6 hpf hmem_pf
    omega)
  have hp6o : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by
    clear hodd hnd3 hnd5 h49 h11 h13 h17 hgt17 h71_73 hodd_mod hnd2 h7d hd0 _hd1 _hd2 _hd3 hd4 hd5 hd6 hpf hmem_pf
    omega)
  exact ⟨p4, p5, p6, hp4_cases, hp4, hp5, hp6, h45, h56, hp5o, hp6o, hd4, hd5, hd6, hpf⟩

private lemma solve_71_1_2 {b p5 p6 : ℕ}
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hns3 : ¬ 3 ∣ sigma 1 (b ^ 2))
    (hp5 : p5.Prime) (hp6 : p6.Prime) (h56 : p5 < p6)
    (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (hbsq : b ^ 2 = 7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17) *
      71 ^ (2 * b.factorization 71) * p5 ^ (2 * b.factorization p5) *
      p6 ^ (2 * b.factorization p6))
    (hsig : sigma 1 (b ^ 2) = sigma 1 (7 ^ (2 * b.factorization 7)) *
      sigma 1 (11 ^ (2 * b.factorization 11)) * sigma 1 (13 ^ (2 * b.factorization 13)) *
      sigma 1 (17 ^ (2 * b.factorization 17)) * sigma 1 (71 ^ (2 * b.factorization 71)) *
      sigma 1 (p5 ^ (2 * b.factorization p5)) * sigma 1 (p6 ^ (2 * b.factorization p6)))
    (hL4 : 1477169098508168 * (7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17)) ≤
      1000000000000000 * (sigma 1 (7 ^ (2 * b.factorization 7)) * sigma 1 (11 ^ (2 * b.factorization 11)) *
      sigma 1 (13 ^ (2 * b.factorization 13)) * sigma 1 (17 ^ (2 * b.factorization 17))))
    (hU4 : (sigma 1 (7 ^ (2 * b.factorization 7)) * sigma 1 (11 ^ (2 * b.factorization 11)) *
      sigma 1 (13 ^ (2 * b.factorization 13)) * sigma 1 (17 ^ (2 * b.factorization 17))) *
      ((7 - 1) * (11 - 1) * (13 - 1) * 83521) ≤
      (7 * 11 * 13 * 88741) * (7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17)))
    (hM7 : 6 ≤ 7 ^ (2 * b.factorization 7)) (hM11 : 10 ≤ 11 ^ (2 * b.factorization 11))
    (hM13 : 12 ≤ 13 ^ (2 * b.factorization 13)) (hM17 : 83521 ≤ 17 ^ (2 * b.factorization 17))
    (he71_eq1 : b.factorization 71 = 1)
    (he5_1 : 1 ≤ b.factorization p5) (he6_1 : 1 ≤ b.factorization p6) : False := by
  set e7 := b.factorization 7
  set e11 := b.factorization 11
  set e13 := b.factorization 13
  set e17 := b.factorization 17
  set e71 := b.factorization 71
  set e5 := b.factorization p5
  set e6 := b.factorization p6
  have he71_1 : 1 ≤ e71 := le_of_eq he71_eq1.symm
  have hL5_15 := lb_weaken (N0 := 1498267328044487) (D0 := 1000000000000000) (by decide)
    (lo_step hL4 (lb_71_1 he71_1)) (by decide)
  have hL5_12 := lb_weaken (N0 := 1498267328044) (D0 := 1000000000000) (by decide) hL5_15 (by decide)
  have hU5_raw := up_step hU4 (ub_71_1 he71_eq1)
  have hU5 : (sigma 1 (7 ^ (2 * e7)) * sigma 1 (11 ^ (2 * e11)) * sigma 1 (13 ^ (2 * e13)) *
      sigma 1 (17 ^ (2 * e17)) * sigma 1 (71 ^ (2 * e71))) * 303141139920 ≤
      454186465733 * (7 ^ (2 * e7) * 11 ^ (2 * e11) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 71 ^ (2 * e71)) := by
    simpa only [show 7 * 11 * 13 * 88741 * 5113 = 454186465733 by decide,
      show (7 - 1) * (11 - 1) * (13 - 1) * 83521 * 5041 = 303141139920 by decide] using hU5_raw
  have hM71 : 5041 ≤ 71 ^ (2 * e71) := by rw [he71_eq1]; decide
  have hV5 : 303141139920 ≤ 7 ^ (2 * e7) * 11 ^ (2 * e11) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 71 ^ (2 * e71) := by
    rw [show (303141139920 : ℕ) = 6 * 10 * 12 * 83521 * 5041 by decide]
    exact mul_le_mul_5 hM7 hM11 hM13 hM17 hM71
  have hp5_lo := p5_ge_of_lb 867 hb0 heq hp5 hp6 hp5o (by decide) he5_1 hbsq hsig hL5_12 (by decide) (by decide) (by decide)
  have hp5_hi := p5_le_of_ub 1735 hb0 heq hp5 hp6 h56 hp5o hp6o (by decide) he5_1 he6_1 hbsq hsig hU5 hV5 (by decide)
  have hp5_mem := p5_in_list 867 1735 9 hb0 heq hp5 hp6 h56 hp5o hp6o (by decide) he5_1 he6_1
    hp5_lo hp5_hi (by decide) hbsq hsig hL5_12 (by decide) hU5 hV5 hall_71_1_2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5_mem
  rcases hp5_mem with rfl | rfl | rfl
  · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1
      (not_fact_eq_of_bad_dvd hb0 hp5 hns3 (by decide : (877 - 1) * (3 * 256669) = 877 ^ (2 * 1 + 1) - 1))
    have hl5 : 592234714781 * 877 ^ (2 * e5) ≤ 591559418641 * sigma 1 (877 ^ (2 * e5)) :=
      lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
    have hL6 := lb_weaken (N0 := 1499977678875585) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
    exact close_p6_split 67200 67201 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
      (up_step hU5 (ub_gen_factor 877 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
      (by decide) (le_or_gt p6 67200) (by decide) (by decide)
  · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1
      (not_fact_eq_of_bad_dvd hb0 hp5 hns3 (by decide : (883 - 1) * (3 * 260191) = 883 ^ (2 * 1 + 1) - 1))
    have hl5 : 608604182681 * 883 ^ (2 * e5) ≤ 607914936721 * sigma 1 (883 ^ (2 * e5)) :=
      lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
    have hL6 := lb_weaken (N0 := 1499966043835917) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
    exact close_p6_split 44174 44175 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
      (up_step hU5 (ub_gen_factor 883 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
      (by decide) (le_or_gt p6 44174) (by decide) (by decide)
  · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1
      (not_fact_eq_of_bad_dvd hb0 hp5 hns3 (by decide : (1129 - 1) * (3 * 425257) = 1129 ^ (2 * 1 + 1) - 1))
    have hl5 : 1626150024341 * 1129 ^ (2 * e5) ≤ 1624709678881 * sigma 1 (1129 ^ (2 * e5)) :=
      lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
    have hL6 := lb_weaken (N0 := 1499595579221830) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
    exact close_p6_split 3709 3710 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
      (up_step hU5 (ub_gen_factor 1129 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
      (by decide) (le_or_gt p6 3709) (by decide) (by decide)

private lemma solve_71_1_5 {b p5 p6 : ℕ}
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hns3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (hns5503 : ¬ 5503 ∣ sigma 1 (b ^ 2))
    (hp5 : p5.Prime) (hp6 : p6.Prime) (h56 : p5 < p6)
    (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (hbsq : b ^ 2 = 7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17) *
      71 ^ (2 * b.factorization 71) * p5 ^ (2 * b.factorization p5) *
      p6 ^ (2 * b.factorization p6))
    (hsig : sigma 1 (b ^ 2) = sigma 1 (7 ^ (2 * b.factorization 7)) *
      sigma 1 (11 ^ (2 * b.factorization 11)) * sigma 1 (13 ^ (2 * b.factorization 13)) *
      sigma 1 (17 ^ (2 * b.factorization 17)) * sigma 1 (71 ^ (2 * b.factorization 71)) *
      sigma 1 (p5 ^ (2 * b.factorization p5)) * sigma 1 (p6 ^ (2 * b.factorization p6)))
    (hL4 : 1477170138873555 * (7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17)) ≤
      1000000000000000 * (sigma 1 (7 ^ (2 * b.factorization 7)) * sigma 1 (11 ^ (2 * b.factorization 11)) *
      sigma 1 (13 ^ (2 * b.factorization 13)) * sigma 1 (17 ^ (2 * b.factorization 17))))
    (hU4 : (sigma 1 (7 ^ (2 * b.factorization 7)) * sigma 1 (11 ^ (2 * b.factorization 11)) *
      sigma 1 (13 ^ (2 * b.factorization 13)) * sigma 1 (17 ^ (2 * b.factorization 17))) *
      ((7 - 1) * (11 - 1) * (13 - 1) * (17 - 1)) ≤
      (7 * 11 * 13 * 17) * (7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17)))
    (hM7 : 6 ≤ 7 ^ (2 * b.factorization 7)) (hM11 : 10 ≤ 11 ^ (2 * b.factorization 11))
    (hM13 : 12 ≤ 13 ^ (2 * b.factorization 13)) (hM17 : 16 ≤ 17 ^ (2 * b.factorization 17))
    (he71_eq1 : b.factorization 71 = 1)
    (he5_1 : 1 ≤ b.factorization p5) (he6_1 : 1 ≤ b.factorization p6) : False := by
  set e7 := b.factorization 7
  set e11 := b.factorization 11
  set e13 := b.factorization 13
  set e17 := b.factorization 17
  set e71 := b.factorization 71
  set e5 := b.factorization p5
  set e6 := b.factorization p6
  have he71_1 : 1 ≤ e71 := le_of_eq he71_eq1.symm
  have hL5_15 := lb_weaken (N0 := 1498268383269289) (D0 := 1000000000000000) (by decide)
    (lo_step hL4 (lb_71_1 he71_1)) (by decide)
  have hL5_12 := lb_weaken (N0 := 1498268383269) (D0 := 1000000000000) (by decide) hL5_15 (by decide)
  have hU5_raw := up_step hU4 (ub_71_1 he71_eq1)
  have hU5 : (sigma 1 (7 ^ (2 * e7)) * sigma 1 (11 ^ (2 * e11)) * sigma 1 (13 ^ (2 * e13)) *
      sigma 1 (17 ^ (2 * e17)) * sigma 1 (71 ^ (2 * e71))) * 58072320 ≤
      87007921 * (7 ^ (2 * e7) * 11 ^ (2 * e11) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 71 ^ (2 * e71)) := by
    simpa only [show 7 * 11 * 13 * 17 * 5113 = 87007921 by decide,
      show (7 - 1) * (11 - 1) * (13 - 1) * (17 - 1) * 5041 = 58072320 by decide] using hU5_raw
  have hM71 : 5041 ≤ 71 ^ (2 * e71) := by rw [he71_eq1]; decide
  have hV5 : 58072320 ≤ 7 ^ (2 * e7) * 11 ^ (2 * e11) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 71 ^ (2 * e71) := by
    rw [show (58072320 : ℕ) = 6 * 10 * 12 * 16 * 5041 by decide]
    exact mul_le_mul_5 hM7 hM11 hM13 hM17 hM71
  have hp5_lo := p5_ge_of_lb 867 hb0 heq hp5 hp6 hp5o (by decide) he5_1 hbsq hsig hL5_12 (by decide) (by decide) (by decide)
  have hp5_hi := p5_le_of_ub 1735 hb0 heq hp5 hp6 h56 hp5o hp6o (by decide) he5_1 he6_1 hbsq hsig hU5 hV5 (by decide)
  have hp5_mem := p5_in_list 867 1735 9 hb0 heq hp5 hp6 h56 hp5o hp6o (by decide) he5_1 he6_1
    hp5_lo hp5_hi (by decide) hbsq hsig hL5_12 (by decide) hU5 hV5 hall_71_1_5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5_mem
  rcases hp5_mem with rfl | rfl | rfl | rfl
  · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1
      (not_fact_eq_of_bad_dvd hb0 hp5 hns3 (by decide : (877 - 1) * (3 * 256669) = 877 ^ (2 * 1 + 1) - 1))
    have hl5 : 592234714781 * 877 ^ (2 * e5) ≤ 591559418641 * sigma 1 (877 ^ (2 * e5)) :=
      lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
    have hL6 := lb_weaken (N0 := 1499978735304981) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
    exact close_p6_split 70539 70540 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
      (up_step hU5 (ub_gen_factor 877 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
      (by decide) (le_or_gt p6 70539) (by decide) (by decide)
  · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1
      (not_fact_eq_of_bad_dvd hb0 hp5 hns3 (by decide : (883 - 1) * (3 * 260191) = 883 ^ (2 * 1 + 1) - 1))
    have hl5 : 608604182681 * 883 ^ (2 * e5) ≤ 607914936721 * sigma 1 (883 ^ (2 * e5)) :=
      lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
    have hL6 := lb_weaken (N0 := 1499967100257119) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
    exact close_p6_split 45593 45594 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
      (up_step hU5 (ub_gen_factor 883 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
      (by decide) (le_or_gt p6 45593) (by decide) (by decide)
  · by_cases he5_eq1 : e5 = 1
    · have hl5 : 787657 * 887 ^ (2 * e5) ≤ 786769 * sigma 1 (887 ^ (2 * e5)) :=
        lb_ge_factor_d hp5 he5_1 (by decide) (by decide)
      have hu5 : sigma 1 (887 ^ (2 * e5)) * 786769 ≤ 787657 * 887 ^ (2 * e5) :=
        ub_eq_factor_d hp5 he5_eq1 (by decide) (by decide)
      have hm5 : 786769 ≤ 887 ^ (2 * e5) := by rw [he5_eq1]; decide
      have hL6 := lb_weaken (N0 := 1499959428956578) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
      exact close_p6_split 36972 36973 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
        (up_step hU5 hu5) (Nat.mul_le_mul hV5 hm5)
        (by decide) (le_or_gt p6 36972) (by decide) (by decide)
    · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1 he5_eq1
      have hl5 : 619704111121 * 887 ^ (2 * e5) ≤ 619005459361 * sigma 1 (887 ^ (2 * e5)) :=
        lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
      have hL6 := lb_weaken (N0 := 1499959431105933) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
      exact close_p6_split 36974 36975 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
        (up_step hU5 (ub_gen_factor 887 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
        (by decide) (le_or_gt p6 36974) (by decide) (by decide)
  · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1
      (not_fact_eq_of_bad_dvd hb0 hp5 hns5503 (by decide : (929 - 1) * (5503 * 157) = 929 ^ (2 * 1 + 1) - 1))
    have hl5 : 745642396741 * 929 ^ (2 * e5) ≤ 744839767681 * sigma 1 (929 ^ (2 * e5)) :=
      lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
    have hL6 := lb_weaken (N0 := 1499882896613327) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
    exact close_p6_split 12809 12810 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
      (up_step hU5 (ub_gen_factor 929 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
      (by decide) (le_or_gt p6 12809) (by decide) (by decide)

private lemma solve_71_4_2 {b p5 p6 : ℕ}
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hns3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (hns19 : ¬ 19 ∣ sigma 1 (b ^ 2))
    (hp5 : p5.Prime) (hp6 : p6.Prime) (h56 : p5 < p6)
    (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (hbsq : b ^ 2 = 7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17) *
      71 ^ (2 * b.factorization 71) * p5 ^ (2 * b.factorization p5) *
      p6 ^ (2 * b.factorization p6))
    (hsig : sigma 1 (b ^ 2) = sigma 1 (7 ^ (2 * b.factorization 7)) *
      sigma 1 (11 ^ (2 * b.factorization 11)) * sigma 1 (13 ^ (2 * b.factorization 13)) *
      sigma 1 (17 ^ (2 * b.factorization 17)) * sigma 1 (71 ^ (2 * b.factorization 71)) *
      sigma 1 (p5 ^ (2 * b.factorization p5)) * sigma 1 (p6 ^ (2 * b.factorization p6)))
    (hL4 : 1477169098508168 * (7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17)) ≤
      1000000000000000 * (sigma 1 (7 ^ (2 * b.factorization 7)) * sigma 1 (11 ^ (2 * b.factorization 11)) *
      sigma 1 (13 ^ (2 * b.factorization 13)) * sigma 1 (17 ^ (2 * b.factorization 17))))
    (hU4 : (sigma 1 (7 ^ (2 * b.factorization 7)) * sigma 1 (11 ^ (2 * b.factorization 11)) *
      sigma 1 (13 ^ (2 * b.factorization 13)) * sigma 1 (17 ^ (2 * b.factorization 17))) *
      ((7 - 1) * (11 - 1) * (13 - 1) * 83521) ≤
      (7 * 11 * 13 * 88741) * (7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17)))
    (hM7 : 6 ≤ 7 ^ (2 * b.factorization 7)) (hM11 : 10 ≤ 11 ^ (2 * b.factorization 11))
    (hM13 : 12 ≤ 13 ^ (2 * b.factorization 13)) (hM17 : 83521 ≤ 17 ^ (2 * b.factorization 17))
    (he71_4 : 4 ≤ b.factorization 71)
    (he5_1 : 1 ≤ b.factorization p5) (he6_1 : 1 ≤ b.factorization p6) : False := by
  set e7 := b.factorization 7
  set e11 := b.factorization 11
  set e13 := b.factorization 13
  set e17 := b.factorization 17
  set e71 := b.factorization 71
  set e5 := b.factorization p5
  set e6 := b.factorization p6
  have hL5_15 := lb_weaken (N0 := 1498271514201141) (D0 := 1000000000000000) (by decide)
    (lo_step hL4 (lb_71_4 he71_4)) (by decide)
  have hL5_12 := lb_weaken (N0 := 1498271514201) (D0 := 1000000000000) (by decide) hL5_15 (by decide)
  have hU5_raw := up_step hU4 (ub_gen_factor 71 e71 prime_71)
  have hU5 : (sigma 1 (7 ^ (2 * e7)) * sigma 1 (11 ^ (2 * e11)) * sigma 1 (13 ^ (2 * e13)) *
      sigma 1 (17 ^ (2 * e17)) * sigma 1 (71 ^ (2 * e71))) * 4209458400 ≤
      6306911611 * (7 ^ (2 * e7) * 11 ^ (2 * e11) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 71 ^ (2 * e71)) := by
    simpa only [show 7 * 11 * 13 * 88741 * 71 = 6306911611 by decide,
      show (7 - 1) * (11 - 1) * (13 - 1) * 83521 * (71 - 1) = 4209458400 by decide] using hU5_raw
  have hM71 : 70 ≤ 71 ^ (2 * e71) := sub_one_le_pow prime_71 (le_trans (by decide : 1 ≤ 4) he71_4)
  have hV5 : 4209458400 ≤ 7 ^ (2 * e7) * 11 ^ (2 * e11) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 71 ^ (2 * e71) := by
    rw [show (4209458400 : ℕ) = 6 * 10 * 12 * 83521 * 70 by decide]
    exact mul_le_mul_5 hM7 hM11 hM13 hM17 hM71
  have hp5_lo := p5_ge_of_lb 867 hb0 heq hp5 hp6 hp5o (by decide) he5_1 hbsq hsig hL5_12 (by decide) (by decide) (by decide)
  have hp5_hi := p5_le_of_ub 1735 hb0 heq hp5 hp6 h56 hp5o hp6o (by decide) he5_1 he6_1 hbsq hsig hU5 hV5 (by decide)
  have hp5_mem := p5_in_list 867 1735 9 hb0 heq hp5 hp6 h56 hp5o hp6o (by decide) he5_1 he6_1
    hp5_lo hp5_hi (by decide) hbsq hsig hL5_12 (by decide) hU5 hV5 hall_71_4_2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5_mem
  rcases hp5_mem with rfl | rfl | rfl | rfl
  · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1
      (not_fact_eq_of_bad_dvd hb0 hp5 hns3 (by decide : (877 - 1) * (3 * 256669) = 877 ^ (2 * 1 + 1) - 1))
    have hl5 : 592234714781 * 877 ^ (2 * e5) ≤ 591559418641 * sigma 1 (877 ^ (2 * e5)) :=
      lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
    have hL6 := lb_weaken (N0 := 1499981869810956) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
    have hsp : p6 ≤ 82734 ∨ 82736 ≤ p6 := by
      have hne : p6 ≠ 82735 := fun h =>
        not_prime_of_hasSmallDiv (by decide : hasSmallDiv 82735 [5] = true) (by decide) (h ▸ hp6)
      omega
    exact close_p6_split 82734 82736 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
      (up_step hU5 (ub_gen_factor 877 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
      (by decide) hsp (by decide) (by decide)
  · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1
      (not_fact_eq_of_bad_dvd hb0 hp5 hns19 (by decide : (881 - 1) * (19 * 40897) = 881 ^ (2 * 1 + 1) - 1))
    have hl5 : 603110472805 * 881 ^ (2 * e5) ≤ 602425897921 * sigma 1 (881 ^ (2 * e5)) :=
      lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
    have hL6 := lb_weaken (N0 := 1499974095467275) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
    exact close_p6_split 57904 57905 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
      (up_step hU5 (ub_gen_factor 881 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
      (by decide) (le_or_gt p6 57904) (by decide) (by decide)
  · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1
      (not_fact_eq_of_bad_dvd hb0 hp5 hns3 (by decide : (907 - 1) * (3 * 274519) = 907 ^ (2 * 1 + 1) - 1))
    have hl5 : 677498343401 * 907 ^ (2 * e5) ≤ 676751377201 * sigma 1 (907 ^ (2 * e5)) :=
      lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
    have hL6 := lb_weaken (N0 := 1499925235519241) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
    exact close_p6_split 20063 20064 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
      (up_step hU5 (ub_gen_factor 907 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
      (by decide) (le_or_gt p6 20063) (by decide) (by decide)
  · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1
      (not_fact_eq_of_bad_dvd hb0 hp5 hns3 (by decide : (919 - 1) * (3 * 281827) = 919 ^ (2 * 1 + 1) - 1))
    have hl5 : 714060279761 * 919 ^ (2 * e5) ≤ 713283282721 * sigma 1 (919 ^ (2 * e5)) :=
      lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
    have hL6 := lb_weaken (N0 := 1499903618247109) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
    exact close_p6_split 15563 15564 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
      (up_step hU5 (ub_gen_factor 919 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
      (by decide) (le_or_gt p6 15563) (by decide) (by decide)

private lemma solve_71_4_5 {b p5 p6 : ℕ}
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hns3 : ¬ 3 ∣ sigma 1 (b ^ 2))
    (hp5 : p5.Prime) (hp6 : p6.Prime) (h56 : p5 < p6)
    (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (hbsq : b ^ 2 = 7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17) *
      71 ^ (2 * b.factorization 71) * p5 ^ (2 * b.factorization p5) *
      p6 ^ (2 * b.factorization p6))
    (hsig : sigma 1 (b ^ 2) = sigma 1 (7 ^ (2 * b.factorization 7)) *
      sigma 1 (11 ^ (2 * b.factorization 11)) * sigma 1 (13 ^ (2 * b.factorization 13)) *
      sigma 1 (17 ^ (2 * b.factorization 17)) * sigma 1 (71 ^ (2 * b.factorization 71)) *
      sigma 1 (p5 ^ (2 * b.factorization p5)) * sigma 1 (p6 ^ (2 * b.factorization p6)))
    (hL4 : 1477170138873555 * (7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17)) ≤
      1000000000000000 * (sigma 1 (7 ^ (2 * b.factorization 7)) * sigma 1 (11 ^ (2 * b.factorization 11)) *
      sigma 1 (13 ^ (2 * b.factorization 13)) * sigma 1 (17 ^ (2 * b.factorization 17))))
    (hU4 : (sigma 1 (7 ^ (2 * b.factorization 7)) * sigma 1 (11 ^ (2 * b.factorization 11)) *
      sigma 1 (13 ^ (2 * b.factorization 13)) * sigma 1 (17 ^ (2 * b.factorization 17))) *
      ((7 - 1) * (11 - 1) * (13 - 1) * (17 - 1)) ≤
      (7 * 11 * 13 * 17) * (7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17)))
    (hM7 : 6 ≤ 7 ^ (2 * b.factorization 7)) (hM11 : 10 ≤ 11 ^ (2 * b.factorization 11))
    (hM13 : 12 ≤ 13 ^ (2 * b.factorization 13)) (hM17 : 16 ≤ 17 ^ (2 * b.factorization 17))
    (he71_4 : 4 ≤ b.factorization 71)
    (he5_1 : 1 ≤ b.factorization p5) (he6_1 : 1 ≤ b.factorization p6) : False := by
  set e7 := b.factorization 7
  set e11 := b.factorization 11
  set e13 := b.factorization 13
  set e17 := b.factorization 17
  set e71 := b.factorization 71
  set e5 := b.factorization p5
  set e6 := b.factorization p6
  have hL5_15 := lb_weaken (N0 := 1498272569428891) (D0 := 1000000000000000) (by decide)
    (lo_step hL4 (lb_71_4 he71_4)) (by decide)
  have hL5_12 := lb_weaken (N0 := 1498272569428) (D0 := 1000000000000) (by decide) hL5_15 (by decide)
  have hU5_raw := up_step hU4 (ub_gen_factor 71 e71 prime_71)
  have hU5 : (sigma 1 (7 ^ (2 * e7)) * sigma 1 (11 ^ (2 * e11)) * sigma 1 (13 ^ (2 * e13)) *
      sigma 1 (17 ^ (2 * e17)) * sigma 1 (71 ^ (2 * e71))) * 806400 ≤
      1208207 * (7 ^ (2 * e7) * 11 ^ (2 * e11) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 71 ^ (2 * e71)) := by
    simpa only [show 7 * 11 * 13 * 17 * 71 = 1208207 by decide,
      show (7 - 1) * (11 - 1) * (13 - 1) * (17 - 1) * (71 - 1) = 806400 by decide] using hU5_raw
  have hM71 : 70 ≤ 71 ^ (2 * e71) := sub_one_le_pow prime_71 (le_trans (by decide : 1 ≤ 4) he71_4)
  have hV5 : 806400 ≤ 7 ^ (2 * e7) * 11 ^ (2 * e11) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 71 ^ (2 * e71) := by
    rw [show (806400 : ℕ) = 6 * 10 * 12 * 16 * 70 by decide]
    exact mul_le_mul_5 hM7 hM11 hM13 hM17 hM71
  have hp5_lo := p5_ge_of_lb 867 hb0 heq hp5 hp6 hp5o (by decide) he5_1 hbsq hsig hL5_12 (by decide) (by decide) (by decide)
  have hp5_hi := p5_le_of_ub 1735 hb0 heq hp5 hp6 h56 hp5o hp6o (by decide) he5_1 he6_1 hbsq hsig hU5 hV5 (by decide)
  have hp5_mem := p5_in_list 867 1735 9 hb0 heq hp5 hp6 h56 hp5o hp6o (by decide) he5_1 he6_1
    hp5_lo hp5_hi (by decide) hbsq hsig hL5_12 (by decide) hU5 hV5 hall_71_4_5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5_mem
  rcases hp5_mem with rfl | rfl
  · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1
      (not_fact_eq_of_bad_dvd hb0 hp5 hns3 (by decide : (877 - 1) * (3 * 256669) = 877 ^ (2 * 1 + 1) - 1))
    have hl5 : 592234714781 * 877 ^ (2 * e5) ≤ 591559418641 * sigma 1 (877 ^ (2 * e5)) :=
      lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
    have hL6 := lb_weaken (N0 := 1499982926243304) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
    exact close_p6_split 87854 87855 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
      (up_step hU5 (ub_gen_factor 877 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
      (by decide) (le_or_gt p6 87854) (by decide) (by decide)
  · by_cases he5_eq1 : e5 = 1
    · have hl5 : 787657 * 887 ^ (2 * e5) ≤ 786769 * sigma 1 (887 ^ (2 * e5)) :=
        lb_ge_factor_d hp5 he5_1 (by decide) (by decide)
      have hu5 : sigma 1 (887 ^ (2 * e5)) * 786769 ≤ 787657 * 887 ^ (2 * e5) :=
        ub_eq_factor_d hp5 he5_eq1 (by decide) (by decide)
      have hm5 : 786769 ≤ 887 ^ (2 * e5) := by rw [he5_eq1]; decide
      have hL6 := lb_weaken (N0 := 1499963619840959) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
      exact close_p6_split 41231 41232 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
        (up_step hU5 hu5) (Nat.mul_le_mul hV5 hm5)
        (by decide) (le_or_gt p6 41231) (by decide) (by decide)
    · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1 he5_eq1
      have hl5 : 619704111121 * 887 ^ (2 * e5) ≤ 619005459361 * sigma 1 (887 ^ (2 * e5)) :=
        lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
      have hL6 := lb_weaken (N0 := 1499963621990320) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
      exact close_p6_split 41233 41234 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
        (up_step hU5 (ub_gen_factor 887 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
        (by decide) (le_or_gt p6 41233) (by decide) (by decide)

private lemma solve_73_3_2 {b p5 p6 : ℕ}
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hns7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (hns4051 : ¬ 4051 ∣ sigma 1 (b ^ 2))
    (hp5 : p5.Prime) (hp6 : p6.Prime) (h56 : p5 < p6)
    (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (hbsq : b ^ 2 = 7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17) *
      73 ^ (2 * b.factorization 73) * p5 ^ (2 * b.factorization p5) *
      p6 ^ (2 * b.factorization p6))
    (hsig : sigma 1 (b ^ 2) = sigma 1 (7 ^ (2 * b.factorization 7)) *
      sigma 1 (11 ^ (2 * b.factorization 11)) * sigma 1 (13 ^ (2 * b.factorization 13)) *
      sigma 1 (17 ^ (2 * b.factorization 17)) * sigma 1 (73 ^ (2 * b.factorization 73)) *
      sigma 1 (p5 ^ (2 * b.factorization p5)) * sigma 1 (p6 ^ (2 * b.factorization p6)))
    (hL4 : 1477169098508168 * (7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17)) ≤
      1000000000000000 * (sigma 1 (7 ^ (2 * b.factorization 7)) * sigma 1 (11 ^ (2 * b.factorization 11)) *
      sigma 1 (13 ^ (2 * b.factorization 13)) * sigma 1 (17 ^ (2 * b.factorization 17))))
    (hU4 : (sigma 1 (7 ^ (2 * b.factorization 7)) * sigma 1 (11 ^ (2 * b.factorization 11)) *
      sigma 1 (13 ^ (2 * b.factorization 13)) * sigma 1 (17 ^ (2 * b.factorization 17))) *
      ((7 - 1) * (11 - 1) * (13 - 1) * 83521) ≤
      (7 * 11 * 13 * 88741) * (7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17)))
    (hM7 : 6 ≤ 7 ^ (2 * b.factorization 7)) (hM11 : 10 ≤ 11 ^ (2 * b.factorization 11))
    (hM13 : 12 ≤ 13 ^ (2 * b.factorization 13)) (hM17 : 83521 ≤ 17 ^ (2 * b.factorization 17))
    (he73_3 : 3 ≤ b.factorization 73)
    (he5_1 : 1 ≤ b.factorization p5) (he6_1 : 1 ≤ b.factorization p6) : False := by
  set e7 := b.factorization 7
  set e11 := b.factorization 11
  set e13 := b.factorization 13
  set e17 := b.factorization 17
  set e73 := b.factorization 73
  set e5 := b.factorization p5
  set e6 := b.factorization p6
  have hL5_15 := lb_weaken (N0 := 1497685335987312) (D0 := 1000000000000000) (by decide)
    (lo_step hL4 (lb_73_3 he73_3)) (by decide)
  have hL5_12 := lb_weaken (N0 := 1497685335987) (D0 := 1000000000000) (by decide) hL5_15 (by decide)
  have hU5_raw := up_step hU4 (ub_gen_factor 73 e73 prime_73)
  have hU5 : (sigma 1 (7 ^ (2 * e7)) * sigma 1 (11 ^ (2 * e11)) * sigma 1 (13 ^ (2 * e13)) *
      sigma 1 (17 ^ (2 * e17)) * sigma 1 (73 ^ (2 * e73))) * 4329728640 ≤
      6484571093 * (7 ^ (2 * e7) * 11 ^ (2 * e11) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 73 ^ (2 * e73)) := by
    simpa only [show 7 * 11 * 13 * 88741 * 73 = 6484571093 by decide,
      show (7 - 1) * (11 - 1) * (13 - 1) * 83521 * (73 - 1) = 4329728640 by decide] using hU5_raw
  have hM73 : 72 ≤ 73 ^ (2 * e73) := sub_one_le_pow prime_73 (le_trans (by decide : 1 ≤ 3) he73_3)
  have hV5 : 4329728640 ≤ 7 ^ (2 * e7) * 11 ^ (2 * e11) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 73 ^ (2 * e73) := by
    rw [show (4329728640 : ℕ) = 6 * 10 * 12 * 83521 * 72 by decide]
    exact mul_le_mul_5 hM7 hM11 hM13 hM17 hM73
  have hp5_lo := p5_ge_of_lb 649 hb0 heq hp5 hp6 hp5o (by decide) he5_1 hbsq hsig hL5_12 (by decide) (by decide) (by decide)
  have hp5_hi := p5_le_of_ub 1295 hb0 heq hp5 hp6 h56 hp5o hp6o (by decide) he5_1 he6_1 hbsq hsig hU5 hV5 (by decide)
  have hp5_mem := p5_in_list 649 1295 9 hb0 heq hp5 hp6 h56 hp5o hp6o (by decide) he5_1 he6_1
    hp5_lo hp5_hi (by decide) hbsq hsig hL5_12 (by decide) hU5 hV5 hall_73_3_2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5_mem
  rcases hp5_mem with rfl | rfl | rfl
  · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1
      (not_fact_eq_of_bad_dvd hb0 hp5 hns7 (by decide : (653 - 1) * (7 * 61009) = 653 ^ (2 * 1 + 1) - 1))
    have hl5 : 182103507421 * 653 ^ (2 * e5) ≤ 181824635281 * sigma 1 (653 ^ (2 * e5)) :=
      lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
    have hL6 := lb_weaken (N0 := 1499982399386052) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
    exact close_p6_split 85224 85225 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
      (up_step hU5 (ub_gen_factor 653 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
      (by decide) (le_or_gt p6 85224) (by decide) (by decide)
  · by_cases he5_eq1 : e5 = 1
    · have hl5 : 434941 * 659 ^ (2 * e5) ≤ 434281 * sigma 1 (659 ^ (2 * e5)) :=
        lb_ge_factor_d hp5 he5_1 (by decide) (by decide)
      have hu5 : sigma 1 (659 ^ (2 * e5)) * 434281 ≤ 434941 * 659 ^ (2 * e5) :=
        ub_eq_factor_d hp5 he5_eq1 (by decide) (by decide)
      have hm5 : 434281 ≤ 659 ^ (2 * e5) := by rw [he5_eq1]; decide
      have hL6 := lb_weaken (N0 := 1499961448278090) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
      exact close_p6_split 38908 38909 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
        (up_step hU5 hu5) (Nat.mul_le_mul hV5 hm5)
        (by decide) (le_or_gt p6 38908) (by decide) (by decide)
    · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1 he5_eq1
      have hl5 : 188886613081 * 659 ^ (2 * e5) ≤ 188599986961 * sigma 1 (659 ^ (2 * e5)) :=
        lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
      have hL6 := lb_weaken (N0 := 1499961453519195) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
      exact close_p6_split 38914 38915 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
        (up_step hU5 (ub_gen_factor 659 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
        (by decide) (le_or_gt p6 38914) (by decide) (by decide)
  · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1
      (not_fact_eq_of_bad_dvd hb0 hp5 hns4051 (by decide : (797 - 1) * (4051 * 157) = 797 ^ (2 * 1 + 1) - 1))
    have hl5 : 403997371261 * 797 ^ (2 * e5) ≤ 403490473681 * sigma 1 (797 ^ (2 * e5)) :=
      lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
    have hL6 := lb_weaken (N0 := 1499566850228497) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
    exact close_p6_split 3463 3464 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
      (up_step hU5 (ub_gen_factor 797 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
      (by decide) (le_or_gt p6 3463) (by decide) (by decide)

private lemma solve_73_3_5 {b p5 p6 : ℕ}
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hns3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (hns7 : ¬ 7 ∣ sigma 1 (b ^ 2))
    (hp5 : p5.Prime) (hp6 : p6.Prime) (h56 : p5 < p6)
    (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (hbsq : b ^ 2 = 7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17) *
      73 ^ (2 * b.factorization 73) * p5 ^ (2 * b.factorization p5) *
      p6 ^ (2 * b.factorization p6))
    (hsig : sigma 1 (b ^ 2) = sigma 1 (7 ^ (2 * b.factorization 7)) *
      sigma 1 (11 ^ (2 * b.factorization 11)) * sigma 1 (13 ^ (2 * b.factorization 13)) *
      sigma 1 (17 ^ (2 * b.factorization 17)) * sigma 1 (73 ^ (2 * b.factorization 73)) *
      sigma 1 (p5 ^ (2 * b.factorization p5)) * sigma 1 (p6 ^ (2 * b.factorization p6)))
    (hL4 : 1477170138873555 * (7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17)) ≤
      1000000000000000 * (sigma 1 (7 ^ (2 * b.factorization 7)) * sigma 1 (11 ^ (2 * b.factorization 11)) *
      sigma 1 (13 ^ (2 * b.factorization 13)) * sigma 1 (17 ^ (2 * b.factorization 17))))
    (hU4 : (sigma 1 (7 ^ (2 * b.factorization 7)) * sigma 1 (11 ^ (2 * b.factorization 11)) *
      sigma 1 (13 ^ (2 * b.factorization 13)) * sigma 1 (17 ^ (2 * b.factorization 17))) *
      ((7 - 1) * (11 - 1) * (13 - 1) * (17 - 1)) ≤
      (7 * 11 * 13 * 17) * (7 ^ (2 * b.factorization 7) * 11 ^ (2 * b.factorization 11) *
      13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17)))
    (hM7 : 6 ≤ 7 ^ (2 * b.factorization 7)) (hM11 : 10 ≤ 11 ^ (2 * b.factorization 11))
    (hM13 : 12 ≤ 13 ^ (2 * b.factorization 13)) (hM17 : 16 ≤ 17 ^ (2 * b.factorization 17))
    (he73_3 : 3 ≤ b.factorization 73)
    (he5_1 : 1 ≤ b.factorization p5) (he6_1 : 1 ≤ b.factorization p6) : False := by
  set e7 := b.factorization 7
  set e11 := b.factorization 11
  set e13 := b.factorization 13
  set e17 := b.factorization 17
  set e73 := b.factorization 73
  set e5 := b.factorization p5
  set e6 := b.factorization p6
  have hL5_15 := lb_weaken (N0 := 1497686390802218) (D0 := 1000000000000000) (by decide)
    (lo_step hL4 (lb_73_3 he73_3)) (by decide)
  have hL5_12 := lb_weaken (N0 := 1497686390802) (D0 := 1000000000000) (by decide) hL5_15 (by decide)
  have hU5_raw := up_step hU4 (ub_gen_factor 73 e73 prime_73)
  have hU5 : (sigma 1 (7 ^ (2 * e7)) * sigma 1 (11 ^ (2 * e11)) * sigma 1 (13 ^ (2 * e13)) *
      sigma 1 (17 ^ (2 * e17)) * sigma 1 (73 ^ (2 * e73))) * 829440 ≤
      1242241 * (7 ^ (2 * e7) * 11 ^ (2 * e11) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 73 ^ (2 * e73)) := by
    simpa only [show 7 * 11 * 13 * 17 * 73 = 1242241 by decide,
      show (7 - 1) * (11 - 1) * (13 - 1) * (17 - 1) * (73 - 1) = 829440 by decide] using hU5_raw
  have hM73 : 72 ≤ 73 ^ (2 * e73) := sub_one_le_pow prime_73 (le_trans (by decide : 1 ≤ 3) he73_3)
  have hV5 : 829440 ≤ 7 ^ (2 * e7) * 11 ^ (2 * e11) * 13 ^ (2 * e13) * 17 ^ (2 * e17) * 73 ^ (2 * e73) := by
    rw [show (829440 : ℕ) = 6 * 10 * 12 * 16 * 72 by decide]
    exact mul_le_mul_5 hM7 hM11 hM13 hM17 hM73
  have hp5_lo := p5_ge_of_lb 649 hb0 heq hp5 hp6 hp5o (by decide) he5_1 hbsq hsig hL5_12 (by decide) (by decide) (by decide)
  have hp5_hi := p5_le_of_ub 1295 hb0 heq hp5 hp6 h56 hp5o hp6o (by decide) he5_1 he6_1 hbsq hsig hU5 hV5 (by decide)
  have hp5_mem := p5_in_list 649 1295 9 hb0 heq hp5 hp6 h56 hp5o hp6o (by decide) he5_1 he6_1
    hp5_lo hp5_hi (by decide) hbsq hsig hL5_12 (by decide) hU5 hV5 hall_73_3_5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5_mem
  rcases hp5_mem with rfl | rfl | rfl | rfl
  · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1
      (not_fact_eq_of_bad_dvd hb0 hp5 hns7 (by decide : (653 - 1) * (7 * 61009) = 653 ^ (2 * 1 + 1) - 1))
    have hl5 : 182103507421 * 653 ^ (2 * e5) ≤ 181824635281 * sigma 1 (653 ^ (2 * e5)) :=
      lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
    have hL6 := lb_weaken (N0 := 1499983455818773) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
    exact close_p6_split 90666 90667 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
      (up_step hU5 (ub_gen_factor 653 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
      (by decide) (le_or_gt p6 90666) (by decide) (by decide)
  · by_cases he5_eq1 : e5 = 1
    · have hl5 : 434941 * 659 ^ (2 * e5) ≤ 434281 * sigma 1 (659 ^ (2 * e5)) :=
        lb_ge_factor_d hp5 he5_1 (by decide) (by decide)
      have hu5 : sigma 1 (659 ^ (2 * e5)) * 434281 ≤ 434941 * 659 ^ (2 * e5) :=
        ub_eq_factor_d hp5 he5_eq1 (by decide) (by decide)
      have hm5 : 434281 ≤ 659 ^ (2 * e5) := by rw [he5_eq1]; decide
      have hL6 := lb_weaken (N0 := 1499962504696055) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
      exact close_p6_split 40005 40006 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
        (up_step hU5 hu5) (Nat.mul_le_mul hV5 hm5)
        (by decide) (le_or_gt p6 40005) (by decide) (by decide)
    · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1 he5_eq1
      have hl5 : 188886613081 * 659 ^ (2 * e5) ≤ 188599986961 * sigma 1 (659 ^ (2 * e5)) :=
        lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
      have hL6 := lb_weaken (N0 := 1499962509937163) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
      exact close_p6_split 40010 40011 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
        (up_step hU5 (ub_gen_factor 659 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
        (by decide) (le_or_gt p6 40010) (by decide) (by decide)
  · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1
      (not_fact_eq_of_bad_dvd hb0 hp5 hns3 (by decide : (661 - 1) * (3 * 145861) = 661 ^ (2 * 1 + 1) - 1))
    have hl5 : 191189202605 * 661 ^ (2 * e5) ≤ 190899960241 * sigma 1 (661 ^ (2 * e5)) :=
      lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
    have hL6 := lb_weaken (N0 := 1499955612606451) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
    exact close_p6_split 33793 33794 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
      (up_step hU5 (ub_gen_factor 661 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
      (by decide) (le_or_gt p6 33793) (by decide) (by decide)
  · have he5_2 : 2 ≤ e5 := ge_of_ne he5_1
      (not_fact_eq_of_bad_dvd hb0 hp5 hns3 (by decide : (853 - 1) * (3 * 242821) = 853 ^ (2 * 1 + 1) - 1))
    have hl5 : 530036235821 * 853 ^ (2 * e5) ≤ 529414856881 * sigma 1 (853 ^ (2 * e5)) :=
      lb_ge_factor_d hp5 he5_2 (by decide) (by decide)
    have hL6 := lb_weaken (N0 := 1499444238678743) (D0 := 1000000000000000) (by decide) (lo_step hL5_15 hl5) (by decide)
    by_cases hp6_eq : p6 = 2699
    · subst hp6_eq
      have he6_2 : 2 ≤ e6 := ge_of_ne he6_1
        (not_fact_eq_of_bad_dvd hb0 hp6 hns7 (by decide : (2699 - 1) * (7 * 1041043) = 2699 ^ (2 * 1 + 1) - 1))
      have hl6 : 53085080154601 * 2699 ^ (2 * e6) ≤ 53065411729201 * sigma 1 (2699 ^ (2 * e6)) :=
        lb_ge_factor_d hp6 he6_2 (by decide) (by decide)
      have hL := lo_step hL6 hl6
      rw [← hbsq, ← hsig] at hL
      exact contradict_of_lower_bound hb0 heq (by decide) hL (by decide)
    · have hsp : p6 ≤ 2698 ∨ 2700 ≤ p6 := by omega
      exact close_p6_split 2698 2700 hb0 heq hp6 he6_1 hbsq hsig hL6 (by decide)
        (up_step hU5 (ub_gen_factor 853 e5 hp5)) (Nat.mul_le_mul hV5 (sub_one_le_pow hp5 he5_1))
        (by decide) hsp (by decide) (by decide)

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro b hodd hnd3 hnd5 hcard h49 h11 h13 h121 h169 h17 hgt17 h71_73
    hsq17 _hsq19 _hsq23 _hsq29 _hsq31 _hsq37 _hsq41 _hsq43 _hsq53
    hns3 hns5 hns7 _hns17 hns19 _hns31 _hns67 _hns307 _hns1723 _hsig4 heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p4, p5, p6, hp4_cases, hp4, hp5, hp6, h45, h56, hp5o, hp6o, hd4, hd5, hd6, hpf⟩ :=
    extract_primes hodd hnd3 hnd5 hcard h49 h11 h13 h17 hgt17 h71_73
  have he5_1 : 1 ≤ b.factorization p5 := (hp5.dvd_iff_one_le_factorization hb0).mp hd5
  have he6_1 : 1 ≤ b.factorization p6 := (hp6.dvd_iff_one_le_factorization hb0).mp hd6
  have he7_2 : 2 ≤ b.factorization 7 :=
    (prime_7.pow_dvd_iff_le_factorization hb0).mp (by simpa only [show 7 ^ 2 = 49 by decide] using h49)
  have he11_2 : 2 ≤ b.factorization 11 :=
    (prime_11.pow_dvd_iff_le_factorization hb0).mp (by simpa only [show 11 ^ 2 = 121 by decide] using h121)
  have he13_2 : 2 ≤ b.factorization 13 :=
    (prime_13.pow_dvd_iff_le_factorization hb0).mp (by simpa only [show 13 ^ 2 = 169 by decide] using h169)
  have he17_2 : 2 ≤ b.factorization 17 :=
    (prime_17.pow_dvd_iff_le_factorization hb0).mp (by simpa only [show 17 ^ 2 = 289 by decide] using hsq17 h17)
  have hns29 := not_dvd_sigma_euler3 29 (by norm_num) (by decide) hb0 heq (by decide) (by decide)
  have hns43 := not_dvd_sigma_euler3 43 (by norm_num) (by decide) hb0 heq (by decide) (by decide)
  have hns53 := not_dvd_sigma_euler3 53 (by norm_num) (by decide) hb0 heq (by decide) (by decide)
  have hns859 := not_dvd_sigma_euler3 859 (by norm_num) (by decide) hb0 heq (by decide) (by decide)
  have hns1123 := not_dvd_sigma_euler3 1123 (by norm_num) (by decide) hb0 heq (by decide) (by decide)
  have hns2801 := not_dvd_sigma_euler3 2801 (by norm_num) (by decide) hb0 heq (by decide) (by decide)
  have hns4051 := not_dvd_sigma_euler3 4051 (by norm_num) (by decide) hb0 heq (by decide) (by decide)
  have hns5503 := not_dvd_sigma_euler3 5503 (by norm_num) (by decide) hb0 heq (by decide) (by decide)
  have hns15797 := not_dvd_sigma_euler3 15797 (by norm_num) (by decide) hb0 heq (by decide) (by decide)
  have hns30941 := not_dvd_sigma_euler3 30941 (by norm_num) (by decide) hb0 heq (by decide) (by decide)
  have hns5229043 := not_dvd_sigma_euler3 5229043 (by norm_num) (by decide) hb0 heq (by decide) (by decide)
  have hns25646167 := not_dvd_sigma_euler3 25646167 (by norm_num) (by decide) hb0 heq (by decide) (by decide)
  have hns28792661 := not_dvd_sigma_euler3 28792661 (by norm_num) (by decide) hb0 heq (by decide) (by decide)
  have he7_6 : 6 ≤ b.factorization 7 :=
    ge_of_ne (ge_of_ne (ge_of_ne (ge_of_ne he7_2
      (not_fact_eq_of_bad_dvd hb0 prime_7 hns2801 (by decide : (7 - 1) * (2801 * 1) = 7 ^ (2 * 2 + 1) - 1)))
      (not_fact_eq_of_bad_dvd hb0 prime_7 hns29 (by decide : (7 - 1) * (29 * 4733) = 7 ^ (2 * 3 + 1) - 1)))
      (not_fact_eq_of_bad_dvd hb0 prime_7 hns3 (by decide : (7 - 1) * (3 * 2241867) = 7 ^ (2 * 4 + 1) - 1)))
      (not_fact_eq_of_bad_dvd hb0 prime_7 hns1123 (by decide : (7 - 1) * (1123 * 293459) = 7 ^ (2 * 5 + 1) - 1))
  have he11_6 : 6 ≤ b.factorization 11 :=
    ge_of_ne (ge_of_ne (ge_of_ne (ge_of_ne he11_2
      (not_fact_eq_of_bad_dvd hb0 prime_11 hns5 (by decide : (11 - 1) * (5 * 3221) = 11 ^ (2 * 2 + 1) - 1)))
      (not_fact_eq_of_bad_dvd hb0 prime_11 hns43 (by decide : (11 - 1) * (43 * 45319) = 11 ^ (2 * 3 + 1) - 1)))
      (not_fact_eq_of_bad_dvd hb0 prime_11 hns7 (by decide : (11 - 1) * (7 * 33684967) = 11 ^ (2 * 4 + 1) - 1)))
      (not_fact_eq_of_bad_dvd hb0 prime_11 hns15797 (by decide : (11 - 1) * (15797 * 1806113) = 11 ^ (2 * 5 + 1) - 1))
  have he13_7 : 7 ≤ b.factorization 13 :=
    ge_of_ne (ge_of_ne (ge_of_ne (ge_of_ne (ge_of_ne he13_2
      (not_fact_eq_of_bad_dvd hb0 prime_13 hns30941 (by decide : (13 - 1) * (30941 * 1) = 13 ^ (2 * 2 + 1) - 1)))
      (not_fact_eq_of_bad_dvd hb0 prime_13 hns5229043 (by decide : (13 - 1) * (5229043 * 1) = 13 ^ (2 * 3 + 1) - 1)))
      (not_fact_eq_of_bad_dvd hb0 prime_13 hns3 (by decide : (13 - 1) * (3 * 294569427) = 13 ^ (2 * 4 + 1) - 1)))
      (not_fact_eq_of_bad_dvd hb0 prime_13 hns859 (by decide : (13 - 1) * (859 * 173861117) = 13 ^ (2 * 5 + 1) - 1)))
      (not_fact_eq_of_bad_dvd hb0 prime_13 hns53 (by decide : (13 - 1) * (53 * 476218721057) = 13 ^ (2 * 6 + 1) - 1))
  have he17_ne3 : b.factorization 17 ≠ 3 :=
    not_fact_eq_of_bad_dvd hb0 prime_17 hns25646167 (by decide : (17 - 1) * (25646167 * 1) = 17 ^ (2 * 3 + 1) - 1)
  have he17_ne4 : b.factorization 17 ≠ 4 :=
    not_fact_eq_of_bad_dvd hb0 prime_17 hns19 (by decide : (17 - 1) * (19 * 390091699) = 17 ^ (2 * 4 + 1) - 1)
  have hL2 := lb_weaken (N0 := 1283333333320050) (D0 := 1000000000000000) (by decide)
    (lo_step (lb_7_6 he7_6) (lb_11_6 he11_6)) (by decide)
  have hL3 := lb_weaken (N0 := 1390277777763387) (D0 := 1000000000000000) (by decide)
    (lo_step hL2 (lb_13_7 he13_7)) (by decide)
  have hU3 := up_step (up_step (ub_gen_factor 7 (b.factorization 7) prime_7)
    (ub_gen_factor 11 (b.factorization 11) prime_11)) (ub_gen_factor 13 (b.factorization 13) prime_13)
  have hM7 : 6 ≤ 7 ^ (2 * b.factorization 7) := sub_one_le_pow prime_7 (le_trans (by decide : 1 ≤ 6) he7_6)
  have hM11 : 10 ≤ 11 ^ (2 * b.factorization 11) := sub_one_le_pow prime_11 (le_trans (by decide : 1 ≤ 6) he11_6)
  have hM13 : 12 ≤ 13 ^ (2 * b.factorization 13) := sub_one_le_pow prime_13 (le_trans (by decide : 1 ≤ 7) he13_7)
  rcases hp4_cases with rfl | rfl
  · obtain ⟨hbsq, hsig⟩ := factor_b7 hb0 hpf (by decide) (by decide) (by decide) (by decide) h45 h56
      prime_7 prime_11 prime_13 prime_17 prime_71 hp5 hp6
    have he71_1 : 1 ≤ b.factorization 71 := (prime_71.dvd_iff_one_le_factorization hb0).mp hd4
    have he71_ne2 : b.factorization 71 ≠ 2 :=
      not_fact_eq_of_bad_dvd hb0 prime_71 hns5 (by decide : (71 - 1) * (5 * 5154941) = 71 ^ (2 * 2 + 1) - 1)
    have he71_ne3 : b.factorization 71 ≠ 3 :=
      not_fact_eq_of_bad_dvd hb0 prime_71 hns7 (by decide : (71 - 1) * (7 * 18561469711) = 71 ^ (2 * 3 + 1) - 1)
    by_cases he71_eq1 : b.factorization 71 = 1
    · by_cases he17_eq2 : b.factorization 17 = 2
      · have hL4 := lb_weaken (N0 := 1477169098508168) (D0 := 1000000000000000) (by decide)
          (lo_step hL3 (lb_17_2 he17_2)) (by decide)
        have hU4 := up_step hU3 (ub_17_2 he17_eq2)
        have hM17 : 83521 ≤ 17 ^ (2 * b.factorization 17) := by rw [he17_eq2]; decide
        exact solve_71_1_2 hb0 heq hns3 hp5 hp6 h56 hp5o hp6o hbsq hsig hL4 hU4 hM7 hM11 hM13 hM17 he71_eq1 he5_1 he6_1
      · have he17_5 : 5 ≤ b.factorization 17 := ge_of_ne (ge_of_ne (ge_of_ne he17_2 he17_eq2) he17_ne3) he17_ne4
        have hL4 := lb_weaken (N0 := 1477170138873555) (D0 := 1000000000000000) (by decide)
          (lo_step hL3 (lb_17_5 he17_5)) (by decide)
        have hU4 := up_step hU3 (ub_gen_factor 17 (b.factorization 17) prime_17)
        have hM17 : 16 ≤ 17 ^ (2 * b.factorization 17) := sub_one_le_pow prime_17 (le_trans (by decide : 1 ≤ 5) he17_5)
        exact solve_71_1_5 hb0 heq hns3 hns5503 hp5 hp6 h56 hp5o hp6o hbsq hsig hL4 hU4 hM7 hM11 hM13 hM17 he71_eq1 he5_1 he6_1
    · have he71_4 : 4 ≤ b.factorization 71 := ge_of_ne (ge_of_ne (ge_of_ne he71_1 he71_eq1) he71_ne2) he71_ne3
      by_cases he17_eq2 : b.factorization 17 = 2
      · have hL4 := lb_weaken (N0 := 1477169098508168) (D0 := 1000000000000000) (by decide)
          (lo_step hL3 (lb_17_2 he17_2)) (by decide)
        have hU4 := up_step hU3 (ub_17_2 he17_eq2)
        have hM17 : 83521 ≤ 17 ^ (2 * b.factorization 17) := by rw [he17_eq2]; decide
        exact solve_71_4_2 hb0 heq hns3 hns19 hp5 hp6 h56 hp5o hp6o hbsq hsig hL4 hU4 hM7 hM11 hM13 hM17 he71_4 he5_1 he6_1
      · have he17_5 : 5 ≤ b.factorization 17 := ge_of_ne (ge_of_ne (ge_of_ne he17_2 he17_eq2) he17_ne3) he17_ne4
        have hL4 := lb_weaken (N0 := 1477170138873555) (D0 := 1000000000000000) (by decide)
          (lo_step hL3 (lb_17_5 he17_5)) (by decide)
        have hU4 := up_step hU3 (ub_gen_factor 17 (b.factorization 17) prime_17)
        have hM17 : 16 ≤ 17 ^ (2 * b.factorization 17) := sub_one_le_pow prime_17 (le_trans (by decide : 1 ≤ 5) he17_5)
        exact solve_71_4_5 hb0 heq hns3 hp5 hp6 h56 hp5o hp6o hbsq hsig hL4 hU4 hM7 hM11 hM13 hM17 he71_4 he5_1 he6_1
  · obtain ⟨hbsq, hsig⟩ := factor_b7 hb0 hpf (by decide) (by decide) (by decide) (by decide) h45 h56
      prime_7 prime_11 prime_13 prime_17 prime_73 hp5 hp6
    have he73_1 : 1 ≤ b.factorization 73 := (prime_73.dvd_iff_one_le_factorization hb0).mp hd4
    have he73_3 : 3 ≤ b.factorization 73 :=
      ge_of_ne (ge_of_ne he73_1
        (not_fact_eq_of_bad_dvd hb0 prime_73 hns3 (by decide : (73 - 1) * (3 * 1801) = 73 ^ (2 * 1 + 1) - 1)))
        (not_fact_eq_of_bad_dvd hb0 prime_73 hns28792661 (by decide : (73 - 1) * (28792661 * 1) = 73 ^ (2 * 2 + 1) - 1))
    by_cases he17_eq2 : b.factorization 17 = 2
    · have hL4 := lb_weaken (N0 := 1477169098508168) (D0 := 1000000000000000) (by decide)
        (lo_step hL3 (lb_17_2 he17_2)) (by decide)
      have hU4 := up_step hU3 (ub_17_2 he17_eq2)
      have hM17 : 83521 ≤ 17 ^ (2 * b.factorization 17) := by rw [he17_eq2]; decide
      exact solve_73_3_2 hb0 heq hns7 hns4051 hp5 hp6 h56 hp5o hp6o hbsq hsig hL4 hU4 hM7 hM11 hM13 hM17 he73_3 he5_1 he6_1
    · have he17_5 : 5 ≤ b.factorization 17 := ge_of_ne (ge_of_ne (ge_of_ne he17_2 he17_eq2) he17_ne3) he17_ne4
      have hL4 := lb_weaken (N0 := 1477170138873555) (D0 := 1000000000000000) (by decide)
        (lo_step hL3 (lb_17_5 he17_5)) (by decide)
      have hU4 := up_step hU3 (ub_gen_factor 17 (b.factorization 17) prime_17)
      have hM17 : 16 ≤ 17 ^ (2 * b.factorization 17) := sub_one_le_pow prime_17 (le_trans (by decide : 1 ≤ 5) he17_5)
      exact solve_73_3_5 hb0 heq hns3 hns7 hp5 hp6 h56 hp5o hp6o hbsq hsig hL4 hU4 hM7 hM11 hM13 hM17 he73_3 he5_1 he6_1
