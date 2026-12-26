import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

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

private lemma sigma_prime_pow_mul_sub_lt (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) < p ^ k * p := by
  rw [mul_comm, mul_sub_one_sigma_prime_pow p k hp, pow_succ]
  have hpos : 0 < p ^ k * p := Nat.mul_pos (pow_pos hp.pos k) hp.pos
  omega

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) ≤ p ^ k * p :=
  (sigma_prime_pow_mul_sub_lt p k hp).le

private lemma sub_one_lt_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : p - 1 < p ^ k := by
  have h1 : p ≤ p ^ k := Nat.le_self_pow (by omega) p
  have h2 : 1 ≤ p := hp.one_le
  omega

private lemma sub_one_le_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : p - 1 ≤ p ^ k :=
  (sub_one_lt_pow hp hk).le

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

private lemma prime_pow_sigma_lb {p e a v : ℕ} (hp : p.Prime) (hae : a ≤ e)
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1) :
    v * p ^ (2 * e) ≤ p ^ (2 * a) * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_prime_pow_mono p (2 * a) (2 * e) hp (by omega)
  rw [sigma_prime_pow_val p (2 * a) v hp hv] at h
  linarith only [h]

private lemma prime_pow_sigma_ub_exact {p e a v : ℕ} (hp : p.Prime) (hae : e = a)
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1) :
    sigma 1 (p ^ (2 * e)) * p ^ (2 * a) ≤ p ^ (2 * e) * v := by
  subst hae
  rw [sigma_prime_pow_val p (2 * e) v hp hv, mul_comm]

private lemma prime_pow_sigma_lower2 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  zify [hp1, hp3]
  ring

private lemma prime_pow_sigma_lower4 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
  zify [hp1, hp5]
  ring

private lemma prime_pow_sigma_ub1 {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    sigma 1 (p ^ (2 * e)) * p ^ 2 ≤ p ^ (2 * e) * (p ^ 2 + p + 1) := by
  refine prime_pow_sigma_ub_exact hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  zify [hp1, hp3]
  ring

private lemma quad_ratio_mono {p u : ℕ} (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ 2 ≤ u ^ 2 * (p ^ 2 + p + 1) := by
  have hA : u * p ^ 2 ≤ u ^ 2 * p := by
    calc u * p ^ 2 = (u * p) * p := by ring
      _ ≤ (u * p) * u := Nat.mul_le_mul_left _ hpu
      _ = u ^ 2 * p := by ring
  have hB : p ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hpu 2
  linarith only [hA, hB]

private lemma prime_pow_sigma_lower2_le {p u e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ (2 * e) ≤ u ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have hmono := quad_ratio_mono hpu
  have hmul : (u ^ 2 + u + 1) * p ^ (2 * e) * p ^ 2 ≤ (u ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by
    calc (u ^ 2 + u + 1) * p ^ (2 * e) * p ^ 2
        = ((u ^ 2 + u + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (u ^ 2 * (p ^ 2 + p + 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hmono
      _ = u ^ 2 * ((p ^ 2 + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ u ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) :=
          Nat.mul_le_mul_left _ (prime_pow_sigma_lower2 hp he)
      _ = (u ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma force_exp_succ {m p e a q v : ℕ} (hp : p.Prime) (ha : a ≤ e)
    (hdvd_sig : sigma 1 (p ^ (2 * e)) ∣ sigma 1 (m ^ 2))
    (hnot : ¬ q ∣ sigma 1 (m ^ 2))
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1)
    (hqv : q ∣ v) : a + 1 ≤ e := by
  by_contra hlt
  have hea : e = a := by omega
  rw [hea, sigma_prime_pow_val p (2 * a) v hp hv] at hdvd_sig
  exact hnot (dvd_trans hqv hdvd_sig)

private lemma mul_ub {A1 S1 U1 V1 A2 S2 U2 V2 : ℕ}
    (h1 : S1 * V1 ≤ A1 * U1) (h2 : S2 * V2 ≤ A2 * U2) :
    (S1 * S2) * (V1 * V2) ≤ (A1 * A2) * (U1 * U2) := by
  calc (S1 * S2) * (V1 * V2) = (S1 * V1) * (S2 * V2) := by ring
    _ ≤ (A1 * U1) * (A2 * U2) := Nat.mul_le_mul h1 h2
    _ = (A1 * A2) * (U1 * U2) := by ring

private lemma mul_lb {A1 S1 N1 D1 A2 S2 N2 D2 : ℕ}
    (h1 : N1 * A1 ≤ D1 * S1) (h2 : N2 * A2 ≤ D2 * S2) :
    (N1 * N2) * (A1 * A2) ≤ (D1 * D2) * (S1 * S2) := by
  calc (N1 * N2) * (A1 * A2) = (N1 * A1) * (N2 * A2) := by ring
    _ ≤ (D1 * S1) * (D2 * S2) := Nat.mul_le_mul h1 h2
    _ = (D1 * D2) * (S1 * S2) := by ring

private lemma lb_weaken {N0 D0 N D A S : ℕ} (hD : 0 < D)
    (h : N * A ≤ D * S) (hle : N0 * D ≤ N * D0) : N0 * A ≤ D0 * S := by
  have h1 : N0 * A * D ≤ D0 * S * D := by
    calc N0 * A * D = (N0 * D) * A := by ring
      _ ≤ (N * D0) * A := Nat.mul_le_mul_right A hle
      _ = D0 * (N * A) := by ring
      _ ≤ D0 * (D * S) := Nat.mul_le_mul_left D0 h
      _ = D0 * S * D := by ring
  exact Nat.le_of_mul_le_mul_right h1 hD

private lemma upper_ratio_of_strict {m M N : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hM_lt : M < m ^ 2)
    (hbound : sigma 1 (m ^ 2) * M < m ^ 2 * N) :
    27 * M ≤ 26 * N := by
  have hm1 : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : M * (27 * m ^ 2 - 1) < 26 * N * m ^ 2 := by
    calc M * (27 * m ^ 2 - 1) = M * (26 * sigma 1 (m ^ 2)) := by rw [heq]
      _ = 26 * (sigma 1 (m ^ 2) * M) := by ring
      _ < 26 * (m ^ 2 * N) := Nat.mul_lt_mul_of_pos_left hbound (by decide)
      _ = 26 * N * m ^ 2 := by ring
  by_contra hbad
  have hge : 26 * N + 1 ≤ 27 * M := by omega
  have hge_m : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * M * m ^ 2 := by
    have := Nat.mul_le_mul_right (m ^ 2) hge
    linarith only [this]
  have hdiff : M * (27 * m ^ 2 - 1) + M = 27 * M * m ^ 2 := by
    zify [hm1]
    ring
  linarith only [h1, hge_m, hdiff, hM_lt]

private lemma elim_lower_3 {m A SA p3 p4 e3 e4 L0 D0 L3 D3 L4 D4 : ℕ}
    (hm0 : m ≠ 0)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hl0 : L0 * A ≤ D0 * SA)
    (hl3 : L3 * p3 ^ (2 * e3) ≤ D3 * sigma 1 (p3 ^ (2 * e3)))
    (hl4 : L4 * p4 ^ (2 * e4) ≤ D4 * sigma 1 (p4 ^ (2 * e4)))
    (hDpos : 0 < D0 * D3 * D4)
    (hbig : 27 * (D0 * D3 * D4) ≤ 26 * (L0 * L3 * L4)) : False := by
  have h123 : (L0 * A) * (L3 * p3 ^ (2 * e3)) * (L4 * p4 ^ (2 * e4)) ≤
      (D0 * SA) * (D3 * sigma 1 (p3 ^ (2 * e3))) * (D4 * sigma 1 (p4 ^ (2 * e4))) :=
    Nat.mul_le_mul (Nat.mul_le_mul hl0 hl3) hl4
  have hcomb : (L0 * L3 * L4) * m ^ 2 ≤ (D0 * D3 * D4) * sigma 1 (m ^ 2) := by
    calc (L0 * L3 * L4) * m ^ 2
        = (L0 * A) * (L3 * p3 ^ (2 * e3)) * (L4 * p4 ^ (2 * e4)) := by rw [hm2]; ring
      _ ≤ _ := h123
      _ = (D0 * D3 * D4) * sigma 1 (m ^ 2) := by rw [hsig]; ring
  have h1 : 26 * (L0 * L3 * L4) * m ^ 2 ≤ (D0 * D3 * D4) * (27 * m ^ 2 - 1) := by
    have hm := Nat.mul_le_mul_left 26 hcomb
    calc 26 * (L0 * L3 * L4) * m ^ 2 = 26 * ((L0 * L3 * L4) * m ^ 2) := by ring
      _ ≤ 26 * ((D0 * D3 * D4) * sigma 1 (m ^ 2)) := hm
      _ = (D0 * D3 * D4) * (26 * sigma 1 (m ^ 2)) := by ring
      _ = (D0 * D3 * D4) * (27 * m ^ 2 - 1) := by rw [heq]
  have h2 : (D0 * D3 * D4) * (27 * m ^ 2 - 1) < 27 * (D0 * D3 * D4) * m ^ 2 := by
    have hm2_pos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
    have hlt : 27 * m ^ 2 - 1 < 27 * m ^ 2 := by omega
    calc (D0 * D3 * D4) * (27 * m ^ 2 - 1)
        < (D0 * D3 * D4) * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hDpos
      _ = 27 * (D0 * D3 * D4) * m ^ 2 := by ring
  have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
  exact h3.not_ge hbig

private lemma upper_ratio_3 {m A SA p3 p4 e3 e4 U0 V0 U3 V3 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (he4 : 1 ≤ e4)
    (hA : 0 < A) (hU0 : 0 < U0) (hV0 : V0 ≤ A) (hU3 : 0 < U3) (hV3 : V3 ≤ p3 ^ (2 * e3))
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hub0 : SA * V0 ≤ A * U0)
    (hub3 : sigma 1 (p3 ^ (2 * e3)) * V3 ≤ p3 ^ (2 * e3) * U3) :
    27 * (V0 * V3) * (p4 - 1) ≤ 26 * (U0 * U3) * p4 := by
  have hlt4 := sigma_prime_pow_mul_sub_lt p4 (2 * e4) hp4
  have h03 : (SA * V0) * (sigma 1 (p3 ^ (2 * e3)) * V3) ≤ (A * U0) * (p3 ^ (2 * e3) * U3) :=
    Nat.mul_le_mul hub0 hub3
  have hpos03 : 0 < (A * U0) * (p3 ^ (2 * e3) * U3) :=
    Nat.mul_pos (Nat.mul_pos hA hU0) (Nat.mul_pos (pow_pos hp3.pos _) hU3)
  have hstrict : sigma 1 (m ^ 2) * (V0 * V3 * (p4 - 1)) < m ^ 2 * (U0 * U3 * p4) := by
    calc sigma 1 (m ^ 2) * (V0 * V3 * (p4 - 1))
        = ((SA * V0) * (sigma 1 (p3 ^ (2 * e3)) * V3)) *
            (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1)) := by rw [hsig]; ring
      _ ≤ ((A * U0) * (p3 ^ (2 * e3) * U3)) *
            (sigma 1 (p4 ^ (2 * e4)) * (p4 - 1)) := Nat.mul_le_mul_right _ h03
      _ < ((A * U0) * (p3 ^ (2 * e3) * U3)) * (p4 ^ (2 * e4) * p4) :=
          Nat.mul_lt_mul_of_pos_left hlt4 hpos03
      _ = m ^ 2 * (U0 * U3 * p4) := by rw [hm2]; ring
  have hMlt : V0 * V3 * (p4 - 1) < m ^ 2 := by
    have h4lt : p4 - 1 < p4 ^ (2 * e4) := sub_one_lt_pow hp4 (by omega)
    have h03' : V0 * V3 ≤ A * p3 ^ (2 * e3) := Nat.mul_le_mul hV0 hV3
    have h03_pos : 0 < A * p3 ^ (2 * e3) := Nat.mul_pos hA (pow_pos hp3.pos _)
    calc V0 * V3 * (p4 - 1) ≤ (A * p3 ^ (2 * e3)) * (p4 - 1) := Nat.mul_le_mul_right _ h03'
      _ < (A * p3 ^ (2 * e3)) * p4 ^ (2 * e4) := Nat.mul_lt_mul_of_pos_left h4lt h03_pos
      _ = m ^ 2 := hm2.symm
  have hrat := upper_ratio_of_strict hm0 heq hMlt hstrict
  linarith only [hrat]

private lemma p3_gt_of_lb {m A SA p3 p4 e3 e4 N0 D0 B : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (he3 : 1 ≤ e3)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hl0 : N0 * A ≤ D0 * SA)
    (hDpos : 0 < D0 * B ^ 2 * 1)
    (hfail : 27 * (D0 * B ^ 2 * 1) ≤ 26 * (N0 * (B ^ 2 + B + 1) * 1)) :
    B + 1 ≤ p3 := by
  by_contra hlt
  have hle : p3 ≤ B := by omega
  have hl4 : 1 * p4 ^ (2 * e4) ≤ 1 * sigma 1 (p4 ^ (2 * e4)) := by
    simp only [one_mul]
    exact self_le_sigma_one (pow_ne_zero _ hp4.ne_zero)
  exact elim_lower_3 hm0 hm2 hsig heq hl0 (prime_pow_sigma_lower2_le hp3 he3 hle) hl4 hDpos hfail

private lemma p3_lt_of_ab {A B p3 p4 Bnd : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h34 : p3 < p4) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1)
    (hup : A * (p3 - 1) * (p4 - 1) ≤ B * p3 * p4)
    (hBnd : 2 ≤ Bnd)
    (hfail : B * Bnd * (Bnd + 2) < A * (Bnd - 1) * (Bnd + 1)) :
    p3 < Bnd := by
  by_contra hge
  have hp3B : Bnd ≤ p3 := by omega
  have hp4B : Bnd + 2 ≤ p4 := by omega
  have r1 : (Bnd - 1) * p3 ≤ Bnd * (p3 - 1) := by
    zify [show 1 ≤ Bnd by omega, hp3.one_le]
    nlinarith
  have r2 : (Bnd + 1) * p4 ≤ (Bnd + 2) * (p4 - 1) := by
    zify [hp4.one_le]
    nlinarith
  have r12 : (Bnd - 1) * (Bnd + 1) * (p3 * p4) ≤ Bnd * (Bnd + 2) * ((p3 - 1) * (p4 - 1)) := by
    have h := Nat.mul_le_mul r1 r2
    linarith only [h]
  have h1 : A * (Bnd - 1) * (Bnd + 1) * (p3 * p4) ≤
      A * Bnd * (Bnd + 2) * ((p3 - 1) * (p4 - 1)) := by
    have := Nat.mul_le_mul_left A r12
    linarith only [this]
  have h2 : A * Bnd * (Bnd + 2) * ((p3 - 1) * (p4 - 1)) ≤
      B * Bnd * (Bnd + 2) * (p3 * p4) := by
    have := Nat.mul_le_mul_left (Bnd * (Bnd + 2)) hup
    linarith only [this]
  have h3 : B * Bnd * (Bnd + 2) * (p3 * p4) <
      A * (Bnd - 1) * (Bnd + 1) * (p3 * p4) :=
    Nat.mul_lt_mul_of_pos_right hfail (Nat.mul_pos hp3.pos hp4.pos)
  linarith only [h1, h2, h3]

private lemma prod_sub_one_ge {X Y Z : ℕ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (hZ : 1 ≤ Z) :
    X * Y * Z ≤ (X - 1) * (Y - 1) * (Z - 1) + (Y * Z + X * Z + X * Y) := by
  zify [hX, hY, hZ]
  nlinarith

private lemma K_upper_bound {m A0 SA0 p3 p4 e3 e4 A B E C1 C2 C3 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hA : 0 < A) (hE : 1 ≤ E)
    (hm2 : m ^ 2 = A0 * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) = SA0 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hlE : 27 * B * (E - 1) * A0 ≤ 26 * A * E * SA0)
    (hC1 : B * p3 * p4 ≤ C1 * E)
    (hC2 : B * p4 ≤ C2 * p3 ^ 2)
    (hC3 : B * p3 ≤ C3 * p4 ^ 2) :
    B * p3 * p4 < A * (p3 - 1) * (p4 - 1) + (C1 + C2 + C3) := by
  have hp3_1 : 1 ≤ p3 := hp3.one_le
  have hp4_1 : 1 ≤ p4 := hp4.one_le
  have hp3_3 : 1 ≤ p3 ^ 3 := Nat.one_le_pow 3 p3 hp3.pos
  have hp4_3 : 1 ≤ p4 ^ 3 := Nat.one_le_pow 3 p4 hp4.pos
  have hsig3 : (p3 ^ 3 - 1) * p3 ^ (2 * e3) ≤ (p3 - 1) * p3 ^ 2 * sigma 1 (p3 ^ (2 * e3)) := by
    have h := Nat.mul_le_mul_left (p3 - 1) (prime_pow_sigma_lower2 hp3 he3)
    have hid : (p3 - 1) * (p3 ^ 2 + p3 + 1) = p3 ^ 3 - 1 := by
      zify [hp3_1, hp3_3]; ring
    calc (p3 ^ 3 - 1) * p3 ^ (2 * e3)
        = (p3 - 1) * ((p3 ^ 2 + p3 + 1) * p3 ^ (2 * e3)) := by rw [← hid]; ring
      _ ≤ (p3 - 1) * (p3 ^ 2 * sigma 1 (p3 ^ (2 * e3))) := h
      _ = (p3 - 1) * p3 ^ 2 * sigma 1 (p3 ^ (2 * e3)) := by ring
  have hsig4 : (p4 ^ 3 - 1) * p4 ^ (2 * e4) ≤ (p4 - 1) * p4 ^ 2 * sigma 1 (p4 ^ (2 * e4)) := by
    have h := Nat.mul_le_mul_left (p4 - 1) (prime_pow_sigma_lower2 hp4 he4)
    have hid : (p4 - 1) * (p4 ^ 2 + p4 + 1) = p4 ^ 3 - 1 := by
      zify [hp4_1, hp4_3]; ring
    calc (p4 ^ 3 - 1) * p4 ^ (2 * e4)
        = (p4 - 1) * ((p4 ^ 2 + p4 + 1) * p4 ^ (2 * e4)) := by rw [← hid]; ring
      _ ≤ (p4 - 1) * (p4 ^ 2 * sigma 1 (p4 ^ (2 * e4))) := h
      _ = (p4 - 1) * p4 ^ 2 * sigma 1 (p4 ^ (2 * e4)) := by ring
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul hlE hsig3) hsig4
  have hcomb : 27 * (B * (E - 1) * (p3 ^ 3 - 1) * (p4 ^ 3 - 1)) * m ^ 2 ≤
      A * E * (p3 - 1) * p3 ^ 2 * (p4 - 1) * p4 ^ 2 * (26 * sigma 1 (m ^ 2)) := by
    calc 27 * (B * (E - 1) * (p3 ^ 3 - 1) * (p4 ^ 3 - 1)) * m ^ 2
        = (27 * B * (E - 1) * A0) * ((p3 ^ 3 - 1) * p3 ^ (2 * e3)) *
            ((p4 ^ 3 - 1) * p4 ^ (2 * e4)) := by rw [hm2]; ring
      _ ≤ (26 * A * E * SA0) * ((p3 - 1) * p3 ^ 2 * sigma 1 (p3 ^ (2 * e3))) *
            ((p4 - 1) * p4 ^ 2 * sigma 1 (p4 ^ (2 * e4))) := hprod
      _ = A * E * (p3 - 1) * p3 ^ 2 * (p4 - 1) * p4 ^ 2 * (26 * sigma 1 (m ^ 2)) := by
          rw [hsig]; ring
  have hm2_pos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
  have hlt26 : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by rw [heq]; omega
  have hcoef_pos : 0 < A * E * (p3 - 1) * p3 ^ 2 * (p4 - 1) * p4 ^ 2 := by
    have h1 : 0 < p3 - 1 := by have := hp3.two_le; omega
    have h2 : 0 < p4 - 1 := by have := hp4.two_le; omega
    positivity
  have hstrict : B * (E - 1) * (p3 ^ 3 - 1) * (p4 ^ 3 - 1) <
      A * (p3 - 1) * (p4 - 1) * (E * p3 ^ 2 * p4 ^ 2) := by
    have h1 : 27 * (B * (E - 1) * (p3 ^ 3 - 1) * (p4 ^ 3 - 1)) * m ^ 2 <
        27 * (A * (p3 - 1) * (p4 - 1) * (E * p3 ^ 2 * p4 ^ 2)) * m ^ 2 := by
      calc 27 * (B * (E - 1) * (p3 ^ 3 - 1) * (p4 ^ 3 - 1)) * m ^ 2
          ≤ A * E * (p3 - 1) * p3 ^ 2 * (p4 - 1) * p4 ^ 2 * (26 * sigma 1 (m ^ 2)) := hcomb
        _ < A * E * (p3 - 1) * p3 ^ 2 * (p4 - 1) * p4 ^ 2 * (27 * m ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hlt26 hcoef_pos
        _ = 27 * (A * (p3 - 1) * (p4 - 1) * (E * p3 ^ 2 * p4 ^ 2)) * m ^ 2 := by ring
    have h2 := Nat.lt_of_mul_lt_mul_right h1
    exact Nat.lt_of_mul_lt_mul_left h2
  have hstrict' : B * p3 * p4 * ((E - 1) * (p3 ^ 3 - 1) * (p4 ^ 3 - 1)) <
      A * (p3 - 1) * (p4 - 1) * (E * p3 ^ 3 * p4 ^ 3) := by
    have hmul := Nat.mul_lt_mul_of_pos_right hstrict (Nat.mul_pos hp3.pos hp4.pos)
    calc B * p3 * p4 * ((E - 1) * (p3 ^ 3 - 1) * (p4 ^ 3 - 1))
        = B * (E - 1) * (p3 ^ 3 - 1) * (p4 ^ 3 - 1) * (p3 * p4) := by ring
      _ < A * (p3 - 1) * (p4 - 1) * (E * p3 ^ 2 * p4 ^ 2) * (p3 * p4) := hmul
      _ = A * (p3 - 1) * (p4 - 1) * (E * p3 ^ 3 * p4 ^ 3) := by ring
  have hsub := prod_sub_one_ge hE hp3_3 hp4_3
  have hBsub : B * p3 * p4 * (E * p3 ^ 3 * p4 ^ 3) ≤
      B * p3 * p4 * ((E - 1) * (p3 ^ 3 - 1) * (p4 ^ 3 - 1)) +
      B * p3 * p4 * (p3 ^ 3 * p4 ^ 3 + E * p4 ^ 3 + E * p3 ^ 3) := by
    have := Nat.mul_le_mul_left (B * p3 * p4) hsub
    linarith only [this]
  have hCsum : B * p3 * p4 * (p3 ^ 3 * p4 ^ 3 + E * p4 ^ 3 + E * p3 ^ 3) ≤
      (C1 + C2 + C3) * (E * p3 ^ 3 * p4 ^ 3) := by
    have t1 : B * p3 * p4 * (p3 ^ 3 * p4 ^ 3) ≤ C1 * E * (p3 ^ 3 * p4 ^ 3) :=
      Nat.mul_le_mul_right _ hC1
    have t2 : B * p3 * p4 * (E * p4 ^ 3) ≤ C2 * p3 ^ 2 * (E * p3 * p4 ^ 3) := by
      have := Nat.mul_le_mul_right (E * p3 * p4 ^ 3) hC2
      linarith only [this]
    have t3 : B * p3 * p4 * (E * p3 ^ 3) ≤ C3 * p4 ^ 2 * (E * p3 ^ 3 * p4) := by
      have := Nat.mul_le_mul_right (E * p3 ^ 3 * p4) hC3
      linarith only [this]
    linarith only [t1, t2, t3]
  have htot : (B * p3 * p4) * (E * p3 ^ 3 * p4 ^ 3) <
      (A * (p3 - 1) * (p4 - 1) + (C1 + C2 + C3)) * (E * p3 ^ 3 * p4 ^ 3) := by
    linarith only [hBsub, hstrict', hCsum]
  exact Nat.lt_of_mul_lt_mul_right htot

private def hasSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => (Nat.blt d n && Nat.beq (n % d) 0) || hasSmallDiv n ds

private lemma nat_ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  rw [Bool.eq_false_iff]; intro h2; rw [Nat.ble_eq] at h2; omega

private lemma not_prime_of_hasSmallDiv {n : ℕ} {ds : List ℕ}
    (h : hasSmallDiv n ds = true) (hds : ∀ d ∈ ds, 2 ≤ d) : ¬ n.Prime := by
  induction ds with
  | nil => simp [hasSmallDiv] at h
  | cons d ds ih =>
    simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · intro hp
      have hd2 : 2 ≤ d := hds d (by simp)
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod)
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih hrest (fun x hx => hds x (by simp [hx]))

private def smallDivs : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 61, 83]
private lemma smallDivs_ge2 : ∀ d ∈ smallDivs, 2 ≤ d := by decide

private def wheelStep (f : ℕ → Bool) (base : ℕ) : Bool :=
  f (base + 1) && f (base + 7) && f (base + 11) && f (base + 13) &&
  f (base + 17) && f (base + 19) && f (base + 23) && f (base + 29)

private def wheelPow (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, base => wheelStep f base
  | d + 1, base => wheelPow f d base && wheelPow f d (base + 30 * 2 ^ d)

private lemma prime_mod30 {p : ℕ} (hp : p.Prime) (hgt : 5 < p) :
    p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 13 ∨
    p % 30 = 17 ∨ p % 30 = 19 ∨ p % 30 = 23 ∨ p % 30 = 29 := by
  have h2 : p % 2 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  have h3 : p % 3 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  have h5 : p % 5 ≠ 0 := fun h => by
    rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
  have hm2 : (p % 30) % 2 ≠ 0 := by omega
  have hm3 : (p % 30) % 3 ≠ 0 := by omega
  have hm5 : (p % 30) % 5 ≠ 0 := by omega
  have hlt : p % 30 < 30 := Nat.mod_lt p (by decide)
  generalize p % 30 = r at hm2 hm3 hm5 hlt ⊢
  interval_cases r <;> omega

private lemma apply_wheelPow {f : ℕ → Bool} :
    ∀ (d base p : ℕ), wheelPow f d base = true →
      p.Prime → 5 < p → base % 30 = 0 → base ≤ p → p < base + 30 * 2 ^ d →
      f p = true := by
  intro d
  induction d with
  | zero =>
    intro base p hw hp hgt hbm hlo hhi
    simp only [wheelPow, wheelStep, Bool.and_eq_true] at hw
    have hm := prime_mod30 hp hgt
    rcases hm with h | h | h | h | h | h | h | h
    · have : p = base + 1 := by omega
      rw [this]; exact hw.1.1.1.1.1.1.1
    · have : p = base + 7 := by omega
      rw [this]; exact hw.1.1.1.1.1.1.2
    · have : p = base + 11 := by omega
      rw [this]; exact hw.1.1.1.1.1.2
    · have : p = base + 13 := by omega
      rw [this]; exact hw.1.1.1.1.2
    · have : p = base + 17 := by omega
      rw [this]; exact hw.1.1.1.2
    · have : p = base + 19 := by omega
      rw [this]; exact hw.1.1.2
    · have : p = base + 23 := by omega
      rw [this]; exact hw.1.2
    · have : p = base + 29 := by omega
      rw [this]; exact hw.2
  | succ d ih =>
    intro base p hw hp hgt hbm hlo hhi
    simp only [wheelPow, Bool.and_eq_true] at hw
    by_cases hlt : p < base + 30 * 2 ^ d
    · exact ih base p hw.1 hp hgt hbm hlo hlt
    · have hhi' : p < (base + 30 * 2 ^ d) + 30 * 2 ^ d := by
        have : 30 * 2 ^ (d + 1) = 30 * 2 ^ d + 30 * 2 ^ d := by ring
        omega
      have hbm' : (base + 30 * 2 ^ d) % 30 = 0 := by omega
      exact ih (base + 30 * 2 ^ d) p hw.2 hp hgt hbm' (by omega) hhi'

private def checkBandOne (A D Kbnd : ℕ) (S : List ℕ) (p3 : ℕ) : Bool :=
  let num := A * (p3 - 1)
  let den := D * p3 - A
  let r := num % den
  if Nat.ble Kbnd r then true
  else if Nat.beq ((num / den) % 2) 0 && Nat.ble Kbnd (r + den) then true
  else if hasSmallDiv p3 smallDivs then true
  else S.contains p3

private lemma mem_of_checkBandOne {A B D Kbnd p3 p4 : ℕ} {S : List ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp4o : p4 % 2 = 1)
    (hAD : B + D = A) (hden_pos : A < D * p3)
    (hup : A * (p3 - 1) * (p4 - 1) ≤ B * p3 * p4)
    (hK : B * p3 * p4 < A * (p3 - 1) * (p4 - 1) + Kbnd)
    (hcheck : checkBandOne A D Kbnd S p3 = true) :
    p3 ∈ S := by
  subst hAD
  unfold checkBandOne at hcheck
  dsimp only at hcheck
  have hden0 : 0 < D * p3 - (B + D) := by omega
  have hp3_1 : 1 ≤ p3 := hp3.one_le
  have hp4_1 : 1 ≤ p4 := hp4.one_le
  have hmul : (D * p3 - (B + D)) * p4 ≤ (B + D) * (p3 - 1) := by
    zify [hp3_1, hp4_1, hden_pos.le] at hup ⊢
    nlinarith only [hup]
  have hid : (B + D) * (p3 - 1) =
      p4 * (D * p3 - (B + D)) + (B * p3 * p4 - (B + D) * (p3 - 1) * (p4 - 1)) := by
    zify [hp3_1, hp4_1, hden_pos.le, hup]
    ring
  have hK' : B * p3 * p4 - (B + D) * (p3 - 1) * (p4 - 1) < Kbnd := by omega
  set num := (B + D) * (p3 - 1)
  set den := D * p3 - (B + D)
  set r := num % den
  set u0 := num / den
  have hp4_le_u0 : p4 ≤ u0 := (Nat.le_div_iff_mul_le hden0).mpr (by rw [mul_comm]; exact hmul)
  have hdivmod : u0 * den + r = num := by
    dsimp only [u0, r]
    rw [mul_comm]
    exact Nat.div_add_mod num den
  have hr_le : r ≤ B * p3 * p4 - (B + D) * (p3 - 1) * (p4 - 1) := by
    have : p4 * den ≤ u0 * den := Nat.mul_le_mul_right den hp4_le_u0
    linarith only [this, hdivmod, hid]
  have hr_lt : r < Kbnd := lt_of_le_of_lt hr_le hK'
  have h1 : Nat.ble Kbnd r = false := nat_ble_false hr_lt
  rw [h1] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have h2 : (Nat.beq (u0 % 2) 0 && Nat.ble Kbnd (r + den)) = false := by
    by_contra htrue
    simp only [Bool.not_eq_false, Bool.and_eq_true, Nat.ble_eq] at htrue
    have hev : u0 % 2 = 0 := Nat.eq_of_beq_eq_true htrue.1
    have hp4_lt : p4 + 1 ≤ u0 := by omega
    have hmul' : (p4 + 1) * den ≤ u0 * den := Nat.mul_le_mul_right den hp4_lt
    have hrden : r + den ≤ B * p3 * p4 - (B + D) * (p3 - 1) * (p4 - 1) := by
      nlinarith only [hmul', hdivmod, hid]
    exact not_lt_of_ge (le_trans htrue.2 hrden) hK'
  rw [h2] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  by_cases hsd : hasSmallDiv p3 smallDivs = true
  · exact absurd hp3 (not_prime_of_hasSmallDiv hsd smallDivs_ge2)
  have hsd' : hasSmallDiv p3 smallDivs = false := Bool.eq_false_iff.mpr hsd
  rw [hsd'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  exact List.contains_iff_mem.mp hcheck

private lemma p4_le_Uband {A B D lo p3 p4 Uband : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hAD : B + D = A) (hlo_den : A < D * lo) (hlo_p3 : lo ≤ p3)
    (hup : A * (p3 - 1) * (p4 - 1) ≤ B * p3 * p4)
    (hU : A * (lo - 1) / (D * lo - A) = Uband) :
    p4 ≤ Uband := by
  subst hAD
  have hlo1 : 1 ≤ lo := by
    by_contra h0
    have : lo = 0 := by omega
    rw [this, mul_zero] at hlo_den
    omega
  have hp3_1 : 1 ≤ p3 := hp3.one_le
  have hp4_1 : 1 ≤ p4 := hp4.one_le
  have hden_lo : 0 < D * lo - (B + D) := by omega
  have hden_p3 : B + D < D * p3 := lt_of_lt_of_le hlo_den (Nat.mul_le_mul_left D hlo_p3)
  have hmul_p3 : (D * p3 - (B + D)) * p4 ≤ (B + D) * (p3 - 1) := by
    zify [hp3_1, hp4_1, hden_p3.le] at hup ⊢
    nlinarith only [hup]
  have hcross : (D * lo - (B + D)) * (p3 - 1) ≤ (D * p3 - (B + D)) * (lo - 1) := by
    zify [hlo1, hp3_1, hlo_den.le, hden_p3.le]
    have hloz : (lo : ℤ) ≤ (p3 : ℤ) := by exact_mod_cast hlo_p3
    nlinarith only [hloz]
  have hmul_lo : (D * lo - (B + D)) * p4 * (p3 - 1) ≤ (B + D) * (lo - 1) * (p3 - 1) := by
    calc (D * lo - (B + D)) * p4 * (p3 - 1)
        = ((D * lo - (B + D)) * (p3 - 1)) * p4 := by ring
      _ ≤ ((D * p3 - (B + D)) * (lo - 1)) * p4 := Nat.mul_le_mul_right p4 hcross
      _ = ((D * p3 - (B + D)) * p4) * (lo - 1) := by ring
      _ ≤ ((B + D) * (p3 - 1)) * (lo - 1) := Nat.mul_le_mul_right (lo - 1) hmul_p3
      _ = (B + D) * (lo - 1) * (p3 - 1) := by ring
  have hp3m1 : 0 < p3 - 1 := by have := hp3.two_le; omega
  have hmul_lo' : (D * lo - (B + D)) * p4 ≤ (B + D) * (lo - 1) :=
    Nat.le_of_mul_le_mul_right hmul_lo hp3m1
  rw [← hU]
  exact (Nat.le_div_iff_mul_le hden_lo).mpr (by rw [mul_comm]; exact hmul_lo')

private lemma band_mem_of_wheel {m A0 SA0 p3 p4 e3 e4 A B D E lo hi Uband C1 C2 C3 d : ℕ}
    {S : List ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (h34 : p3 < p4) (hp4o : p4 % 2 = 1)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hAD : B + D = A) (hA : 0 < A) (hE : 1 ≤ E)
    (hlo_gt5 : 5 < lo) (hlo_mod : lo % 30 = 0) (hlo_den : A < D * lo)
    (hlo_p3 : lo ≤ p3) (hp3_hi : p3 < hi) (hhi_cov : hi ≤ lo + 30 * 2 ^ d)
    (hm2 : m ^ 2 = A0 * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) = SA0 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hlE : 27 * B * (E - 1) * A0 ≤ 26 * A * E * SA0)
    (hup : A * (p3 - 1) * (p4 - 1) ≤ B * p3 * p4)
    (hU : A * (lo - 1) / (D * lo - A) = Uband)
    (hC1 : B * hi * Uband ≤ C1 * E)
    (hC2 : B * Uband ≤ C2 * lo ^ 2)
    (hC3 : B ≤ C3 * lo)
    (hwheel : wheelPow (checkBandOne A D (C1 + C2 + C3) S) d lo = true) :
    p3 ∈ S := by
  have hp4_le : p4 ≤ Uband := p4_le_Uband hp3 hp4 hAD hlo_den hlo_p3 hup hU
  have hC1' : B * p3 * p4 ≤ C1 * E := by
    have h1 : p3 * p4 ≤ hi * Uband := Nat.mul_le_mul (le_of_lt hp3_hi) hp4_le
    calc B * p3 * p4 = B * (p3 * p4) := by ring
      _ ≤ B * (hi * Uband) := Nat.mul_le_mul_left B h1
      _ = B * hi * Uband := by ring
      _ ≤ C1 * E := hC1
  have hC2' : B * p4 ≤ C2 * p3 ^ 2 := by
    calc B * p4 ≤ B * Uband := Nat.mul_le_mul_left B hp4_le
      _ ≤ C2 * lo ^ 2 := hC2
      _ ≤ C2 * p3 ^ 2 := Nat.mul_le_mul_left C2 (Nat.pow_le_pow_left hlo_p3 2)
  have hC3' : B * p3 ≤ C3 * p4 ^ 2 := by
    have h1 : lo * p3 ≤ p4 ^ 2 := by
      have : lo ≤ p4 := le_trans hlo_p3 (le_of_lt h34)
      calc lo * p3 ≤ p4 * p4 := Nat.mul_le_mul this (le_of_lt h34)
        _ = p4 ^ 2 := by ring
    calc B * p3 ≤ (C3 * lo) * p3 := Nat.mul_le_mul_right p3 hC3
      _ = C3 * (lo * p3) := by ring
      _ ≤ C3 * p4 ^ 2 := Nat.mul_le_mul_left C3 h1
  have hK := K_upper_bound hm0 hp3 hp4 he3 he4 hA hE hm2 hsig heq hlE hC1' hC2' hC3'
  have hchk := apply_wheelPow d lo p3 hwheel hp3 (lt_of_lt_of_le hlo_gt5 hlo_p3)
    hlo_mod hlo_p3 (lt_of_lt_of_le hp3_hi hhi_cov)
  have hden_p3 : A < D * p3 := lt_of_lt_of_le hlo_den (Nat.mul_le_mul_left D hlo_p3)
  exact mem_of_checkBandOne hp3 hp4 hp4o hAD hden_p3 hup hK hchk

private def checkUbLb (U V N D : ℕ) : Bool :=
  let num := 27 * V
  let prod := 26 * U
  if Nat.ble num prod then false
  else
    let den := num - prod
    let u0 := num / den
    let u := if Nat.beq (u0 % 2) 0 then u0 - 1 else u0
    if Nat.beq u 0 then false
    else Nat.ble (27 * D * u * u) (26 * N * (u * u + u + 1))

private lemma false_of_checkUbLb {U V N D p4 : ℕ}
    (hp4 : p4.Prime) (hp4o : p4 % 2 = 1)
    (hup : 27 * V * (p4 - 1) ≤ 26 * U * p4)
    (hlo : 26 * N * (p4 ^ 2 + p4 + 1) < 27 * D * p4 ^ 2)
    (hcheck : checkUbLb U V N D = true) : False := by
  unfold checkUbLb at hcheck
  dsimp only at hcheck
  set num := 27 * V
  set prod := 26 * U
  by_cases hle : num ≤ prod
  · have : Nat.ble num prod = true := Nat.ble_eq.mpr hle
    simp [this] at hcheck
  have hgt : prod < num := Nat.lt_of_not_ge hle
  have hle' : Nat.ble num prod = false := nat_ble_false hgt
  rw [hle'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  set den := num - prod
  have hden_pos : 0 < den := by omega
  have hmul : den * p4 ≤ num := by
    dsimp only [den]
    have hp4_1 : 1 ≤ p4 := hp4.one_le
    zify [hp4_1, hgt.le] at hup ⊢
    nlinarith only [hup]
  set u0 := num / den
  have hp4_le_u0 : p4 ≤ u0 := (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
  set u := if Nat.beq (u0 % 2) 0 then u0 - 1 else u0
  have hp4_le_u : p4 ≤ u := by
    dsimp only [u]
    split_ifs with hev
    · have := Nat.eq_of_beq_eq_true hev; omega
    · exact hp4_le_u0
  have hu_ne : Nat.beq u 0 = false := by
    by_contra h0
    simp only [Bool.not_eq_false] at h0
    simp [h0] at hcheck
  rw [hu_ne] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at hcheck
  have hle_u : 27 * D * u ^ 2 ≤ 26 * N * (u ^ 2 + u + 1) := by
    rw [show 27 * D * u ^ 2 = 27 * D * u * u by ring, show u ^ 2 = u * u by ring]
    exact hcheck
  have hq := quad_ratio_mono hp4_le_u
  have h1 : 26 * N * (u ^ 2 + u + 1) * p4 ^ 2 ≤ 26 * N * (p4 ^ 2 + p4 + 1) * u ^ 2 := by
    calc 26 * N * (u ^ 2 + u + 1) * p4 ^ 2
        = (26 * N) * ((u ^ 2 + u + 1) * p4 ^ 2) := by ring
      _ ≤ (26 * N) * (u ^ 2 * (p4 ^ 2 + p4 + 1)) := Nat.mul_le_mul_left _ hq
      _ = 26 * N * (p4 ^ 2 + p4 + 1) * u ^ 2 := by ring
  have h2 : 26 * N * (p4 ^ 2 + p4 + 1) * u ^ 2 < 27 * D * p4 ^ 2 * u ^ 2 :=
    Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp4.pos hp4_le_u) 2)
  have h3 : 26 * N * (u ^ 2 + u + 1) * p4 ^ 2 < 27 * D * u ^ 2 * p4 ^ 2 := by
    have : 27 * D * p4 ^ 2 * u ^ 2 = 27 * D * u ^ 2 * p4 ^ 2 := by ring
    exact lt_of_le_of_lt h1 (this ▸ h2)
  have h4 := Nat.lt_of_mul_lt_mul_right h3
  omega

private def expGe2Mod (p : ℕ) : Bool :=
  Nat.beq (p % 3) 1 || Nat.beq (p % 7) 2 || Nat.beq (p % 7) 4

private def p3Elim (U0 V0 N0 D0 p3 : ℕ) : Bool :=
  if hasSmallDiv p3 smallDivs then true
  else
    let k1 := p3 * p3
    let s1 := k1 + p3 + 1
    if checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * s1) (D0 * k1) then true
    else
      let k2 := k1 * k1
      let s2 := k2 + k1 * p3 + k1 + p3 + 1
      (expGe2Mod p3 || checkUbLb (U0 * s1) (V0 * k1) (N0 * s1) (D0 * k1)) &&
      checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * s2) (D0 * k2)

private lemma false_of_p3Elim {m A SA p3 p4 e3 e4 U0 V0 N0 D0 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp4o : p4 % 2 = 1)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hge2_3 : expGe2Mod p3 = true → 2 ≤ e3)
    (hA : 0 < A) (hU0 : 0 < U0) (hD0 : 0 < D0) (hV0 : V0 ≤ A)
    (hub0 : SA * V0 ≤ A * U0) (hlb0 : N0 * A ≤ D0 * SA)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hcheck : p3Elim U0 V0 N0 D0 p3 = true) : False := by
  unfold p3Elim at hcheck
  by_cases hdiv3 : hasSmallDiv p3 smallDivs = true
  · exact absurd hp3 (not_prime_of_hasSmallDiv hdiv3 smallDivs_ge2)
  have hdiv3' : hasSmallDiv p3 smallDivs = false := Bool.eq_false_iff.mpr hdiv3
  rw [hdiv3'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hk1 : p3 * p3 = p3 ^ 2 := by ring
  have hk2 : p3 ^ 2 * p3 ^ 2 = p3 ^ 4 := by ring
  have hk3 : p3 ^ 2 * p3 = p3 ^ 3 := by ring
  rw [hk1, hk2, hk3] at hcheck
  have hup_gen : 27 * (V0 * (p3 - 1)) * (p4 - 1) ≤ 26 * (U0 * p3) * p4 :=
    upper_ratio_3 hm0 hp3 hp4 he4 hA hU0 hV0 hp3.pos (sub_one_le_pow hp3 (by omega))
      hm2 hsig heq hub0 (sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3)
  have hlo_of : ∀ L3 D3 : ℕ, 0 < D3 →
      L3 * p3 ^ (2 * e3) ≤ D3 * sigma 1 (p3 ^ (2 * e3)) →
      26 * (N0 * L3) * (p4 ^ 2 + p4 + 1) < 27 * (D0 * D3) * p4 ^ 2 := by
    intro L3 D3 hD3 hL3
    by_contra hge
    have hDpos : 0 < D0 * D3 * p4 ^ 2 := Nat.mul_pos (Nat.mul_pos hD0 hD3) (pow_pos hp4.pos 2)
    exact elim_lower_3 hm0 hm2 hsig heq hlb0 hL3 (prime_pow_sigma_lower2 hp4 he4) hDpos
      (by linarith only [Nat.le_of_not_lt hge])
  have hlo1 := hlo_of (p3 ^ 2 + p3 + 1) (p3 ^ 2) (pow_pos hp3.pos 2) (prime_pow_sigma_lower2 hp3 he3)
  by_cases hfast : checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * (p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 2) = true
  · exact false_of_checkUbLb hp4 hp4o hup_gen hlo1 hfast
  have hfast' : checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * (p3 ^ 2 + p3 + 1)) (D0 * p3 ^ 2) = false :=
    Bool.eq_false_iff.mpr hfast
  simp only [hfast', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
  by_cases he3_1 : e3 = 1
  · rcases Bool.or_eq_true_iff.mp hcheck.1 with hmod | hchk1
    · have := hge2_3 hmod; omega
    · have hup1 : 27 * (V0 * p3 ^ 2) * (p4 - 1) ≤ 26 * (U0 * (p3 ^ 2 + p3 + 1)) * p4 :=
        upper_ratio_3 hm0 hp3 hp4 he4 hA hU0 hV0 (by positivity) (by rw [he3_1])
          hm2 hsig heq hub0 (prime_pow_sigma_ub1 hp3 he3_1)
      exact false_of_checkUbLb hp4 hp4o hup1 hlo1 hchk1
  · have he3_2 : 2 ≤ e3 := by omega
    have hlo2 := hlo_of (p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1) (p3 ^ 4) (pow_pos hp3.pos 4)
      (prime_pow_sigma_lower4 hp3 he3_2)
    exact false_of_checkUbLb hp4 hp4o hup_gen hlo2 hcheck.2

private lemma factor_m4 {m p1 p2 p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4}) :
    m ^ 2 = (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) ∧
    sigma 1 (m ^ 2) =
      (sigma 1 (p1 ^ (2 * m.factorization p1)) * sigma 1 (p2 ^ (2 * m.factorization p2))) *
      sigma 1 (p3 ^ (2 * m.factorization p3)) * sigma 1 (p4 ^ (2 * m.factorization p4)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
      Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2, mul_assoc]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 : p1 < p3 := h12.trans h23
  have h14 : p1 < p4 := h13.trans h34
  have h24 : p2 < p4 := h23.trans h34
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) *
        p4 ^ (2 * m.factorization p4)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _))
      (hcop hp1 hp4 h14 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4)) :=
    Nat.Coprime.mul_right (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3)) (p4 ^ (2 * m.factorization p4)) :=
    hcop hp3 hp4 h34 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime c3]

private lemma omega4_decompose {m : ℕ} (hcard : m.primeFactors.card = 4) :
    ∃ p1 p2 p3 p4 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 4 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, t⟩⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · have ht : t = [] := by
      rw [hL] at hlen; simp only [List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst ht
    rw [hL] at hnd0 hsorted
    have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
      (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
    have h23 : p2 < p3 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
    have h34 : p3 < p4 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
    have hmem : ∀ q, q ∈ ({p1, p2, p3, p4} : Finset ℕ) ↔ q ∈ m.primeFactors := by
      intro q
      have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4] := by
        rw [← hL, Finset.mem_sort (r := (· ≤ ·))]
      rw [hs]; simp [Finset.mem_insert, eq_comm]
    have hpf_eq : m.primeFactors = ({p1, p2, p3, p4} : Finset ℕ) :=
      Finset.ext fun q => (hmem q).symm
    have hpr : ∀ q ∈ ({p1, p2, p3, p4} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq),
       Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
    have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp)
    have h3 := hpr p3 (by simp); have h4 := hpr p4 (by simp)
    exact ⟨p1, p2, p3, p4, h12, h23, h34,
      h1.1, h2.1, h3.1, h4.1, h1.2, h2.2, h3.2, h4.2, hpf_eq⟩

-- Branch 1 (e1 = 2, e2 >= 5) decided tables
private abbrev U1b : ℕ := 277633039
private abbrev V1b : ℕ := 267352218
private abbrev N1b : ℕ := 2776330389999999999
private abbrev D1b : ℕ := 2673522180000000000

private lemma hb1_low_a : wheelPow (p3Elim U1b V1b N1b D1b) 6 141900 = true := by decide
private lemma hb1_low_b : wheelPow (p3Elim U1b V1b N1b D1b) 6 143820 = true := by decide
private lemma hb1_c1 : wheelPow (checkBandOne 3609254943 25436 938808 [146369]) 8 145740 = true := by decide
private lemma hb1_c2 : wheelPow (checkBandOne 3609254943 25436 313180 []) 9 153420 = true := by decide
private lemma hb1_c3 : wheelPow (checkBandOne 3609254943 25436 134251 []) 10 168780 = true := by decide
private lemma hb1_c4 : wheelPow (checkBandOne 3609254943 25436 62657 []) 10 199500 = true := by decide
private lemma hb1_c5 : wheelPow (checkBandOne 3609254943 25436 40865 []) 10 230220 = true := by decide
private lemma hb1_c6 : wheelPow (checkBandOne 3609254943 25436 30320 []) 10 260940 = true := by decide
private lemma hb1_s146369 : p3Elim U1b V1b N1b D1b 146369 = true := by decide

-- Branch 2 (e1 >= 5, e2 >= 5) decided tables
private abbrev U2a : ℕ := 165142614328661029
private abbrev V2a : ℕ := 159027334187475978
private abbrev N2a : ℕ := 1651426143286610289999999999
private abbrev D2a : ℕ := 1590273341874759780000000000

private abbrev U2b : ℕ := 10991
private abbrev V2b : ℕ := 10584
private abbrev N2b : ℕ := 1099099999999999999999999
private abbrev D2b : ℕ := 1058400000000000000000000

private lemma hb2a_low_a : wheelPow (p3Elim U2a V2a N2a D2a) 6 142890 = true := by decide
private lemma hb2a_low_b : wheelPow (p3Elim U2a V2a N2a D2a) 6 144810 = true := by decide
private lemma hb2b_low_a : wheelPow (p3Elim U2b V2b N2b D2b) 6 142890 = true := by decide
private lemma hb2b_low_b : wheelPow (p3Elim U2b V2b N2b D2b) 6 144810 = true := by decide
private lemma hb2_c1 : wheelPow (checkBandOne 142884 1 51 [147221]) 8 146730 = true := by decide
private lemma hb2_c2 : wheelPow (checkBandOne 142884 1 18 []) 9 154410 = true := by decide
private lemma hb2_c3 : wheelPow (checkBandOne 142884 1 9 [172283]) 10 169770 = true := by decide
private lemma hb2_c4 : wheelPow (checkBandOne 142884 1 5 []) 10 200490 = true := by decide
private lemma hb2_c5 : wheelPow (checkBandOne 142884 1 4 []) 10 231210 = true := by decide
private lemma hb2_c6 : wheelPow (checkBandOne 142884 1 4 []) 10 261930 = true := by decide
private lemma hb2a_s147221 : p3Elim U2a V2a N2a D2a 147221 = true := by decide
private lemma hb2a_s172283 : p3Elim U2a V2a N2a D2a 172283 = true := by decide
private lemma hb2b_s147221 : p3Elim U2b V2b N2b D2b 147221 = true := by decide
private lemma hb2b_s172283 : p3Elim U2b V2b N2b D2b 172283 = true := by decide

private lemma solve_branch1 {m p3 p4 e1 e2 e3 e4 : ℕ}
    (hm0 : m ≠ 0) (hp1 : (29 : ℕ).Prime) (hp2 : (379 : ℕ).Prime)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (h34 : p3 < p4)
    (he1_eq2 : e1 = 2) (he2_5 : 5 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hge2_3 : expGe2Mod p3 = true → 2 ≤ e3)
    (hm2 : m ^ 2 = (29 ^ (2 * e1) * 379 ^ (2 * e2)) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      (sigma 1 (29 ^ (2 * e1)) * sigma 1 (379 ^ (2 * e2))) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) : False := by
  have hA : 0 < 29 ^ (2 * e1) * 379 ^ (2 * e2) :=
    Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)
  have hub1 : sigma 1 (29 ^ (2 * e1)) * 707281 ≤ 29 ^ (2 * e1) * 732541 := by
    simpa using prime_pow_sigma_ub_exact hp1 he1_eq2 (v := 732541) (by norm_num)
  have hlb1 : 732541 * 29 ^ (2 * e1) ≤ 707281 * sigma 1 (29 ^ (2 * e1)) := by
    simpa using prime_pow_sigma_lb hp1 (by omega : 2 ≤ e1) (v := 732541) (by norm_num)
  have hub2 : sigma 1 (379 ^ (2 * e2)) * 378 ≤ 379 ^ (2 * e2) * 379 :=
    sigma_prime_pow_mul_sub_le 379 (2 * e2) hp2
  have hlb2 : 61311156725554872362568101 * 379 ^ (2 * e2) ≤
      61149385863482168213854201 * sigma 1 (379 ^ (2 * e2)) := by
    simpa using prime_pow_sigma_lb hp2 he2_5 (v := 61311156725554872362568101) (by norm_num)
  have hub0 : (sigma 1 (29 ^ (2 * e1)) * sigma 1 (379 ^ (2 * e2))) * V1b ≤
      (29 ^ (2 * e1) * 379 ^ (2 * e2)) * U1b := mul_ub hub1 hub2
  have hlb0_raw := mul_lb hlb1 hlb2
  have hlb0 : N1b * (29 ^ (2 * e1) * 379 ^ (2 * e2)) ≤
      D1b * (sigma 1 (29 ^ (2 * e1)) * sigma 1 (379 ^ (2 * e2))) :=
    lb_weaken (by decide) hlb0_raw (by decide)
  have hV0 : V1b ≤ 29 ^ (2 * e1) * 379 ^ (2 * e2) := by
    have h1 : 707281 ≤ 29 ^ (2 * e1) := by rw [he1_eq2]; norm_num
    have h2 : 378 ≤ 379 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
    exact Nat.mul_le_mul h1 h2
  have hup_raw : 27 * (V1b * (p3 - 1)) * (p4 - 1) ≤ 26 * (U1b * p3) * p4 :=
    upper_ratio_3 hm0 hp3 hp4 he4 hA (by decide) hV0 hp3.pos (sub_one_le_pow hp3 (by omega))
      hm2 hsig heq hub0 (sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3)
  have hup : 3609254943 * (p3 - 1) * (p4 - 1) ≤ 3609229507 * p3 * p4 := by
    linarith only [hup_raw]
  have hp3_lo0 : 141896 ≤ p3 :=
    p3_gt_of_lb hm0 hp3 hp4 he3 hm2 hsig heq hlb0 (by decide) (by decide)
  have hp3_lo : 141900 ≤ p3 := by
    by_contra hlt
    have : p3 = 141897 ∨ p3 = 141899 := by omega
    rcases this with rfl | rfl
    · exact absurd hp3 (by norm_num)
    · exact absurd hp3 (by norm_num)
  have hp3_hi : p3 < 283791 :=
    p3_lt_of_ab hp3 hp4 h34 hp3o hp4o hup (by decide) (by decide)
  have hlE : 27 * 3609229507 * (379 ^ 11 - 1) * (29 ^ (2 * e1) * 379 ^ (2 * e2)) ≤
      26 * 3609254943 * 379 ^ 11 * (sigma 1 (29 ^ (2 * e1)) * sigma 1 (379 ^ (2 * e2))) :=
    lb_weaken (by decide) hlb0_raw (by decide)
  by_cases h1 : p3 < 143820
  · exact false_of_p3Elim hm0 hp3 hp4 hp4o he3 he4 hge2_3 hA (by decide) (by decide) hV0
      hub0 hlb0 hm2 hsig heq (apply_wheelPow 6 141900 p3 hb1_low_a hp3 (by omega) (by decide) hp3_lo h1)
  by_cases h2 : p3 < 145740
  · exact false_of_p3Elim hm0 hp3 hp4 hp4o he3 he4 hge2_3 hA (by decide) (by decide) hV0
      hub0 hlb0 hm2 hsig heq (apply_wheelPow 6 143820 p3 hb1_low_b hp3 (by omega) (by decide) (by omega) h2)
  by_cases h3 : p3 < 153420
  · have hmem := band_mem_of_wheel (A := 3609254943) (B := 3609229507) (D := 25436)
      (E := 379 ^ 11) (lo := 145740) (hi := 153420) (Uband := 5379093)
      (C1 := 1) (C2 := 914042) (C3 := 24765) (d := 8)
      hm0 hp3 hp4 h34 hp4o he3 he4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) h3 (by decide)
      hm2 hsig heq hlE hup (by decide) (by decide) (by decide) (by decide) hb1_c1
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact false_of_p3Elim hm0 hp3 hp4 hp4o he3 he4 hge2_3 hA (by decide) (by decide) hV0
      hub0 hlb0 hm2 hsig heq hb1_s146369
  by_cases h4 : p3 < 168780
  · have hmem := band_mem_of_wheel (A := 3609254943) (B := 3609229507) (D := 25436)
      (E := 379 ^ 11) (lo := 153420) (hi := 168780) (Uband := 1888979)
      (C1 := 1) (C2 := 289653) (C3 := 23526) (d := 9)
      hm0 hp3 hp4 h34 hp4o he3 he4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) h4 (by decide)
      hm2 hsig heq hlE hup (by decide) (by decide) (by decide) (by decide) hb1_c2
    simp at hmem
  by_cases h5 : p3 < 199500
  · have hmem := band_mem_of_wheel (A := 3609254943) (B := 3609229507) (D := 25436)
      (E := 379 ^ 11) (lo := 168780) (hi := 199500) (Uband := 890811)
      (C1 := 1) (C2 := 112865) (C3 := 21385) (d := 10)
      hm0 hp3 hp4 h34 hp4o he3 he4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) h5 (by decide)
      hm2 hsig heq hlE hup (by decide) (by decide) (by decide) (by decide) hb1_c3
    simp at hmem
  by_cases h6 : p3 < 230220
  · have hmem := band_mem_of_wheel (A := 3609254943) (B := 3609229507) (D := 25436)
      (E := 379 ^ 11) (lo := 199500) (hi := 230220) (Uband := 491420)
      (C1 := 1) (C2 := 44564) (C3 := 18092) (d := 10)
      hm0 hp3 hp4 h34 hp4o he3 he4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) h6 (by decide)
      hm2 hsig heq hlE hup (by decide) (by decide) (by decide) (by decide) hb1_c4
    simp at hmem
  by_cases h7 : p3 < 260940
  · have hmem := band_mem_of_wheel (A := 3609254943) (B := 3609229507) (D := 25436)
      (E := 379 ^ 11) (lo := 230220) (hi := 260940) (Uband := 369852)
      (C1 := 1) (C2 := 25186) (C3 := 15678) (d := 10)
      hm0 hp3 hp4 h34 hp4o he3 he4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) h7 (by decide)
      hm2 hsig heq hlE hup (by decide) (by decide) (by decide) (by decide) hb1_c5
    simp at hmem
  · have hmem := band_mem_of_wheel (A := 3609254943) (B := 3609229507) (D := 25436)
      (E := 379 ^ 11) (lo := 260940) (hi := 283791) (Uband := 311027)
      (C1 := 1) (C2 := 16487) (C3 := 13832) (d := 10)
      hm0 hp3 hp4 h34 hp4o he3 he4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) hp3_hi (by decide)
      hm2 hsig heq hlE hup (by decide) (by decide) (by decide) (by decide) hb1_c6
    simp at hmem

private lemma solve_branch2_split {m p3 p4 e1 e2 e3 e4 : ℕ}
    (hm0 : m ≠ 0) (hp1 : (29 : ℕ).Prime) (hp2 : (379 : ℕ).Prime)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp4o : p4 % 2 = 1)
    (he1_5 : 5 ≤ e1) (he2_5 : 5 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hd1 : sigma 1 (29 ^ (2 * e1)) ∣ sigma 1 (m ^ 2))
    (hs67 : ¬ 67 ∣ sigma 1 (m ^ 2)) (hs521 : ¬ 521 ∣ sigma 1 (m ^ 2))
    (hge2_3 : expGe2Mod p3 = true → 2 ≤ e3)
    (hm2 : m ^ 2 = (29 ^ (2 * e1) * 379 ^ (2 * e2)) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      (sigma 1 (29 ^ (2 * e1)) * sigma 1 (379 ^ (2 * e2))) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hca : p3Elim U2a V2a N2a D2a p3 = true)
    (hcb : p3Elim U2b V2b N2b D2b p3 = true) : False := by
  have hA : 0 < 29 ^ (2 * e1) * 379 ^ (2 * e2) :=
    Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)
  have hub2 : sigma 1 (379 ^ (2 * e2)) * 378 ≤ 379 ^ (2 * e2) * 379 :=
    sigma_prime_pow_mul_sub_le 379 (2 * e2) hp2
  have hlb2 : 61311156725554872362568101 * 379 ^ (2 * e2) ≤
      61149385863482168213854201 * sigma 1 (379 ^ (2 * e2)) := by
    simpa using prime_pow_sigma_lb hp2 he2_5 (v := 61311156725554872362568101) (by norm_num)
  by_cases he1_eq5 : e1 = 5
  · have hub1 : sigma 1 (29 ^ (2 * e1)) * 420707233300201 ≤ 29 ^ (2 * e1) * 435732491632351 := by
      simpa using prime_pow_sigma_ub_exact hp1 he1_eq5 (v := 435732491632351) (by norm_num)
    have hlb1 : 435732491632351 * 29 ^ (2 * e1) ≤ 420707233300201 * sigma 1 (29 ^ (2 * e1)) := by
      simpa using prime_pow_sigma_lb hp1 he1_5 (v := 435732491632351) (by norm_num)
    have hub0 : (sigma 1 (29 ^ (2 * e1)) * sigma 1 (379 ^ (2 * e2))) * V2a ≤
        (29 ^ (2 * e1) * 379 ^ (2 * e2)) * U2a := mul_ub hub1 hub2
    have hlb0 : N2a * (29 ^ (2 * e1) * 379 ^ (2 * e2)) ≤
        D2a * (sigma 1 (29 ^ (2 * e1)) * sigma 1 (379 ^ (2 * e2))) :=
      lb_weaken (by decide) (mul_lb hlb1 hlb2) (by decide)
    have hV0 : V2a ≤ 29 ^ (2 * e1) * 379 ^ (2 * e2) := by
      have h1 : 420707233300201 ≤ 29 ^ (2 * e1) := by rw [he1_eq5]; norm_num
      have h2 : 378 ≤ 379 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
      exact Nat.mul_le_mul h1 h2
    exact false_of_p3Elim hm0 hp3 hp4 hp4o he3 he4 hge2_3 hA (by decide) (by decide) hV0
      hub0 hlb0 hm2 hsig heq hca
  · have he1_6 : 6 ≤ e1 := by omega
    have he1_7 : 7 ≤ e1 := force_exp_succ hp1 he1_6 hd1 hs521
      (v := 366451025462807221) (by norm_num) ⟨703360893402701, by norm_num⟩
    have he1_8 : 8 ≤ e1 := force_exp_succ hp1 he1_7 hd1 hs67
      (v := 308185312414220872891) (by norm_num) ⟨4599780782301804073, by norm_num⟩
    have hub1 : sigma 1 (29 ^ (2 * e1)) * 28 ≤ 29 ^ (2 * e1) * 29 :=
      sigma_prime_pow_mul_sub_le 29 (2 * e1) hp1
    have hlb1 : 259183847740359754101361 * 29 ^ (2 * e1) ≤
        250246473680347348787521 * sigma 1 (29 ^ (2 * e1)) := by
      simpa using prime_pow_sigma_lb hp1 he1_8 (v := 259183847740359754101361) (by norm_num)
    have hub0 : (sigma 1 (29 ^ (2 * e1)) * sigma 1 (379 ^ (2 * e2))) * V2b ≤
        (29 ^ (2 * e1) * 379 ^ (2 * e2)) * U2b := mul_ub hub1 hub2
    have hlb0 : N2b * (29 ^ (2 * e1) * 379 ^ (2 * e2)) ≤
        D2b * (sigma 1 (29 ^ (2 * e1)) * sigma 1 (379 ^ (2 * e2))) :=
      lb_weaken (by decide) (mul_lb hlb1 hlb2) (by decide)
    have hV0 : V2b ≤ 29 ^ (2 * e1) * 379 ^ (2 * e2) :=
      Nat.mul_le_mul (sub_one_le_pow hp1 (by omega)) (sub_one_le_pow hp2 (by omega))
    exact false_of_p3Elim hm0 hp3 hp4 hp4o he3 he4 hge2_3 hA (by decide) (by decide) hV0
      hub0 hlb0 hm2 hsig heq hcb

private lemma solve_branch2 {m p3 p4 e1 e2 e3 e4 : ℕ}
    (hm0 : m ≠ 0) (hp1 : (29 : ℕ).Prime) (hp2 : (379 : ℕ).Prime)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (h34 : p3 < p4)
    (he1_5 : 5 ≤ e1) (he2_5 : 5 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hd1 : sigma 1 (29 ^ (2 * e1)) ∣ sigma 1 (m ^ 2))
    (hs67 : ¬ 67 ∣ sigma 1 (m ^ 2)) (hs521 : ¬ 521 ∣ sigma 1 (m ^ 2))
    (hge2_3 : expGe2Mod p3 = true → 2 ≤ e3)
    (hm2 : m ^ 2 = (29 ^ (2 * e1) * 379 ^ (2 * e2)) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      (sigma 1 (29 ^ (2 * e1)) * sigma 1 (379 ^ (2 * e2))) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1) : False := by
  have hA : 0 < 29 ^ (2 * e1) * 379 ^ (2 * e2) :=
    Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)
  have hub1 : sigma 1 (29 ^ (2 * e1)) * 28 ≤ 29 ^ (2 * e1) * 29 :=
    sigma_prime_pow_mul_sub_le 29 (2 * e1) hp1
  have hlb1 : 435732491632351 * 29 ^ (2 * e1) ≤ 420707233300201 * sigma 1 (29 ^ (2 * e1)) := by
    simpa using prime_pow_sigma_lb hp1 he1_5 (v := 435732491632351) (by norm_num)
  have hub2 : sigma 1 (379 ^ (2 * e2)) * 378 ≤ 379 ^ (2 * e2) * 379 :=
    sigma_prime_pow_mul_sub_le 379 (2 * e2) hp2
  have hlb2 : 61311156725554872362568101 * 379 ^ (2 * e2) ≤
      61149385863482168213854201 * sigma 1 (379 ^ (2 * e2)) := by
    simpa using prime_pow_sigma_lb hp2 he2_5 (v := 61311156725554872362568101) (by norm_num)
  have hub0 : (sigma 1 (29 ^ (2 * e1)) * sigma 1 (379 ^ (2 * e2))) * V2b ≤
      (29 ^ (2 * e1) * 379 ^ (2 * e2)) * U2b := mul_ub hub1 hub2
  have hlb0_raw := mul_lb hlb1 hlb2
  have hV0 : V2b ≤ 29 ^ (2 * e1) * 379 ^ (2 * e2) :=
    Nat.mul_le_mul (sub_one_le_pow hp1 (by omega)) (sub_one_le_pow hp2 (by omega))
  have hup_raw : 27 * (V2b * (p3 - 1)) * (p4 - 1) ≤ 26 * (U2b * p3) * p4 :=
    upper_ratio_3 hm0 hp3 hp4 he4 hA (by decide) hV0 hp3.pos (sub_one_le_pow hp3 (by omega))
      hm2 hsig heq hub0 (sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3)
  have hup : 142884 * (p3 - 1) * (p4 - 1) ≤ 142883 * p3 * p4 := by
    linarith only [hup_raw]
  have hp3_lo0 : 142884 ≤ p3 :=
    p3_gt_of_lb hm0 hp3 hp4 he3 hm2 hsig heq hlb0_raw (by decide) (by decide)
  have hp3_lo : 142890 ≤ p3 := by
    by_contra hlt
    have : p3 = 142885 ∨ p3 = 142887 ∨ p3 = 142889 := by omega
    rcases this with rfl | rfl | rfl
    · exact absurd hp3 (by norm_num)
    · exact absurd hp3 (by norm_num)
    · exact absurd hp3 (by norm_num)
  have hp3_hi : p3 < 285767 :=
    p3_lt_of_ab hp3 hp4 h34 hp3o hp4o hup (by decide) (by decide)
  have hlE : 27 * 142883 * (10 ^ 16 - 1) * (29 ^ (2 * e1) * 379 ^ (2 * e2)) ≤
      26 * 142884 * 10 ^ 16 * (sigma 1 (29 ^ (2 * e1)) * sigma 1 (379 ^ (2 * e2))) :=
    lb_weaken (by decide) hlb0_raw (by decide)
  by_cases h1 : p3 < 144810
  · exact solve_branch2_split hm0 hp1 hp2 hp3 hp4 hp4o he1_5 he2_5 he3 he4 hd1 hs67 hs521
      hge2_3 hm2 hsig heq
      (apply_wheelPow 6 142890 p3 hb2a_low_a hp3 (by omega) (by decide) hp3_lo h1)
      (apply_wheelPow 6 142890 p3 hb2b_low_a hp3 (by omega) (by decide) hp3_lo h1)
  by_cases h2 : p3 < 146730
  · exact solve_branch2_split hm0 hp1 hp2 hp3 hp4 hp4o he1_5 he2_5 he3 he4 hd1 hs67 hs521
      hge2_3 hm2 hsig heq
      (apply_wheelPow 6 144810 p3 hb2a_low_b hp3 (by omega) (by decide) (by omega) h2)
      (apply_wheelPow 6 144810 p3 hb2b_low_b hp3 (by omega) (by decide) (by omega) h2)
  by_cases h3 : p3 < 154410
  · have hmem := band_mem_of_wheel (A := 142884) (B := 142883) (D := 1)
      (E := 10 ^ 16) (lo := 146730) (hi := 154410) (Uband := 5451176)
      (C1 := 13) (C2 := 37) (C3 := 1) (d := 8)
      hm0 hp3 hp4 h34 hp4o he3 he4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) h3 (by decide)
      hm2 hsig heq hlE hup (by decide) (by decide) (by decide) (by decide) hb2_c1
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact solve_branch2_split hm0 hp1 hp2 hp3 hp4 hp4o he1_5 he2_5 he3 he4 hd1 hs67 hs521
      hge2_3 hm2 hsig heq hb2a_s147221 hb2b_s147221
  by_cases h4 : p3 < 169770
  · have hmem := band_mem_of_wheel (A := 142884) (B := 142883) (D := 1)
      (E := 10 ^ 16) (lo := 154410) (hi := 169770) (Uband := 1914157)
      (C1 := 5) (C2 := 12) (C3 := 1) (d := 9)
      hm0 hp3 hp4 h34 hp4o he3 he4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) h4 (by decide)
      hm2 hsig heq hlE hup (by decide) (by decide) (by decide) (by decide) hb2_c2
    simp at hmem
  by_cases h5 : p3 < 200490
  · have hmem := band_mem_of_wheel (A := 142884) (B := 142883) (D := 1)
      (E := 10 ^ 16) (lo := 169770) (hi := 200490) (Uband := 902226)
      (C1 := 3) (C2 := 5) (C3 := 1) (d := 10)
      hm0 hp3 hp4 h34 hp4o he3 he4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) h5 (by decide)
      hm2 hsig heq hlE hup (by decide) (by decide) (by decide) (by decide) hb2_c3
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact solve_branch2_split hm0 hp1 hp2 hp3 hp4 hp4o he1_5 he2_5 he3 he4 hd1 hs67 hs521
      hge2_3 hm2 hsig heq hb2a_s172283 hb2b_s172283
  by_cases h6 : p3 < 231210
  · have hmem := band_mem_of_wheel (A := 142884) (B := 142883) (D := 1)
      (E := 10 ^ 16) (lo := 200490) (hi := 231210) (Uband := 497286)
      (C1 := 2) (C2 := 2) (C3 := 1) (d := 10)
      hm0 hp3 hp4 h34 hp4o he3 he4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) h6 (by decide)
      hm2 hsig heq hlE hup (by decide) (by decide) (by decide) (by decide) hb2_c4
    simp at hmem
  by_cases h7 : p3 < 261930
  · have hmem := band_mem_of_wheel (A := 142884) (B := 142883) (D := 1)
      (E := 10 ^ 16) (lo := 231210) (hi := 261930) (Uband := 374024)
      (C1 := 2) (C2 := 1) (C3 := 1) (d := 10)
      hm0 hp3 hp4 h34 hp4o he3 he4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) h7 (by decide)
      hm2 hsig heq hlE hup (by decide) (by decide) (by decide) (by decide) hb2_c5
    simp at hmem
  · have hmem := band_mem_of_wheel (A := 142884) (B := 142883) (D := 1)
      (E := 10 ^ 16) (lo := 261930) (hi := 285767) (Uband := 314378)
      (C1 := 2) (C2 := 1) (C3 := 1) (d := 10)
      hm0 hp3 hp4 h34 hp4o he3 he4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) hp3_hi (by decide)
      hm2 hsig heq hlE hup (by decide) (by decide) (by decide) (by decide) hb2_c6
    simp at hmem

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro m hodd hc4 h29d h841d hge_band hq_hi hm3 hm7 hs_e
    hs3 _hs5 hs7 _hs17 _hs19 _hs29 _hs31 hs41 _hs43 _hs53 hs67 _h13 _h4 heq_raw
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := by omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, h27m, hsig_ge] at heq_raw ⊢
    linarith only [heq_raw]
  obtain ⟨p1, p2, p3, p4, h12, h23, h34, hp1, hp2, hp3, hp4, h1d, h2d, h3d, h4d, hpf⟩ :=
    omega4_decompose hc4
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp3_o := hodd_p hp3 h3d
  have hp4_o := hodd_p hp4 h4d
  have hp1_eq : p1 = 29 := by
    have hmem : 29 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h29d, hm0⟩
    rw [hpf] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hle : p1 ≤ 29 := by rcases hmem with rfl | rfl | rfl | rfl <;> omega
    rcases hge_band p1 hp1 h1d with h | h
    · exact h
    · omega
  subst hp1_eq
  have hp2_lo : 379 ≤ p2 := by
    rcases hge_band p2 hp2 h2d with h | h
    · omega
    · exact h
  have hp2_hi : p2 ≤ 379 := by
    obtain ⟨q, hqp, hqd, hq29, hqhi⟩ := hq_hi
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    · exact absurd rfl hq29
    · exact hqhi
    · omega
    · omega
  have hp2_eq : p2 = 379 := by omega
  subst hp2_eq
  have ⟨hm2, hsig⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have he1_2 : 2 ≤ m.factorization 29 := by
    have hpow : 29 ^ 2 ∣ m := by simpa using h841d
    exact (hp1.pow_dvd_iff_le_factorization hm0).mp hpow
  have he2_2 : 2 ≤ m.factorization 379 := by
    have hpow : 379 ^ 2 ∣ m := hm3 379 hp2 h2d (by decide)
    exact (hp2.pow_dvd_iff_le_factorization hm0).mp hpow
  have he3_1 : 1 ≤ m.factorization p3 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp3, h3d, hm0⟩))
  have he4_1 : 1 ≤ m.factorization p4 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp4, h4d, hm0⟩))
  have hd1 : sigma 1 (29 ^ (2 * m.factorization 29)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hd2 : sigma 1 (379 ^ (2 * m.factorization 379)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have he2_3 : 3 ≤ m.factorization 379 := force_exp_succ hp2 he2_2 hd2 hs41
    (v := 20687320841) (by norm_num) ⟨504568801, by norm_num⟩
  have he2_4 : 4 ≤ m.factorization 379 := force_exp_succ hp2 he2_3 hd2 hs7
    (v := 2971547452922461) (by norm_num) ⟨424506778988923, by norm_num⟩
  have he2_5 : 5 ≤ m.factorization 379 := force_exp_succ hp2 he2_4 hd2 hs3
    (v := 426836047685235220881) (by norm_num) ⟨142278682561745073627, by norm_num⟩
  have hge2_3 : expGe2Mod p3 = true → 2 ≤ m.factorization p3 := by
    intro hmod
    simp only [expGe2Mod, Bool.or_eq_true] at hmod
    have hsq : p3 ^ 2 ∣ m := by
      rcases hmod with (h3 | h72) | h74
      · exact hm3 p3 hp3 h3d (Nat.eq_of_beq_eq_true h3)
      · exact hm7 p3 hp3 h3d (Or.inl (Nat.eq_of_beq_eq_true h72))
      · exact hm7 p3 hp3 h3d (Or.inr (Nat.eq_of_beq_eq_true h74))
    exact (hp3.pow_dvd_iff_le_factorization hm0).mp hsq
  by_cases he1_eq2 : m.factorization 29 = 2
  · exact solve_branch1 hm0 hp1 hp2 hp3 hp4 hp3_o hp4_o h34 he1_eq2 he2_5 he3_1 he4_1
      hge2_3 hm2 hsig heq
  · have he1_3 : 3 ≤ m.factorization 29 := by omega
    have he1_4 : 4 ≤ m.factorization 29 := force_exp_succ hp1 he1_3 hd1 hs7
      (v := 616067011) (by norm_num) ⟨88009573, by norm_num⟩
    have he1_5 : 5 ≤ m.factorization 29 := force_exp_succ hp1 he1_4 hd1 hs67
      (v := 518112356281) (by norm_num) ⟨7733020243, by norm_num⟩
    have h3_521 : (3 : ZMod 521) ^ ((521 - 1) / 2) ≠ 1 := by
      change (3 : ZMod 521) ^ 260 ≠ 1
      have h4 : (3 : ZMod 521) ^ 4 = 81 := by decide
      have h8 : (3 : ZMod 521) ^ 8 = 309 := by
        rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, h4]; decide
      have h16 : (3 : ZMod 521) ^ 16 = 138 := by
        rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, h8]; decide
      have h32 : (3 : ZMod 521) ^ 32 = 288 := by
        rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, h16]; decide
      have h64 : (3 : ZMod 521) ^ 64 = 105 := by
        rw [show (64 : ℕ) = 32 + 32 by rfl, pow_add, h32]; decide
      have h128 : (3 : ZMod 521) ^ 128 = 84 := by
        rw [show (128 : ℕ) = 64 + 64 by rfl, pow_add, h64]; decide
      have h256 : (3 : ZMod 521) ^ 256 = 283 := by
        rw [show (256 : ℕ) = 128 + 128 by rfl, pow_add, h128]; decide
      rw [show (260 : ℕ) = 256 + 4 by rfl, pow_add, h256, h4]
      decide
    have hs521 : ¬ 521 ∣ sigma 1 (m ^ 2) :=
      hs_e 521 (by norm_num) (by decide) h3_521
    exact solve_branch2 hm0 hp1 hp2 hp3 hp4 hp3_o hp4_o h34 he1_5 he2_5 he3_1 he4_1
      hd1 hs67 hs521 hge2_3 hm2 hsig heq
