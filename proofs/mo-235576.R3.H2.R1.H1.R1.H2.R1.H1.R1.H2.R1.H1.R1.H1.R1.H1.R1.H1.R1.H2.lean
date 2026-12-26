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
  have hm2_pos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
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

private lemma not_prime_of_mod_zero {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d < n) (hmod : n % d = 0) :
    ¬ n.Prime := by
  intro hp
  have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private def hasSmallDivP3 (n : ℕ) : Bool :=
  decide (73 < n) &&
    (n % 3 == 0 || n % 5 == 0 || n % 7 == 0 || n % 11 == 0 || n % 13 == 0 ||
     n % 17 == 0 || n % 19 == 0 || n % 23 == 0 || n % 29 == 0 || n % 31 == 0 ||
     n % 37 == 0 || n % 41 == 0 || n % 43 == 0 || n % 47 == 0 || n % 53 == 0 ||
     n % 59 == 0 || n % 61 == 0 || n % 67 == 0 || n % 71 == 0 || n % 73 == 0)

private lemma not_prime_of_hasSmallDivP3 {n : ℕ} (h : hasSmallDivP3 n = true) : ¬ n.Prime := by
  unfold hasSmallDivP3 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨hlt, hmod⟩
  rcases hmod with (((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    exact not_prime_of_mod_zero (by omega) (by omega) h

private def hasSmallDivP4 (n : ℕ) : Bool :=
  decide (23 < n) &&
    (n % 3 == 0 || n % 5 == 0 || n % 7 == 0 || n % 11 == 0 ||
     n % 13 == 0 || n % 17 == 0 || n % 19 == 0 || n % 23 == 0)

private lemma not_prime_of_hasSmallDivP4 {n : ℕ} (h : hasSmallDivP4 n = true) : ¬ n.Prime := by
  unfold hasSmallDivP4 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨hlt, hmod⟩
  rcases hmod with (((((((h | h) | h) | h) | h) | h) | h) | h) <;>
    exact not_prime_of_mod_zero (by omega) (by omega) h

private def checkUbLb (U V N D : ℕ) : Bool :=
  let num := 27 * V
  let prod := 26 * U
  if num ≤ prod then false
  else
    let den := num - prod
    let u0 := num / den
    let u := if u0 % 2 == 0 then u0 - 1 else u0
    if u == 0 then false
    else if decide (27 * D * u ^ 2 ≤ 26 * N * (u ^ 2 + u + 1)) then true
    else if hasSmallDivP4 u && decide (2 < u) &&
            decide (27 * D * (u - 2) ^ 2 ≤ 26 * N * ((u - 2) ^ 2 + (u - 2) + 1)) then true
    else false

private lemma false_of_checkUbLb {U V N D p4 : ℕ}
    (hp4 : p4.Prime) (hp4o : p4 % 2 = 1)
    (hup : 27 * V * (p4 - 1) ≤ 26 * U * p4)
    (hlo : 26 * N * (p4 ^ 2 + p4 + 1) < 27 * D * p4 ^ 2)
    (hcheck : checkUbLb U V N D = true) : False := by
  unfold checkUbLb at hcheck
  set num := 27 * V
  set prod := 26 * U
  by_cases hle : num ≤ prod
  · simp [hle] at hcheck
  simp only [hle, ↓reduceIte] at hcheck
  have hgt : prod < num := Nat.lt_of_not_ge hle
  set den := num - prod
  have hden_pos : 0 < den := by omega
  have hmul : den * p4 ≤ num := by
    have hp4_1 : 1 ≤ p4 := hp4.one_le
    have hmul' : (num - prod) * p4 ≤ num := by
      zify [hp4_1, hgt.le] at hup ⊢
      nlinarith only [hup]
    exact hmul'
  set u0 := num / den
  have hp4_le_u0 : p4 ≤ u0 := (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
  set u := if u0 % 2 == 0 then u0 - 1 else u0
  have hp4_le_u : p4 ≤ u := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev; omega
    · exact hp4_le_u0
  have hu_odd : u % 2 = 1 := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev
      have : 1 ≤ u0 := le_trans hp4.one_le hp4_le_u0
      omega
    · simp only [beq_iff_eq] at hev; omega
  have hu_ne : (u == 0) = false := by
    by_contra h0
    simp only [Bool.not_eq_false] at h0
    simp [h0] at hcheck
  simp only [hu_ne, Bool.false_eq_true, ↓reduceIte] at hcheck
  have hmono_fail : ∀ w : ℕ, p4 ≤ w → ¬ (27 * D * w ^ 2 ≤ 26 * N * (w ^ 2 + w + 1)) := by
    intro w hpw
    apply not_le_of_gt
    have hq := quad_ratio_mono hpw
    have h1 : 26 * N * (w ^ 2 + w + 1) * p4 ^ 2 ≤ 26 * N * (p4 ^ 2 + p4 + 1) * w ^ 2 := by
      calc 26 * N * (w ^ 2 + w + 1) * p4 ^ 2
          = (26 * N) * ((w ^ 2 + w + 1) * p4 ^ 2) := by ring
        _ ≤ (26 * N) * (w ^ 2 * (p4 ^ 2 + p4 + 1)) := Nat.mul_le_mul_left _ hq
        _ = 26 * N * (p4 ^ 2 + p4 + 1) * w ^ 2 := by ring
    have h2 : 26 * N * (p4 ^ 2 + p4 + 1) * w ^ 2 < 27 * D * p4 ^ 2 * w ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp4.pos hpw) 2)
    have h3 : 26 * N * (w ^ 2 + w + 1) * p4 ^ 2 < 27 * D * w ^ 2 * p4 ^ 2 := by
      have : 27 * D * p4 ^ 2 * w ^ 2 = 27 * D * w ^ 2 * p4 ^ 2 := by ring
      exact lt_of_le_of_lt h1 (this ▸ h2)
    exact Nat.lt_of_mul_lt_mul_right h3
  have hfail_u : decide (27 * D * u ^ 2 ≤ 26 * N * (u ^ 2 + u + 1)) = false :=
    decide_eq_false (hmono_fail u hp4_le_u)
  rw [hfail_u] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hcond : (hasSmallDivP4 u && decide (2 < u) &&
      decide (27 * D * (u - 2) ^ 2 ≤ 26 * N * ((u - 2) ^ 2 + (u - 2) + 1))) = true := by
    by_contra hf
    simp only [Bool.not_eq_true] at hf
    rw [hf] at hcheck
    simp at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hdiv4, h2u⟩, hlb2⟩
  have hne_u : p4 ≠ u := fun h => not_prime_of_hasSmallDivP4 hdiv4 (h ▸ hp4)
  have hp4_le_u2 : p4 ≤ u - 2 := by omega
  exact hmono_fail (u - 2) hp4_le_u2 hlb2

private def p3Elim (U0 V0 N0 D0 p3 : ℕ) : Bool :=
  if hasSmallDivP3 p3 then true
  else
    let s1 := p3 ^ 2 + p3 + 1
    let k1 := p3 ^ 2
    if checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * s1) (D0 * k1) then true
    else
      let s2 := p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1
      let k2 := p3 ^ 4
      checkUbLb (U0 * s1) (V0 * k1) (N0 * s1) (D0 * k1) &&
      checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * s2) (D0 * k2)

private lemma false_of_p3Elim {m A SA p3 p4 e3 e4 U0 V0 N0 D0 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp4o : p4 % 2 = 1)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hA : 0 < A) (hU0 : 0 < U0) (hD0 : 0 < D0) (hV0 : V0 ≤ A)
    (hub0 : SA * V0 ≤ A * U0) (hlb0 : N0 * A ≤ D0 * SA)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hcheck : p3Elim U0 V0 N0 D0 p3 = true) : False := by
  unfold p3Elim at hcheck
  by_cases hdiv3 : hasSmallDivP3 p3 = true
  · exact absurd hp3 (not_prime_of_hasSmallDivP3 hdiv3)
  have hdiv3' : hasSmallDivP3 p3 = false := Bool.eq_false_iff.mpr hdiv3
  rw [hdiv3'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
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
  · have hup1 : 27 * (V0 * p3 ^ 2) * (p4 - 1) ≤ 26 * (U0 * (p3 ^ 2 + p3 + 1)) * p4 :=
      upper_ratio_3 hm0 hp3 hp4 he4 hA hU0 hV0 (by positivity) (by rw [he3_1])
        hm2 hsig heq hub0 (prime_pow_sigma_ub1 hp3 he3_1)
    exact false_of_checkUbLb hp4 hp4o hup1 hlo1 hcheck.1
  · have he3_2 : 2 ≤ e3 := by omega
    have hlo2 := hlo_of (p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1) (p3 ^ 4) (pow_pos hp3.pos 4)
      (prime_pow_sigma_lower4 hp3 he3_2)
    exact false_of_checkUbLb hp4 hp4o hup_gen hlo2 hcheck.2

private def allOdd (f : ℕ → Bool) (hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < hi then f lo else true
  | d + 1, lo =>
    if hi ≤ lo then true
    else allOdd f hi d lo && allOdd f hi d (lo + 2 ^ (d + 1))

private lemma allOdd_split2 {f : ℕ → Bool} {hi d lo : ℕ}
    (h1 : allOdd f hi d lo = true) (h2 : allOdd f hi d (lo + 2 ^ (d + 1)) = true) :
    allOdd f hi (d + 1) lo = true := by
  unfold allOdd
  split_ifs <;> simp [h1, h2]

private lemma apply_of_allOdd {f : ℕ → Bool} {hi : ℕ} :
    ∀ (d lo x : ℕ), allOdd f hi d lo = true →
      lo ≤ x → x < lo + 2 ^ (d + 1) → lo % 2 = x % 2 → x < hi →
      f x = true := by
  intro d
  induction d with
  | zero =>
    intro lo x h hlo hpow hpar hhi
    have heq : x = lo := by omega
    subst heq
    simp only [allOdd, hhi, ↓reduceIte] at h
    exact h
  | succ d ih =>
    intro lo x h hlo hpow hpar hhi
    have hnot : ¬ hi ≤ lo := by omega
    simp only [allOdd, hnot, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : x < lo + 2 ^ (d + 1)
    · exact ih lo x h.1 hlo hlt hpar hhi
    · have hpow' : x < (lo + 2 ^ (d + 1)) + 2 ^ (d + 1) := by
        have : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
        omega
      have hpar' : (lo + 2 ^ (d + 1)) % 2 = x % 2 := by
        have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      exact ih (lo + 2 ^ (d + 1)) x h.2 (by omega) hpow' hpar' hhi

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

private lemma p3_lt_of_ub {U0 V0 p3 p4 B : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h34 : p3 < p4) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1)
    (hup : 27 * (V0 * (p3 - 1)) * (p4 - 1) ≤ 26 * (U0 * p3) * p4)
    (hB : 2 ≤ B)
    (hfail : 26 * U0 * B * (B + 2) < 27 * V0 * (B - 1) * (B + 1)) :
    p3 < B := by
  by_contra hge
  have hp3B : B ≤ p3 := by omega
  have hp4B : B + 2 ≤ p4 := by omega
  have r1 : (B - 1) * p3 ≤ B * (p3 - 1) := by
    zify [show 1 ≤ B by omega, hp3.one_le]; nlinarith
  have r2 : (B + 1) * p4 ≤ (B + 2) * (p4 - 1) := by
    zify [hp4.one_le]; nlinarith
  have r12 : (B - 1) * (B + 1) * (p3 * p4) ≤ B * (B + 2) * ((p3 - 1) * (p4 - 1)) := by
    have h := Nat.mul_le_mul r1 r2; linarith only [h]
  have h1 : 27 * V0 * (B - 1) * (B + 1) * (p3 * p4) ≤
      27 * V0 * B * (B + 2) * ((p3 - 1) * (p4 - 1)) := by
    have := Nat.mul_le_mul_left (27 * V0) r12; linarith only [this]
  have h2 : 27 * V0 * B * (B + 2) * ((p3 - 1) * (p4 - 1)) ≤
      26 * U0 * B * (B + 2) * (p3 * p4) := by
    have := Nat.mul_le_mul_left (B * (B + 2)) hup; linarith only [this]
  have h3 : 26 * U0 * B * (B + 2) * (p3 * p4) <
      27 * V0 * (B - 1) * (B + 1) * (p3 * p4) :=
    Nat.mul_lt_mul_of_pos_right hfail (Nat.mul_pos hp3.pos hp4.pos)
  linarith only [h1, h2, h3]

private lemma false_of_range {f : ℕ → Bool} {m A SA p3 p4 e3 e4 U0 V0 N0 D0 B_lo lo hi d : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (h34 : p3 < p4)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hA : 0 < A) (hU0 : 0 < U0) (hD0 : 0 < D0) (hV0 : V0 ≤ A)
    (hub0 : SA * V0 ≤ A * U0) (hlb0 : N0 * A ≤ D0 * SA)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hBpos : 0 < B_lo)
    (hBfail : 27 * D0 * B_lo ^ 2 ≤ 26 * N0 * (B_lo ^ 2 + B_lo + 1))
    (hlo_odd : lo % 2 = 1) (hlo_le : lo ≤ B_lo + 2)
    (hhi2 : 2 ≤ hi) (hhi_fail : 26 * U0 * hi * (hi + 2) < 27 * V0 * (hi - 1) * (hi + 1))
    (hcov : hi ≤ lo + 2 ^ (d + 1))
    (hall : allOdd f hi d lo = true)
    (hf : f p3 = true → False) : False := by
  have hDpos : 0 < D0 * B_lo ^ 2 * 1 := by simpa using Nat.mul_pos hD0 (pow_pos hBpos 2)
  have hB_le : B_lo + 1 ≤ p3 :=
    p3_gt_of_lb hm0 hp3 hp4 he3 hm2 hsig heq hlb0 hDpos (by linarith only [hBfail])
  have hlo_p3 : lo ≤ p3 := by omega
  have hup_gen : 27 * (V0 * (p3 - 1)) * (p4 - 1) ≤ 26 * (U0 * p3) * p4 :=
    upper_ratio_3 hm0 hp3 hp4 he4 hA hU0 hV0 hp3.pos (sub_one_le_pow hp3 (by omega))
      hm2 hsig heq hub0 (sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3)
  have hhi_p3 := p3_lt_of_ub hp3 hp4 h34 hp3o hp4o hup_gen hhi2 hhi_fail
  exact hf (apply_of_allOdd d lo p3 hall hlo_p3 (lt_of_lt_of_le hhi_p3 hcov) (by omega) hhi_p3)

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
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3, Finset.prod_singleton] at hfac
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
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)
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

private def p3Elim2 (U0 V0 N0 D0 Ua Va Na Da Ub Vb Nb Db p3 : ℕ) : Bool :=
  p3Elim U0 V0 N0 D0 p3 || (p3Elim Ua Va Na Da p3 && p3Elim Ub Vb Nb Db p3)

private def p3Elim3 (U0 V0 N0 D0 Ua Va Na Da Ub Vb Nb Db Uc Vc Nc Dc p3 : ℕ) : Bool :=
  p3Elim U0 V0 N0 D0 p3 ||
    (p3Elim Ua Va Na Da p3 && p3Elim Ub Vb Nb Db p3 && p3Elim Uc Vc Nc Dc p3)

private def f_2_383_1 : ℕ → Bool :=
  p3Elim (732541 * 147073) (707281 * 146689) (732541 * 147073) (707281 * 146689)

private def f_2_383_2 : ℕ → Bool :=
  p3Elim2
    (732541 * 383) (707281 * 382) (732541 * 21573991681) (707281 * 21517662721)
    (732541 * 21573991681) (707281 * 21517662721) (732541 * 21573991681) (707281 * 21517662721)
    (732541 * 383) (707281 * 382) (732541 * 464221876537474152961) (707281 * 463009808974713123841)

private def f_2_389 : ℕ → Bool :=
  p3Elim2
    (732541 * 389) (707281 * 388) (732541 * 22957060621) (707281 * 22898045041)
    (732541 * 22957060621) (707281 * 22898045041) (732541 * 22957060621) (707281 * 22898045041)
    (732541 * 389) (707281 * 388) (732541 * 79545183674814239059370551) (707281 * 79340697341459960809860601)

private def f_2_397 : ℕ → Bool :=
  p3Elim2
    (732541 * 397) (707281 * 396) (732541 * 24903325661) (707281 * 24840596881)
    (732541 * 24903325661) (707281 * 24840596881) (732541 * 24903325661) (707281 * 24840596881)
    (732541 * 397) (707281 * 396) (732541 * 15366727926360888685355234503381) (707281 * 15328020803120684935518067665841)

private def f_5_383_1 : ℕ → Bool :=
  p3Elim2
    (29 * 147073) (28 * 146689) (435732491632351 * 147073) (420707233300201 * 146689)
    (435732491632351 * 147073) (420707233300201 * 146689) (435732491632351 * 147073) (420707233300201 * 146689)
    (29 * 147073) (28 * 146689) (259183847740359754101361 * 147073) (250246473680347348787521 * 146689)

private def f_5_383_2 : ℕ → Bool :=
  p3Elim2
    (29 * 383) (28 * 382) (435732491632351 * 21573991681) (420707233300201 * 21517662721)
    (29 * 21573991681) (28 * 21517662721) (435732491632351 * 21573991681) (420707233300201 * 21517662721)
    (29 * 383) (28 * 382) (435732491632351 * 464221876537474152961) (420707233300201 * 463009808974713123841)

private def f_5_389 : ℕ → Bool :=
  p3Elim2
    (29 * 389) (28 * 388) (435732491632351 * 22957060621) (420707233300201 * 22898045041)
    (29 * 22957060621) (28 * 22898045041) (435732491632351 * 22957060621) (420707233300201 * 22898045041)
    (29 * 389) (28 * 388) (435732491632351 * 79545183674814239059370551) (420707233300201 * 79340697341459960809860601)

private def f_5_397 : ℕ → Bool :=
  p3Elim3
    (29 * 397) (28 * 396) (435732491632351 * 24903325661) (420707233300201 * 24840596881)
    (435732491632351 * 24903325661) (420707233300201 * 24840596881) (435732491632351 * 24903325661) (420707233300201 * 24840596881)
    (29 * 24903325661) (28 * 24840596881) (259183847740359754101361 * 24903325661) (250246473680347348787521 * 24840596881)
    (29 * 397) (28 * 396) (435732491632351 * 15366727926360888685355234503381) (420707233300201 * 15328020803120684935518067665841)

private lemma c_2_383_1_a : allOdd f_2_383_1 57647 12 28825 = true := by decide
private lemma c_2_383_1_b : allOdd f_2_383_1 57647 12 37017 = true := by decide
private lemma c_2_383_1_c : allOdd f_2_383_1 57647 12 45209 = true := by decide
private lemma c_2_383_1_d : allOdd f_2_383_1 57647 12 53401 = true := by decide

private lemma c_2_383_2_a : allOdd f_2_383_2 57677 12 28839 = true := by decide
private lemma c_2_383_2_b : allOdd f_2_383_2 57677 12 37031 = true := by decide
private lemma c_2_383_2_c : allOdd f_2_383_2 57677 12 45223 = true := by decide
private lemma c_2_383_2_d : allOdd f_2_383_2 57677 12 53415 = true := by decide

private lemma c_2_389_a : allOdd f_2_389 26648 12 13325 = true := by decide
private lemma c_2_389_b : allOdd f_2_389 26648 12 21517 = true := by decide

private lemma c_2_397 : allOdd f_2_397 15750 12 7877 = true := by decide

private lemma c_5_383_1_a : allOdd f_5_383_1 57728 12 28865 = true := by decide
private lemma c_5_383_1_b : allOdd f_5_383_1 57728 12 37057 = true := by decide
private lemma c_5_383_1_c : allOdd f_5_383_1 57728 12 45249 = true := by decide
private lemma c_5_383_1_d : allOdd f_5_383_1 57728 12 53441 = true := by decide

private lemma c_5_383_2_a : allOdd f_5_383_2 57758 12 28881 = true := by decide
private lemma c_5_383_2_b : allOdd f_5_383_2 57758 12 37073 = true := by decide
private lemma c_5_383_2_c : allOdd f_5_383_2 57758 12 45265 = true := by decide
private lemma c_5_383_2_d : allOdd f_5_383_2 57758 12 53457 = true := by decide

private lemma c_5_389_a : allOdd f_5_389 26666 12 13335 = true := by decide
private lemma c_5_389_b : allOdd f_5_389 26666 12 21527 = true := by decide

private lemma c_5_397 : allOdd f_5_397 15756 12 7879 = true := by decide

private lemma elim_383_ge2 {m p3 p4 e1 e2 e3 e4 U1 V1 N1 D1 B_lo lo hi : ℕ}
    (hm0 : m ≠ 0) (hp1 : (29 : ℕ).Prime) (hp2 : (383 : ℕ).Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (h34 : p3 < p4)
    (he2 : 2 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hU1 : 0 < U1) (hD1 : 0 < D1) (hV1 : V1 ≤ 29 ^ (2 * e1))
    (hub1 : sigma 1 (29 ^ (2 * e1)) * V1 ≤ 29 ^ (2 * e1) * U1)
    (hlb1 : N1 * 29 ^ (2 * e1) ≤ D1 * sigma 1 (29 ^ (2 * e1)))
    (hm2 : m ^ 2 = (29 ^ (2 * e1) * 383 ^ (2 * e2)) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      (sigma 1 (29 ^ (2 * e1)) * sigma 1 (383 ^ (2 * e2))) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hd2 : sigma 1 (383 ^ (2 * e2)) ∣ sigma 1 (m ^ 2))
    (hs127 : ¬ 127 ∣ sigma 1 (m ^ 2))
    (hBpos : 0 < B_lo)
    (hBfail : 27 * (D1 * 21517662721) * B_lo ^ 2 ≤ 26 * (N1 * 21573991681) * (B_lo ^ 2 + B_lo + 1))
    (hlo_odd : lo % 2 = 1) (hlo_le : lo ≤ B_lo + 2)
    (hhi2 : 2 ≤ hi) (hhi_fail : 26 * (U1 * 383) * hi * (hi + 2) < 27 * (V1 * 382) * (hi - 1) * (hi + 1))
    (hcov : hi ≤ lo + 2 ^ 15)
    (hall : allOdd (p3Elim2
      (U1 * 383) (V1 * 382) (N1 * 21573991681) (D1 * 21517662721)
      (U1 * 21573991681) (V1 * 21517662721) (N1 * 21573991681) (D1 * 21517662721)
      (U1 * 383) (V1 * 382) (N1 * 464221876537474152961) (D1 * 463009808974713123841)) hi 14 lo = true) :
    False := by
  have hA : 0 < 29 ^ (2 * e1) * 383 ^ (2 * e2) := Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)
  have hub2_g : sigma 1 (383 ^ (2 * e2)) * 382 ≤ 383 ^ (2 * e2) * 383 :=
    sigma_prime_pow_mul_sub_le 383 (2 * e2) hp2
  have hlb2_2 : 21573991681 * 383 ^ (2 * e2) ≤ 21517662721 * sigma 1 (383 ^ (2 * e2)) := by
    simpa using prime_pow_sigma_lb hp2 he2 (v := 21573991681) (by norm_num)
  have hV2_g : 382 ≤ 383 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
  refine false_of_range hm0 hp3 hp4 hp3o hp4o h34 he3 he4 hA
    (Nat.mul_pos hU1 (by decide)) (Nat.mul_pos hD1 (by decide))
    (Nat.mul_le_mul hV1 hV2_g) (mul_ub hub1 hub2_g) (mul_lb hlb1 hlb2_2)
    hm2 hsig heq hBpos hBfail hlo_odd hlo_le hhi2 hhi_fail hcov hall ?_
  intro h
  unfold p3Elim2 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h0 | ⟨ha, hb⟩
  · exact false_of_p3Elim hm0 hp3 hp4 hp4o he3 he4 hA
      (Nat.mul_pos hU1 (by decide)) (Nat.mul_pos hD1 (by decide))
      (Nat.mul_le_mul hV1 hV2_g) (mul_ub hub1 hub2_g) (mul_lb hlb1 hlb2_2) hm2 hsig heq h0
  · by_cases he2_eq2 : e2 = 2
    · have hub2_e : sigma 1 (383 ^ (2 * e2)) * 21517662721 ≤ 383 ^ (2 * e2) * 21573991681 := by
        simpa using prime_pow_sigma_ub_exact hp2 he2_eq2 (v := 21573991681) (by norm_num)
      have hV2_e : 21517662721 ≤ 383 ^ (2 * e2) := by rw [he2_eq2]; norm_num
      exact false_of_p3Elim hm0 hp3 hp4 hp4o he3 he4 hA
        (Nat.mul_pos hU1 (by decide)) (Nat.mul_pos hD1 (by decide))
        (Nat.mul_le_mul hV1 hV2_e) (mul_ub hub1 hub2_e) (mul_lb hlb1 hlb2_2) hm2 hsig heq ha
    · have he2_3 : 3 ≤ e2 := by omega
      have he2_4 : 4 ≤ e2 := force_exp_succ hp2 he2_3 hd2 hs127
        (v := 3164667265694593) (by norm_num) ⟨24918639887359, by norm_num⟩
      have hlb2_4 : 464221876537474152961 * 383 ^ (2 * e2) ≤
          463009808974713123841 * sigma 1 (383 ^ (2 * e2)) := by
        simpa using prime_pow_sigma_lb hp2 he2_4 (v := 464221876537474152961) (by norm_num)
      exact false_of_p3Elim hm0 hp3 hp4 hp4o he3 he4 hA
        (Nat.mul_pos hU1 (by decide)) (Nat.mul_pos hD1 (by decide))
        (Nat.mul_le_mul hV1 hV2_g) (mul_ub hub1 hub2_g) (mul_lb hlb1 hlb2_4) hm2 hsig heq hb

private lemma elim_389_ge2 {m p3 p4 e1 e2 e3 e4 U1 V1 N1 D1 B_lo lo hi : ℕ}
    (hm0 : m ≠ 0) (hp1 : (29 : ℕ).Prime) (hp2 : (389 : ℕ).Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (h34 : p3 < p4)
    (he2 : 2 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hU1 : 0 < U1) (hD1 : 0 < D1) (hV1 : V1 ≤ 29 ^ (2 * e1))
    (hub1 : sigma 1 (29 ^ (2 * e1)) * V1 ≤ 29 ^ (2 * e1) * U1)
    (hlb1 : N1 * 29 ^ (2 * e1) ≤ D1 * sigma 1 (29 ^ (2 * e1)))
    (hm2 : m ^ 2 = (29 ^ (2 * e1) * 389 ^ (2 * e2)) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      (sigma 1 (29 ^ (2 * e1)) * sigma 1 (389 ^ (2 * e2))) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hd2 : sigma 1 (389 ^ (2 * e2)) ∣ sigma 1 (m ^ 2))
    (hs7 : ¬ 7 ∣ sigma 1 (m ^ 2)) (hs127 : ¬ 127 ∣ sigma 1 (m ^ 2))
    (hBpos : 0 < B_lo)
    (hBfail : 27 * (D1 * 22898045041) * B_lo ^ 2 ≤ 26 * (N1 * 22957060621) * (B_lo ^ 2 + B_lo + 1))
    (hlo_odd : lo % 2 = 1) (hlo_le : lo ≤ B_lo + 2)
    (hhi2 : 2 ≤ hi) (hhi_fail : 26 * (U1 * 389) * hi * (hi + 2) < 27 * (V1 * 388) * (hi - 1) * (hi + 1))
    (hcov : hi ≤ lo + 2 ^ 14)
    (hall : allOdd (p3Elim2
      (U1 * 389) (V1 * 388) (N1 * 22957060621) (D1 * 22898045041)
      (U1 * 22957060621) (V1 * 22898045041) (N1 * 22957060621) (D1 * 22898045041)
      (U1 * 389) (V1 * 388) (N1 * 79545183674814239059370551) (D1 * 79340697341459960809860601)) hi 13 lo = true) :
    False := by
  have hA : 0 < 29 ^ (2 * e1) * 389 ^ (2 * e2) := Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)
  have hub2_g : sigma 1 (389 ^ (2 * e2)) * 388 ≤ 389 ^ (2 * e2) * 389 :=
    sigma_prime_pow_mul_sub_le 389 (2 * e2) hp2
  have hlb2_2 : 22957060621 * 389 ^ (2 * e2) ≤ 22898045041 * sigma 1 (389 ^ (2 * e2)) := by
    simpa using prime_pow_sigma_lb hp2 he2 (v := 22957060621) (by norm_num)
  have hV2_g : 388 ≤ 389 ^ (2 * e2) := sub_one_le_pow hp2 (by omega)
  refine false_of_range hm0 hp3 hp4 hp3o hp4o h34 he3 he4 hA
    (Nat.mul_pos hU1 (by decide)) (Nat.mul_pos hD1 (by decide))
    (Nat.mul_le_mul hV1 hV2_g) (mul_ub hub1 hub2_g) (mul_lb hlb1 hlb2_2)
    hm2 hsig heq hBpos hBfail hlo_odd hlo_le hhi2 hhi_fail hcov hall ?_
  intro h
  unfold p3Elim2 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h0 | ⟨ha, hb⟩
  · exact false_of_p3Elim hm0 hp3 hp4 hp4o he3 he4 hA
      (Nat.mul_pos hU1 (by decide)) (Nat.mul_pos hD1 (by decide))
      (Nat.mul_le_mul hV1 hV2_g) (mul_ub hub1 hub2_g) (mul_lb hlb1 hlb2_2) hm2 hsig heq h0
  · by_cases he2_eq2 : e2 = 2
    · have hub2_e : sigma 1 (389 ^ (2 * e2)) * 22898045041 ≤ 389 ^ (2 * e2) * 22957060621 := by
        simpa using prime_pow_sigma_ub_exact hp2 he2_eq2 (v := 22957060621) (by norm_num)
      have hV2_e : 22898045041 ≤ 389 ^ (2 * e2) := by rw [he2_eq2]; norm_num
      exact false_of_p3Elim hm0 hp3 hp4 hp4o he3 he4 hA
        (Nat.mul_pos hU1 (by decide)) (Nat.mul_pos hD1 (by decide))
        (Nat.mul_le_mul hV1 hV2_e) (mul_ub hub1 hub2_e) (mul_lb hlb1 hlb2_2) hm2 hsig heq ha
    · have he2_3 : 3 ≤ e2 := by omega
      have he2_4 : 4 ≤ e2 := force_exp_succ hp2 he2_3 hd2 hs127
        (v := 3473885370230731) (by norm_num) ⟨27353428112053, by norm_num⟩
      have he2_5 : 5 ≤ e2 := force_exp_succ hp2 he2_4 hd2 hs7
        (v := 525671808108684446041) (by norm_num) ⟨75095972586954920863, by norm_num⟩
      have hlb2_5 : 79545183674814239059370551 * 389 ^ (2 * e2) ≤
          79340697341459960809860601 * sigma 1 (389 ^ (2 * e2)) := by
        simpa using prime_pow_sigma_lb hp2 he2_5 (v := 79545183674814239059370551) (by norm_num)
      exact false_of_p3Elim hm0 hp3 hp4 hp4o he3 he4 hA
        (Nat.mul_pos hU1 (by decide)) (Nat.mul_pos hD1 (by decide))
        (Nat.mul_le_mul hV1 hV2_g) (mul_ub hub1 hub2_g) (mul_lb hlb1 hlb2_5) hm2 hsig heq hb

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro m hodd hc4 h29d h841d hge_band hq_hi hm3 hm7 hs_e
    hs3 _hs5 hs7 _hs17 _hs19 hs29 _hs31 _hs41 _hs43 _hs53 hs67 _h13 _h4 heq_raw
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
  have hp2_lo : 383 ≤ p2 := by
    rcases hge_band p2 hp2 h2d with h | h
    · omega
    · exact h
  have hp2_hi : p2 ≤ 397 := by
    obtain ⟨q, hqp, hqd, hq29, hqhi⟩ := hq_hi
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    · exact absurd rfl hq29
    · exact hqhi
    · omega
    · omega
  have hp2_cases : p2 = 383 ∨ p2 = 389 ∨ p2 = 397 := by
    interval_cases p2 <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd hp2 (by norm_num)
  have ⟨hm2, hsig⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have he1_2 : 2 ≤ m.factorization 29 := by
    have hpow : 29 ^ 2 ∣ m := by simpa using h841d
    exact (hp1.pow_dvd_iff_le_factorization hm0).mp hpow
  have he2_1 : 1 ≤ m.factorization p2 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp2, h2d, hm0⟩))
  have he3_1 : 1 ≤ m.factorization p3 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp3, h3d, hm0⟩))
  have he4_1 : 1 ≤ m.factorization p4 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp4, h4d, hm0⟩))
  have hd1 : sigma 1 (29 ^ (2 * m.factorization 29)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hd2 : sigma 1 (p2 ^ (2 * m.factorization p2)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hs127 : ¬ 127 ∣ sigma 1 (m ^ 2) :=
    hs_e 127 (by norm_num) (by decide) (by decide)
  have hs521 : ¬ 521 ∣ sigma 1 (m ^ 2) := by
    refine hs_e 521 (by norm_num) (by decide) ?_
    have hpow : (3 : ZMod 521) ^ ((521 - 1) / 2) = ((3 : ZMod 521) ^ 20) ^ 13 := by
      rw [show (521 - 1) / 2 = 20 * 13 by decide, pow_mul]
    rw [hpow]; decide
  have hA : 0 < 29 ^ (2 * m.factorization 29) * p2 ^ (2 * m.factorization p2) :=
    Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)
  by_cases he1_eq2 : m.factorization 29 = 2
  · have hub1 : sigma 1 (29 ^ (2 * m.factorization 29)) * 707281 ≤
        29 ^ (2 * m.factorization 29) * 732541 := by
      simpa using prime_pow_sigma_ub_exact hp1 he1_eq2 (v := 732541) (by norm_num)
    have hlb1 : 732541 * 29 ^ (2 * m.factorization 29) ≤
        707281 * sigma 1 (29 ^ (2 * m.factorization 29)) := by
      simpa using prime_pow_sigma_lb hp1 he1_2 (v := 732541) (by norm_num)
    have hV1 : 707281 ≤ 29 ^ (2 * m.factorization 29) := by rw [he1_eq2]; norm_num
    rcases hp2_cases with rfl | rfl | rfl
    · by_cases he2_eq1 : m.factorization 383 = 1
      · have hub2 : sigma 1 (383 ^ (2 * m.factorization 383)) * 146689 ≤
            383 ^ (2 * m.factorization 383) * 147073 := by
          simpa using prime_pow_sigma_ub_exact hp2 he2_eq1 (v := 147073) (by norm_num)
        have hlb2 : 147073 * 383 ^ (2 * m.factorization 383) ≤
            146689 * sigma 1 (383 ^ (2 * m.factorization 383)) := by
          simpa using prime_pow_sigma_lb hp2 he2_1 (v := 147073) (by norm_num)
        have hV2 : 146689 ≤ 383 ^ (2 * m.factorization 383) := by rw [he2_eq1]; norm_num
        have hall : allOdd f_2_383_1 57647 14 28825 = true :=
          allOdd_split2 (allOdd_split2 c_2_383_1_a c_2_383_1_b) (allOdd_split2 c_2_383_1_c c_2_383_1_d)
        exact false_of_range hm0 hp3 hp4 hp3_o hp4_o h34 he3_1 he4_1 hA
          (by decide) (by decide) (Nat.mul_le_mul hV1 hV2) (mul_ub hub1 hub2) (mul_lb hlb1 hlb2)
          hm2 hsig heq (B_lo := 28823) (lo := 28825) (hi := 57647) (d := 14)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hall
          (fun h => false_of_p3Elim hm0 hp3 hp4 hp4_o he3_1 he4_1 hA
            (by decide) (by decide) (Nat.mul_le_mul hV1 hV2) (mul_ub hub1 hub2) (mul_lb hlb1 hlb2)
            hm2 hsig heq h)
      · have hall : allOdd f_2_383_2 57677 14 28839 = true :=
          allOdd_split2 (allOdd_split2 c_2_383_2_a c_2_383_2_b) (allOdd_split2 c_2_383_2_c c_2_383_2_d)
        exact elim_383_ge2 hm0 hp1 hp2 hp3 hp4 hp3_o hp4_o h34 (by omega) he3_1 he4_1
          (by decide) (by decide) hV1 hub1 hlb1 hm2 hsig heq hd2 hs127
          (B_lo := 28838) (lo := 28839) (hi := 57677)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hall
    · have he2_2 : 2 ≤ m.factorization 389 :=
        (hp2.pow_dvd_iff_le_factorization hm0).mp (hm7 389 hp2 h2d (Or.inr rfl))
      have hall : allOdd f_2_389 26648 13 13325 = true := allOdd_split2 c_2_389_a c_2_389_b
      exact elim_389_ge2 hm0 hp1 hp2 hp3 hp4 hp3_o hp4_o h34 he2_2 he3_1 he4_1
        (by decide) (by decide) hV1 hub1 hlb1 hm2 hsig heq hd2 hs7 hs127
        (B_lo := 13324) (lo := 13325) (hi := 26648)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hall
    · have he2_2 : 2 ≤ m.factorization 397 :=
        (hp2.pow_dvd_iff_le_factorization hm0).mp (hm3 397 hp2 h2d rfl)
      have hub2_g : sigma 1 (397 ^ (2 * m.factorization 397)) * 396 ≤
          397 ^ (2 * m.factorization 397) * 397 :=
        sigma_prime_pow_mul_sub_le 397 (2 * m.factorization 397) hp2
      have hlb2_2 : 24903325661 * 397 ^ (2 * m.factorization 397) ≤
          24840596881 * sigma 1 (397 ^ (2 * m.factorization 397)) := by
        simpa using prime_pow_sigma_lb hp2 he2_2 (v := 24903325661) (by norm_num)
      have hV2_g : 396 ≤ 397 ^ (2 * m.factorization 397) := sub_one_le_pow hp2 (by omega)
      refine false_of_range hm0 hp3 hp4 hp3_o hp4_o h34 he3_1 he4_1 hA
        (by decide) (by decide) (Nat.mul_le_mul hV1 hV2_g) (mul_ub hub1 hub2_g) (mul_lb hlb1 hlb2_2)
        hm2 hsig heq (B_lo := 7875) (lo := 7877) (hi := 15750) (d := 12)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c_2_397 ?_
      intro h
      unfold f_2_397 p3Elim2 at h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h0 | ⟨ha, hb⟩
      · exact false_of_p3Elim hm0 hp3 hp4 hp4_o he3_1 he4_1 hA
          (by decide) (by decide) (Nat.mul_le_mul hV1 hV2_g) (mul_ub hub1 hub2_g) (mul_lb hlb1 hlb2_2)
          hm2 hsig heq h0
      · by_cases he2_eq2 : m.factorization 397 = 2
        · have hub2_e : sigma 1 (397 ^ (2 * m.factorization 397)) * 24840596881 ≤
              397 ^ (2 * m.factorization 397) * 24903325661 := by
            simpa using prime_pow_sigma_ub_exact hp2 he2_eq2 (v := 24903325661) (by norm_num)
          have hV2_e : 24840596881 ≤ 397 ^ (2 * m.factorization 397) := by rw [he2_eq2]; norm_num
          exact false_of_p3Elim hm0 hp3 hp4 hp4_o he3_1 he4_1 hA
            (by decide) (by decide) (Nat.mul_le_mul hV1 hV2_e) (mul_ub hub1 hub2_e) (mul_lb hlb1 hlb2_2)
            hm2 hsig heq ha
        · have he2_3 : 3 ≤ m.factorization 397 := by omega
          have he2_4 : 4 ≤ m.factorization 397 := force_exp_succ hp2 he2_3 hd2 hs29
            (v := 3924988254104947) (by norm_num) ⟨135344422555343, by norm_num⟩
          have he2_5 : 5 ≤ m.factorization 397 := force_exp_succ hp2 he2_4 hd2 hs3
            (v := 618613473741226592121) (by norm_num) ⟨206204491247075530707, by norm_num⟩
          have he2_6 : 6 ≤ m.factorization 397 := force_exp_succ hp2 he2_5 hd2 hs67
            (v := 97499050982880981957599087) (by norm_num) ⟨1455209716162402715785061, by norm_num⟩
          have hlb2_6 : 15366727926360888685355234503381 * 397 ^ (2 * m.factorization 397) ≤
              15328020803120684935518067665841 * sigma 1 (397 ^ (2 * m.factorization 397)) := by
            simpa using prime_pow_sigma_lb hp2 he2_6 (v := 15366727926360888685355234503381) (by norm_num)
          exact false_of_p3Elim hm0 hp3 hp4 hp4_o he3_1 he4_1 hA
            (by decide) (by decide) (Nat.mul_le_mul hV1 hV2_g) (mul_ub hub1 hub2_g) (mul_lb hlb1 hlb2_6)
            hm2 hsig heq hb
  · have he1_3 : 3 ≤ m.factorization 29 := by omega
    have he1_4 : 4 ≤ m.factorization 29 := force_exp_succ hp1 he1_3 hd1 hs7
      (v := 616067011) (by norm_num) ⟨88009573, by norm_num⟩
    have he1_5 : 5 ≤ m.factorization 29 := force_exp_succ hp1 he1_4 hd1 hs67
      (v := 518112356281) (by norm_num) ⟨7733020243, by norm_num⟩
    have hub1 : sigma 1 (29 ^ (2 * m.factorization 29)) * 28 ≤
        29 ^ (2 * m.factorization 29) * 29 :=
      sigma_prime_pow_mul_sub_le 29 (2 * m.factorization 29) hp1
    have hlb1 : 435732491632351 * 29 ^ (2 * m.factorization 29) ≤
        420707233300201 * sigma 1 (29 ^ (2 * m.factorization 29)) := by
      simpa using prime_pow_sigma_lb hp1 he1_5 (v := 435732491632351) (by norm_num)
    have hV1 : 28 ≤ 29 ^ (2 * m.factorization 29) := sub_one_le_pow hp1 (by omega)
    rcases hp2_cases with rfl | rfl | rfl
    · by_cases he2_eq1 : m.factorization 383 = 1
      · have hub2 : sigma 1 (383 ^ (2 * m.factorization 383)) * 146689 ≤
            383 ^ (2 * m.factorization 383) * 147073 := by
          simpa using prime_pow_sigma_ub_exact hp2 he2_eq1 (v := 147073) (by norm_num)
        have hlb2 : 147073 * 383 ^ (2 * m.factorization 383) ≤
            146689 * sigma 1 (383 ^ (2 * m.factorization 383)) := by
          simpa using prime_pow_sigma_lb hp2 he2_1 (v := 147073) (by norm_num)
        have hV2 : 146689 ≤ 383 ^ (2 * m.factorization 383) := by rw [he2_eq1]; norm_num
        have hall : allOdd f_5_383_1 57728 14 28865 = true :=
          allOdd_split2 (allOdd_split2 c_5_383_1_a c_5_383_1_b) (allOdd_split2 c_5_383_1_c c_5_383_1_d)
        refine false_of_range hm0 hp3 hp4 hp3_o hp4_o h34 he3_1 he4_1 hA
          (by decide) (by decide) (Nat.mul_le_mul hV1 hV2) (mul_ub hub1 hub2) (mul_lb hlb1 hlb2)
          hm2 hsig heq (B_lo := 28864) (lo := 28865) (hi := 57728) (d := 14)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hall ?_
        intro h
        unfold f_5_383_1 p3Elim2 at h
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with h0 | ⟨ha, hb⟩
        · exact false_of_p3Elim hm0 hp3 hp4 hp4_o he3_1 he4_1 hA
            (by decide) (by decide) (Nat.mul_le_mul hV1 hV2) (mul_ub hub1 hub2) (mul_lb hlb1 hlb2)
            hm2 hsig heq h0
        · by_cases he1_eq5 : m.factorization 29 = 5
          · have hub1_e : sigma 1 (29 ^ (2 * m.factorization 29)) * 420707233300201 ≤
                29 ^ (2 * m.factorization 29) * 435732491632351 := by
              simpa using prime_pow_sigma_ub_exact hp1 he1_eq5 (v := 435732491632351) (by norm_num)
            have hV1_e : 420707233300201 ≤ 29 ^ (2 * m.factorization 29) := by rw [he1_eq5]; norm_num
            exact false_of_p3Elim hm0 hp3 hp4 hp4_o he3_1 he4_1 hA
              (by decide) (by decide) (Nat.mul_le_mul hV1_e hV2) (mul_ub hub1_e hub2) (mul_lb hlb1 hlb2)
              hm2 hsig heq ha
          · have he1_6 : 6 ≤ m.factorization 29 := by omega
            have he1_7 : 7 ≤ m.factorization 29 := force_exp_succ hp1 he1_6 hd1 hs521
              (v := 366451025462807221) (by norm_num) ⟨703360893402701, by norm_num⟩
            have he1_8 : 8 ≤ m.factorization 29 := force_exp_succ hp1 he1_7 hd1 hs67
              (v := 308185312414220872891) (by norm_num) ⟨4599780782301804073, by norm_num⟩
            have hlb1_8 : 259183847740359754101361 * 29 ^ (2 * m.factorization 29) ≤
                250246473680347348787521 * sigma 1 (29 ^ (2 * m.factorization 29)) := by
              simpa using prime_pow_sigma_lb hp1 he1_8 (v := 259183847740359754101361) (by norm_num)
            exact false_of_p3Elim hm0 hp3 hp4 hp4_o he3_1 he4_1 hA
              (by decide) (by decide) (Nat.mul_le_mul hV1 hV2) (mul_ub hub1 hub2) (mul_lb hlb1_8 hlb2)
              hm2 hsig heq hb
      · have hall : allOdd f_5_383_2 57758 14 28881 = true :=
          allOdd_split2 (allOdd_split2 c_5_383_2_a c_5_383_2_b) (allOdd_split2 c_5_383_2_c c_5_383_2_d)
        exact elim_383_ge2 hm0 hp1 hp2 hp3 hp4 hp3_o hp4_o h34 (by omega) he3_1 he4_1
          (by decide) (by decide) hV1 hub1 hlb1 hm2 hsig heq hd2 hs127
          (B_lo := 28879) (lo := 28881) (hi := 57758)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hall
    · have he2_2 : 2 ≤ m.factorization 389 :=
        (hp2.pow_dvd_iff_le_factorization hm0).mp (hm7 389 hp2 h2d (Or.inr rfl))
      have hall : allOdd f_5_389 26666 13 13335 = true := allOdd_split2 c_5_389_a c_5_389_b
      exact elim_389_ge2 hm0 hp1 hp2 hp3 hp4 hp3_o hp4_o h34 he2_2 he3_1 he4_1
        (by decide) (by decide) hV1 hub1 hlb1 hm2 hsig heq hd2 hs7 hs127
        (B_lo := 13333) (lo := 13335) (hi := 26666)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hall
    · have he2_2 : 2 ≤ m.factorization 397 :=
        (hp2.pow_dvd_iff_le_factorization hm0).mp (hm3 397 hp2 h2d rfl)
      have hub2_g : sigma 1 (397 ^ (2 * m.factorization 397)) * 396 ≤
          397 ^ (2 * m.factorization 397) * 397 :=
        sigma_prime_pow_mul_sub_le 397 (2 * m.factorization 397) hp2
      have hlb2_2 : 24903325661 * 397 ^ (2 * m.factorization 397) ≤
          24840596881 * sigma 1 (397 ^ (2 * m.factorization 397)) := by
        simpa using prime_pow_sigma_lb hp2 he2_2 (v := 24903325661) (by norm_num)
      have hV2_g : 396 ≤ 397 ^ (2 * m.factorization 397) := sub_one_le_pow hp2 (by omega)
      refine false_of_range hm0 hp3 hp4 hp3_o hp4_o h34 he3_1 he4_1 hA
        (by decide) (by decide) (Nat.mul_le_mul hV1 hV2_g) (mul_ub hub1 hub2_g) (mul_lb hlb1 hlb2_2)
        hm2 hsig heq (B_lo := 7878) (lo := 7879) (hi := 15756) (d := 12)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c_5_397 ?_
      intro h
      unfold f_5_397 p3Elim3 at h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h0 | ⟨⟨ha, hb⟩, hc⟩
      · exact false_of_p3Elim hm0 hp3 hp4 hp4_o he3_1 he4_1 hA
          (by decide) (by decide) (Nat.mul_le_mul hV1 hV2_g) (mul_ub hub1 hub2_g) (mul_lb hlb1 hlb2_2)
          hm2 hsig heq h0
      · by_cases he2_eq2 : m.factorization 397 = 2
        · have hub2_e : sigma 1 (397 ^ (2 * m.factorization 397)) * 24840596881 ≤
              397 ^ (2 * m.factorization 397) * 24903325661 := by
            simpa using prime_pow_sigma_ub_exact hp2 he2_eq2 (v := 24903325661) (by norm_num)
          have hV2_e : 24840596881 ≤ 397 ^ (2 * m.factorization 397) := by rw [he2_eq2]; norm_num
          by_cases he1_eq5 : m.factorization 29 = 5
          · have hub1_e : sigma 1 (29 ^ (2 * m.factorization 29)) * 420707233300201 ≤
                29 ^ (2 * m.factorization 29) * 435732491632351 := by
              simpa using prime_pow_sigma_ub_exact hp1 he1_eq5 (v := 435732491632351) (by norm_num)
            have hV1_e : 420707233300201 ≤ 29 ^ (2 * m.factorization 29) := by rw [he1_eq5]; norm_num
            exact false_of_p3Elim hm0 hp3 hp4 hp4_o he3_1 he4_1 hA
              (by decide) (by decide) (Nat.mul_le_mul hV1_e hV2_e) (mul_ub hub1_e hub2_e) (mul_lb hlb1 hlb2_2)
              hm2 hsig heq ha
          · have he1_6 : 6 ≤ m.factorization 29 := by omega
            have he1_7 : 7 ≤ m.factorization 29 := force_exp_succ hp1 he1_6 hd1 hs521
              (v := 366451025462807221) (by norm_num) ⟨703360893402701, by norm_num⟩
            have he1_8 : 8 ≤ m.factorization 29 := force_exp_succ hp1 he1_7 hd1 hs67
              (v := 308185312414220872891) (by norm_num) ⟨4599780782301804073, by norm_num⟩
            have hlb1_8 : 259183847740359754101361 * 29 ^ (2 * m.factorization 29) ≤
                250246473680347348787521 * sigma 1 (29 ^ (2 * m.factorization 29)) := by
              simpa using prime_pow_sigma_lb hp1 he1_8 (v := 259183847740359754101361) (by norm_num)
            exact false_of_p3Elim hm0 hp3 hp4 hp4_o he3_1 he4_1 hA
              (by decide) (by decide) (Nat.mul_le_mul hV1 hV2_e) (mul_ub hub1 hub2_e) (mul_lb hlb1_8 hlb2_2)
              hm2 hsig heq hb
        · have he2_3 : 3 ≤ m.factorization 397 := by omega
          have he2_4 : 4 ≤ m.factorization 397 := force_exp_succ hp2 he2_3 hd2 hs29
            (v := 3924988254104947) (by norm_num) ⟨135344422555343, by norm_num⟩
          have he2_5 : 5 ≤ m.factorization 397 := force_exp_succ hp2 he2_4 hd2 hs3
            (v := 618613473741226592121) (by norm_num) ⟨206204491247075530707, by norm_num⟩
          have he2_6 : 6 ≤ m.factorization 397 := force_exp_succ hp2 he2_5 hd2 hs67
            (v := 97499050982880981957599087) (by norm_num) ⟨1455209716162402715785061, by norm_num⟩
          have hlb2_6 : 15366727926360888685355234503381 * 397 ^ (2 * m.factorization 397) ≤
              15328020803120684935518067665841 * sigma 1 (397 ^ (2 * m.factorization 397)) := by
            simpa using prime_pow_sigma_lb hp2 he2_6 (v := 15366727926360888685355234503381) (by norm_num)
          exact false_of_p3Elim hm0 hp3 hp4 hp4_o he3_1 he4_1 hA
            (by decide) (by decide) (Nat.mul_le_mul hV1 hV2_g) (mul_ub hub1 hub2_g) (mul_lb hlb1 hlb2_6)
            hm2 hsig heq hc
