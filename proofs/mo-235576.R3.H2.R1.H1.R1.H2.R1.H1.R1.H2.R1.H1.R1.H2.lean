import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open ArithmeticFunction

private def powModAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    if e == 0 then 1 % m
    else
      let half := powModAux a m k (e / 2)
      let sq := (half * half) % m
      if e % 2 == 0 then sq else (sq * a) % m

private lemma powModAux_lt (a m k e : ℕ) (hm : 0 < m) : powModAux a m k e < m := by
  cases k with
  | zero => exact Nat.mod_lt _ hm
  | succ k =>
    unfold powModAux
    split_ifs <;> exact Nat.mod_lt _ hm

private lemma natCast_powModAux (a m : ℕ) :
    ∀ k e : ℕ, e < 2 ^ k → ((powModAux a m k e : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  intro k
  induction k with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux]
  | succ k ih =>
    intro e he
    unfold powModAux
    by_cases he0 : e = 0
    · subst he0; simp
    · have hbeq : (e == 0) = false := beq_false_of_ne he0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have ihh := ih (e / 2) hhalf
      by_cases hev : e % 2 = 0
      · have hbe : (e % 2 == 0) = true := beq_iff_eq.mpr hev
        simp only [hbe, ↓reduceIte]
        rw [ZMod.natCast_mod]
        push_cast
        rw [ihh, ← pow_add, show e / 2 + e / 2 = e by omega]
      · have hbe : (e % 2 == 0) = false := beq_false_of_ne hev
        simp only [hbe, Bool.false_eq_true, ↓reduceIte]
        rw [ZMod.natCast_mod]
        push_cast
        rw [ZMod.natCast_mod]
        push_cast
        rw [ihh, ← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

private lemma pow_ne_one_of_powMod {a e m k : ℕ} [NeZero m]
    (hk : e < 2 ^ k) (h : powModAux a m k e ≠ 1 % m) : (a : ZMod m) ^ e ≠ 1 := by
  intro h1
  rw [← natCast_powModAux a m k e hk] at h1
  have h1' : ((powModAux a m k e : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using h1
  have hv := congrArg ZMod.val h1'
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (powModAux_lt a m k e (NeZero.pos m))] at hv
  exact h hv

private lemma pow_eq_one_of_powMod {a e m k : ℕ}
    (hk : e < 2 ^ k) (h : powModAux a m k e = 1) : (a : ZMod m) ^ e = 1 := by
  rw [← natCast_powModAux a m k e hk, h]; simp

private lemma euler_bad_617 : (3 : ZMod 617) ^ ((617 - 1) / 2) ≠ 1 := by
  have : NeZero 617 := ⟨by norm_num⟩
  exact pow_ne_one_of_powMod (k := 10) (by decide) (by decide)

private lemma euler_bad_1723 : (3 : ZMod 1723) ^ ((1723 - 1) / 2) ≠ 1 := by
  have : NeZero 1723 := ⟨by norm_num⟩
  exact pow_ne_one_of_powMod (k := 12) (by decide) (by decide)

private lemma euler_bad_3500201 : (3 : ZMod 3500201) ^ ((3500201 - 1) / 2) ≠ 1 := by
  have : NeZero 3500201 := ⟨by norm_num⟩
  exact pow_ne_one_of_powMod (k := 22) (by decide) (by decide)

private lemma prime_3500201 : Nat.Prime 3500201 := by
  have : NeZero 3500201 := ⟨by norm_num⟩
  refine lucas_primality 3500201 (3 : ZMod 3500201)
    (pow_eq_one_of_powMod (k := 22) (by decide) (by decide)) ?_
  intro q hq hqd
  have hfac : 3500201 - 1 = 2 ^ 3 * 5 ^ 2 * 11 * 37 * 43 := by norm_num
  rw [hfac] at hqd
  have hcases : q = 2 ∨ q = 5 ∨ q = 11 ∨ q = 37 ∨ q = 43 := by
    have h1 := hq.dvd_mul.mp hqd
    rcases h1 with h1 | h43
    · have h2 := hq.dvd_mul.mp h1
      rcases h2 with h2 | h37
      · have h3 := hq.dvd_mul.mp h2
        rcases h3 with h3 | h11
        · have h4 := hq.dvd_mul.mp h3
          rcases h4 with h2p | h5p
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h2p))
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h5p)))
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h11)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h37))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h43))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
    exact pow_ne_one_of_powMod (k := 22) (by decide) (by decide)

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

private def geomEven (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a + 1 => geomEven p a * p ^ 2 + p + 1

private lemma mul_sub_one_geomEven (p a : ℕ) (hp : 1 ≤ p) :
    (p - 1) * geomEven p a = p ^ (2 * a + 1) - 1 := by
  induction a with
  | zero =>
    simp only [geomEven, mul_one, Nat.mul_zero, zero_add, pow_one]
  | succ a ih =>
    simp only [geomEven]
    have h1 : 1 ≤ p ^ (2 * a + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ p ^ (2 * (a + 1) + 1) := Nat.one_le_pow _ _ (by omega)
    have hmul : (p - 1) * (geomEven p a * p ^ 2) = (p ^ (2 * a + 1) - 1) * p ^ 2 := by
      rw [← mul_assoc, ih]
    rw [mul_add, mul_add, hmul]
    zify [hp, h1, h2]
    ring

private lemma sigma_prime_pow_geomEven (p a : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ (2 * a)) = geomEven p a :=
  sigma_prime_pow_val p (2 * a) (geomEven p a) hp (mul_sub_one_geomEven p a hp.one_le)

private lemma geomEven_pos (p a : ℕ) : 0 < geomEven p a := by
  cases a <;> simp [geomEven]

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

private lemma prime_pow_sigma_lb_geom {p e a : ℕ} (hp : p.Prime) (hae : a ≤ e) :
    geomEven p a * p ^ (2 * e) ≤ p ^ (2 * a) * sigma 1 (p ^ (2 * e)) :=
  prime_pow_sigma_lb hp hae (mul_sub_one_geomEven p a hp.one_le)

private lemma prime_pow_sigma_ub_geom {p e a : ℕ} (hp : p.Prime) (hae : e = a) :
    sigma 1 (p ^ (2 * e)) * p ^ (2 * a) ≤ p ^ (2 * e) * geomEven p a :=
  prime_pow_sigma_ub_exact hp hae (mul_sub_one_geomEven p a hp.one_le)

private lemma prime_pow_sigma_lower2 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  simpa [geomEven] using prime_pow_sigma_lb_geom hp he

private lemma prime_pow_sigma_lower4 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  have h := prime_pow_sigma_lb_geom hp he
  have h1 : geomEven p 2 = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by simp [geomEven]; ring
  rw [h1] at h
  exact h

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

private def weakenN (N D B : ℕ) : ℕ := if D ≤ B then N else (N * B) / D
private def weakenD (D B : ℕ) : ℕ := if D ≤ B then D else B

private lemma weakenD_pos {D B : ℕ} (hD : 0 < D) (hB : 0 < B) : 0 < weakenD D B := by
  unfold weakenD; split_ifs <;> assumption

private lemma lb_weaken {A SA N D B : ℕ} (hD : 0 < D) (hlb : N * A ≤ D * SA) :
    weakenN N D B * A ≤ weakenD D B * SA := by
  unfold weakenN weakenD
  split_ifs
  · exact hlb
  · have h1 : (N * B) / D * D ≤ N * B := Nat.div_mul_le_self (N * B) D
    have hmul : ((N * B) / D * A) * D ≤ (B * SA) * D := by
      calc ((N * B) / D * A) * D = ((N * B) / D * D) * A := by ring
        _ ≤ (N * B) * A := Nat.mul_le_mul_right A h1
        _ = B * (N * A) := by ring
        _ ≤ B * (D * SA) := Nat.mul_le_mul_left B hlb
        _ = (B * SA) * D := by ring
    exact Nat.le_of_mul_le_mul_right hmul hD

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
    zify [hm1]; ring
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

private def hasDiv (v : ℕ) : List ℕ → Bool
  | [] => false
  | q :: qs => (v % q == 0) || hasDiv v qs

private lemma exists_dvd_of_hasDiv {v : ℕ} {qs : List ℕ} (h : hasDiv v qs = true) :
    ∃ q ∈ qs, q ∣ v := by
  induction qs with
  | nil => simp [hasDiv] at h
  | cons q qs ih =>
    simp only [hasDiv, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with hmod | hrest
    · exact ⟨q, by simp, Nat.dvd_of_mod_eq_zero hmod⟩
    · obtain ⟨r, hr, hd⟩ := ih hrest
      exact ⟨r, by simp [hr], hd⟩

private def forbPrimes : List ℕ := [3, 5, 7, 17, 19, 29, 31, 41, 43, 53, 67]
private def p2SmallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23]
private def p3SmallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23]
private def p4SmallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private lemma p2SmallDivs_ge2 : ∀ d ∈ p2SmallDivs, 2 ≤ d := by decide
private lemma p3SmallDivs_ge2 : ∀ d ∈ p3SmallDivs, 2 ≤ d := by decide
private lemma p4SmallDivs_ge2 : ∀ d ∈ p4SmallDivs, 2 ≤ d := by decide

private lemma exp_succ_of_hasDiv {m p e a : ℕ} (hp : p.Prime) (ha : a ≤ e)
    (hdvd_sig : sigma 1 (p ^ (2 * e)) ∣ sigma 1 (m ^ 2))
    (hforb : ∀ q ∈ forbPrimes, ¬ q ∣ sigma 1 (m ^ 2))
    (hdiv : hasDiv (geomEven p a) forbPrimes = true) : a + 1 ≤ e := by
  obtain ⟨q, hq_mem, hq_dvd⟩ := exists_dvd_of_hasDiv hdiv
  exact force_exp_succ hp ha hdvd_sig (hforb q hq_mem) (mul_sub_one_geomEven p a hp.one_le) hq_dvd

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
    else
      let uBad := hasSmallDiv u p4SmallDivs ||
        (hasDiv (u ^ 2 + u + 1) forbPrimes &&
          decide (27 * D * u ^ 4 ≤ 26 * N * (u ^ 4 + u ^ 3 + u ^ 2 + u + 1)))
      if uBad && decide (2 < u) &&
          decide (27 * D * (u - 2) ^ 2 ≤ 26 * N * ((u - 2) ^ 2 + (u - 2) + 1)) then true
      else false

private lemma false_of_checkUbLb {U V N D p4 : ℕ}
    (hp4 : p4.Prime) (hp4o : p4 % 2 = 1)
    (hup : 27 * V * (p4 - 1) ≤ 26 * U * p4)
    (hlo : 26 * N * (p4 ^ 2 + p4 + 1) < 27 * D * p4 ^ 2)
    (hlo4 : hasDiv (p4 ^ 2 + p4 + 1) forbPrimes = true →
      26 * N * (p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1) < 27 * D * p4 ^ 4)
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
  set uBad := hasSmallDiv u p4SmallDivs ||
    (hasDiv (u ^ 2 + u + 1) forbPrimes &&
      decide (27 * D * u ^ 4 ≤ 26 * N * (u ^ 4 + u ^ 3 + u ^ 2 + u + 1)))
  have hcond : (uBad && decide (2 < u) &&
      decide (27 * D * (u - 2) ^ 2 ≤ 26 * N * ((u - 2) ^ 2 + (u - 2) + 1))) = true := by
    by_contra hf
    simp only [Bool.not_eq_true] at hf
    rw [hf] at hcheck
    simp at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨huBad, h2u⟩, hlb2⟩
  have hne_u : p4 ≠ u := by
    intro hpeq
    dsimp only [uBad] at huBad
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huBad
    rcases huBad with hdiv4 | ⟨hforb4, hlb4⟩
    · exact not_prime_of_hasSmallDiv hdiv4 p4SmallDivs_ge2 (hpeq ▸ hp4)
    · subst hpeq
      exact (not_le_of_gt (hlo4 hforb4)) hlb4
  have hp4_le_u2 : p4 ≤ u - 2 := by omega
  exact hmono_fail (u - 2) hp4_le_u2 hlb2

private def p3ElimLoop (U0 V0 N0 D0 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, sa, ka =>
    checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * sa) (D0 * ka)
  | fuel + 1, sa, ka =>
    if checkUbLb (U0 * p3) (V0 * (p3 - 1)) (N0 * sa) (D0 * ka) then true
    else
      let p2 := p3 * p3
      let sa2 := sa * p2 + p3 + 1
      let ka2 := ka * p2
      if hasDiv sa forbPrimes then
        p3ElimLoop U0 V0 N0 D0 p3 fuel sa2 ka2
      else
        checkUbLb (U0 * sa) (V0 * ka) (N0 * sa) (D0 * ka) &&
        p3ElimLoop U0 V0 N0 D0 p3 fuel sa2 ka2

private def p3Elim (U0 V0 N0 D0 p3 : ℕ) : Bool :=
  p3ElimLoop U0 V0 N0 D0 p3 5 (p3 ^ 2 + p3 + 1) (p3 ^ 2)

private lemma false_of_p3ElimLoop {m A SA p3 p4 e3 e4 U0 V0 N0 D0 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp4o : p4 % 2 = 1)
    (he4 : 1 ≤ e4)
    (hA : 0 < A) (hU0 : 0 < U0) (hD0 : 0 < D0) (hV0 : V0 ≤ A)
    (hub0 : SA * V0 ≤ A * U0) (hlb0 : N0 * A ≤ D0 * SA)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hforb : ∀ q ∈ forbPrimes, ¬ q ∣ sigma 1 (m ^ 2)) :
    ∀ (fuel a : ℕ), 1 ≤ a → a ≤ e3 →
      p3ElimLoop U0 V0 N0 D0 p3 fuel (geomEven p3 a) (p3 ^ (2 * a)) = true → False := by
  have hdvd3 : sigma 1 (p3 ^ (2 * e3)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hdvd4 : sigma 1 (p4 ^ (2 * e4)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_left _ _
  have hup_gen : ∀ (ha : 1 ≤ e3), 27 * (V0 * (p3 - 1)) * (p4 - 1) ≤ 26 * (U0 * p3) * p4 :=
    fun ha => upper_ratio_3 hm0 hp3 hp4 he4 hA hU0 hV0 hp3.pos (sub_one_le_pow hp3 (by omega))
      hm2 hsig heq hub0 (sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3)
  have hlo_of : ∀ a : ℕ, a ≤ e3 →
      26 * (N0 * geomEven p3 a) * (p4 ^ 2 + p4 + 1) < 27 * (D0 * p3 ^ (2 * a)) * p4 ^ 2 := by
    intro a hae
    by_contra hge
    have hDpos : 0 < D0 * p3 ^ (2 * a) * p4 ^ 2 :=
      Nat.mul_pos (Nat.mul_pos hD0 (pow_pos hp3.pos _)) (pow_pos hp4.pos 2)
    exact elim_lower_3 hm0 hm2 hsig heq hlb0 (prime_pow_sigma_lb_geom hp3 hae)
      (prime_pow_sigma_lower2 hp4 he4) hDpos (by linarith only [Nat.le_of_not_lt hge])
  have hlo4_of : ∀ a : ℕ, a ≤ e3 →
      hasDiv (p4 ^ 2 + p4 + 1) forbPrimes = true →
      26 * (N0 * geomEven p3 a) * (p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1) <
        27 * (D0 * p3 ^ (2 * a)) * p4 ^ 4 := by
    intro a hae hf4
    have he4_2 : 2 ≤ e4 := exp_succ_of_hasDiv (a := 1) hp4 he4 hdvd4 hforb
      (by simpa [geomEven] using hf4)
    by_contra hge
    have hDpos : 0 < D0 * p3 ^ (2 * a) * p4 ^ 4 :=
      Nat.mul_pos (Nat.mul_pos hD0 (pow_pos hp3.pos _)) (pow_pos hp4.pos 4)
    exact elim_lower_3 hm0 hm2 hsig heq hlb0 (prime_pow_sigma_lb_geom hp3 hae)
      (prime_pow_sigma_lower4 hp4 he4_2) hDpos (by linarith only [Nat.le_of_not_lt hge])
  intro fuel
  induction fuel with
  | zero =>
    intro a ha1 hae hcheck
    unfold p3ElimLoop at hcheck
    exact false_of_checkUbLb hp4 hp4o (hup_gen (le_trans ha1 hae)) (hlo_of a hae) (hlo4_of a hae)
      hcheck
  | succ fuel ih =>
    intro a ha1 hae hcheck
    unfold p3ElimLoop at hcheck
    have hsa : geomEven p3 a * (p3 * p3) + p3 + 1 = geomEven p3 (a + 1) := by
      simp [geomEven, sq]
    have hka : p3 ^ (2 * a) * (p3 * p3) = p3 ^ (2 * (a + 1)) := by
      rw [← sq, ← pow_add]; ring
    by_cases hfast : checkUbLb (U0 * p3) (V0 * (p3 - 1))
        (N0 * geomEven p3 a) (D0 * p3 ^ (2 * a)) = true
    · exact false_of_checkUbLb hp4 hp4o (hup_gen (le_trans ha1 hae)) (hlo_of a hae)
        (hlo4_of a hae) hfast
    have hfast' : checkUbLb (U0 * p3) (V0 * (p3 - 1))
        (N0 * geomEven p3 a) (D0 * p3 ^ (2 * a)) = false := Bool.eq_false_iff.mpr hfast
    simp only [hfast', Bool.false_eq_true, ↓reduceIte] at hcheck
    rw [hsa, hka] at hcheck
    by_cases hdiv : hasDiv (geomEven p3 a) forbPrimes = true
    · simp only [hdiv, ↓reduceIte] at hcheck
      have ha1' : a + 1 ≤ e3 := exp_succ_of_hasDiv hp3 hae hdvd3 hforb hdiv
      exact ih (a + 1) (by omega) ha1' hcheck
    · have hdiv' : hasDiv (geomEven p3 a) forbPrimes = false := Bool.eq_false_iff.mpr hdiv
      simp only [hdiv', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
      by_cases heq_a : e3 = a
      · have hup_a : 27 * (V0 * p3 ^ (2 * a)) * (p4 - 1) ≤
            26 * (U0 * geomEven p3 a) * p4 :=
          upper_ratio_3 hm0 hp3 hp4 he4 hA hU0 hV0 (geomEven_pos p3 a) (by rw [heq_a])
            hm2 hsig heq hub0 (prime_pow_sigma_ub_geom hp3 heq_a)
        exact false_of_checkUbLb hp4 hp4o hup_a (hlo_of a hae) (hlo4_of a hae) hcheck.1
      · exact ih (a + 1) (by omega) (by omega) hcheck.2

private lemma false_of_p3Elim {m A SA p3 p4 e3 e4 U0 V0 N0 D0 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp4o : p4 % 2 = 1)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hA : 0 < A) (hU0 : 0 < U0) (hD0 : 0 < D0) (hV0 : V0 ≤ A)
    (hub0 : SA * V0 ≤ A * U0) (hlb0 : N0 * A ≤ D0 * SA)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hforb : ∀ q ∈ forbPrimes, ¬ q ∣ sigma 1 (m ^ 2))
    (hcheck : p3Elim U0 V0 N0 D0 p3 = true) : False := by
  unfold p3Elim at hcheck
  have h1 : geomEven p3 1 = p3 ^ 2 + p3 + 1 := by simp [geomEven]
  rw [← h1, show p3 ^ 2 = p3 ^ (2 * 1) by norm_num] at hcheck
  exact false_of_p3ElimLoop hm0 hp3 hp4 hp4o he4 hA hU0 hD0 hV0 hub0 hlb0 hm2 hsig heq hforb
    5 1 le_rfl he3 hcheck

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

private def p3Tree (U0 V0 N0 D0 : ℕ) : ℕ → ℕ → Bool
  | 0, cur =>
    if hasSmallDiv cur p3SmallDivs then true
    else if 26 * U0 * cur * (cur + 2) < 27 * V0 * (cur - 1) * (cur + 1) then true
    else if 27 * D0 * cur ^ 2 ≤ 26 * N0 * (cur ^ 2 + cur + 1) then true
    else p3Elim U0 V0 N0 D0 cur
  | d + 1, lo =>
    let hi := lo + 2 ^ (d + 2) - 2
    if 26 * U0 * lo * (lo + 2) < 27 * V0 * (lo - 1) * (lo + 1) then true
    else if 27 * D0 * hi ^ 2 ≤ 26 * N0 * (hi ^ 2 + hi + 1) then true
    else p3Tree U0 V0 N0 D0 d lo && p3Tree U0 V0 N0 D0 d (lo + 2 ^ (d + 1))

private def p3All (U0 V0 N0 D0 d lo B : ℕ) : Bool :=
  let N0w := weakenN N0 D0 B
  let D0w := weakenD D0 B
  decide (26 * U0 * (lo + 2 ^ (d + 1)) * (lo + 2 ^ (d + 1) + 2) <
    27 * V0 * (lo + 2 ^ (d + 1) - 1) * (lo + 2 ^ (d + 1) + 1)) &&
  p3Tree U0 V0 N0w D0w d lo

private lemma false_of_p3Tree {m A SA p3 p4 e3 e4 U0 V0 N0 D0 : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (h34 : p3 < p4)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hA : 0 < A) (hU0 : 0 < U0) (hD0 : 0 < D0) (hV0 : V0 ≤ A)
    (hub0 : SA * V0 ≤ A * U0) (hlb0 : N0 * A ≤ D0 * SA)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hforb : ∀ q ∈ forbPrimes, ¬ q ∣ sigma 1 (m ^ 2))
    (hup_gen : 27 * (V0 * (p3 - 1)) * (p4 - 1) ≤ 26 * (U0 * p3) * p4) :
    ∀ (d lo : ℕ), 2 ≤ lo → lo % 2 = 1 → lo ≤ p3 → p3 < lo + 2 ^ (d + 1) →
      p3Tree U0 V0 N0 D0 d lo = true → False := by
  intro d
  induction d with
  | zero =>
    intro lo hlo2 hloo hle hlt htree
    have heqc : p3 = lo := by omega
    subst heqc
    unfold p3Tree at htree
    by_cases hdiv3 : hasSmallDiv p3 p3SmallDivs = true
    · exact absurd hp3 (not_prime_of_hasSmallDiv hdiv3 p3SmallDivs_ge2)
    have hdiv3' : hasSmallDiv p3 p3SmallDivs = false := Bool.eq_false_iff.mpr hdiv3
    simp only [hdiv3', Bool.false_eq_true, ↓reduceIte] at htree
    by_cases hub : 26 * U0 * p3 * (p3 + 2) < 27 * V0 * (p3 - 1) * (p3 + 1)
    · have := p3_lt_of_ub hp3 hp4 h34 hp3o hp4o hup_gen hlo2 hub
      omega
    simp only [hub, ↓reduceIte] at htree
    by_cases hlb : 27 * D0 * p3 ^ 2 ≤ 26 * N0 * (p3 ^ 2 + p3 + 1)
    · have hDpos : 0 < D0 * p3 ^ 2 * 1 := by positivity
      have := p3_gt_of_lb hm0 hp3 hp4 he3 hm2 hsig heq hlb0 hDpos (by linarith only [hlb])
      omega
    simp only [hlb, ↓reduceIte] at htree
    exact false_of_p3Elim hm0 hp3 hp4 hp4o he3 he4 hA hU0 hD0 hV0 hub0 hlb0 hm2 hsig heq
      hforb htree
  | succ d ih =>
    intro lo hlo2 hloo hle hlt htree
    unfold p3Tree at htree
    dsimp only at htree
    by_cases hub : 26 * U0 * lo * (lo + 2) < 27 * V0 * (lo - 1) * (lo + 1)
    · have := p3_lt_of_ub hp3 hp4 h34 hp3o hp4o hup_gen hlo2 hub
      omega
    simp only [hub, ↓reduceIte] at htree
    set hi := lo + 2 ^ (d + 2) - 2
    by_cases hlb : 27 * D0 * hi ^ 2 ≤ 26 * N0 * (hi ^ 2 + hi + 1)
    · have hhi_pos : 0 < hi := by
        have : 2 ≤ 2 ^ (d + 2) := le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ d + 2))
        omega
      have hDpos : 0 < D0 * hi ^ 2 * 1 := by positivity
      have hgt := p3_gt_of_lb hm0 hp3 hp4 he3 hm2 hsig heq hlb0 hDpos (by linarith only [hlb])
      have h2ev : 2 ^ (d + 2) % 2 = 0 := by
        rw [show d + 2 = (d + 1) + 1 by omega, pow_succ]; omega
      have hpeq : 2 ^ (d + 1 + 1) = 2 ^ (d + 2) := rfl
      omega
    simp only [hlb, ↓reduceIte, Bool.and_eq_true] at htree
    by_cases hmid : p3 < lo + 2 ^ (d + 1)
    · exact ih lo hlo2 hloo hle hmid htree.1
    · have h2 : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
      have hev : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      exact ih (lo + 2 ^ (d + 1)) (by omega) (by omega) (by omega) (by omega) htree.2

private lemma false_of_p3All {m A SA p3 p4 e3 e4 U0 V0 N0 D0 d lo B : ℕ}
    (hm0 : m ≠ 0) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (h34 : p3 < p4)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hA : 0 < A) (hU0 : 0 < U0) (hD0 : 0 < D0) (hB : 0 < B) (hV0 : V0 ≤ A)
    (hub0 : SA * V0 ≤ A * U0) (hlb0 : N0 * A ≤ D0 * SA)
    (hm2 : m ^ 2 = A * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      SA * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hforb : ∀ q ∈ forbPrimes, ¬ q ∣ sigma 1 (m ^ 2))
    (hlo2 : 2 ≤ lo) (hloo : lo % 2 = 1) (hle : lo ≤ p3)
    (hall : p3All U0 V0 N0 D0 d lo B = true) : False := by
  unfold p3All at hall
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  have hup_gen : 27 * (V0 * (p3 - 1)) * (p4 - 1) ≤ 26 * (U0 * p3) * p4 :=
    upper_ratio_3 hm0 hp3 hp4 he4 hA hU0 hV0 hp3.pos (sub_one_le_pow hp3 (by omega))
      hm2 hsig heq hub0 (sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3)
  have hlt := p3_lt_of_ub hp3 hp4 h34 hp3o hp4o hup_gen (le_trans hlo2 (Nat.le_add_right _ _)) hall.1
  exact false_of_p3Tree hm0 hp3 hp4 hp3o hp4o h34 he3 he4 hA hU0 (weakenD_pos hD0 hB) hV0
    hub0 (lb_weaken hD0 hlb0) hm2 hsig heq hforb hup_gen d lo hlo2 hloo hle hlt hall.2

private def p2ElimLoop (U1 V1 N1 D1 p2 d3 B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, sa, ka =>
    p3All (U1 * p2) (V1 * (p2 - 1)) (N1 * sa) (D1 * ka) d3 (p2 + 2) B
  | fuel + 1, sa, ka =>
    let p2sq := p2 * p2
    let sa2 := sa * p2sq + p2 + 1
    let ka2 := ka * p2sq
    if hasDiv sa forbPrimes then
      p2ElimLoop U1 V1 N1 D1 p2 d3 B fuel sa2 ka2
    else if p3All (U1 * p2) (V1 * (p2 - 1)) (N1 * sa) (D1 * ka) d3 (p2 + 2) B then true
    else
      p3All (U1 * sa) (V1 * ka) (N1 * sa) (D1 * ka) d3 (p2 + 2) B &&
      p2ElimLoop U1 V1 N1 D1 p2 d3 B fuel sa2 ka2

private def p2Elim (U1 V1 N1 D1 p2 d3 B : ℕ) : Bool :=
  if hasSmallDiv p2 p2SmallDivs then true
  else p2ElimLoop U1 V1 N1 D1 p2 d3 B 5 (p2 ^ 2 + p2 + 1) (p2 ^ 2)

private lemma false_of_p2ElimLoop {m p1 p2 p3 p4 e1 e2 e3 e4 U1 V1 N1 D1 d3 B : ℕ}
    (hm0 : m ≠ 0) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp2o : p2 % 2 = 1) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1)
    (h23 : p2 < p3) (h34 : p3 < p4)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hU1 : 0 < U1) (hD1 : 0 < D1) (hB : 0 < B) (hV1 : V1 ≤ p1 ^ (2 * e1))
    (hub1 : sigma 1 (p1 ^ (2 * e1)) * V1 ≤ p1 ^ (2 * e1) * U1)
    (hlb1 : N1 * p1 ^ (2 * e1) ≤ D1 * sigma 1 (p1 ^ (2 * e1)))
    (hm2 : m ^ 2 = (p1 ^ (2 * e1) * p2 ^ (2 * e2)) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      (sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2))) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hforb : ∀ q ∈ forbPrimes, ¬ q ∣ sigma 1 (m ^ 2)) :
    ∀ (fuel a : ℕ), 1 ≤ a → a ≤ e2 →
      p2ElimLoop U1 V1 N1 D1 p2 d3 B fuel (geomEven p2 a) (p2 ^ (2 * a)) = true → False := by
  have hA : 0 < p1 ^ (2 * e1) * p2 ^ (2 * e2) :=
    Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)
  have hub2_gen := sigma_prime_pow_mul_sub_le p2 (2 * e2) hp2
  have hdvd2 : sigma 1 (p2 ^ (2 * e2)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hp2_cur2 : 2 ≤ p2 + 2 := by omega
  have hp2_curo : (p2 + 2) % 2 = 1 := by omega
  have hp2_le3 : p2 + 2 ≤ p3 := by omega
  intro fuel
  induction fuel with
  | zero =>
    intro a ha1 hae hcheck
    unfold p2ElimLoop at hcheck
    exact false_of_p3All hm0 hp3 hp4 hp3o hp4o h34 he3 he4 hA
      (Nat.mul_pos hU1 hp2.pos) (Nat.mul_pos hD1 (pow_pos hp2.pos _)) hB
      (Nat.mul_le_mul hV1 (sub_one_le_pow hp2 (by omega)))
      (mul_ub hub1 hub2_gen) (mul_lb hlb1 (prime_pow_sigma_lb_geom hp2 hae))
      hm2 hsig heq hforb hp2_cur2 hp2_curo hp2_le3 hcheck
  | succ fuel ih =>
    intro a ha1 hae hcheck
    unfold p2ElimLoop at hcheck
    have hsa : geomEven p2 a * (p2 * p2) + p2 + 1 = geomEven p2 (a + 1) := by
      simp [geomEven, sq]
    have hka : p2 ^ (2 * a) * (p2 * p2) = p2 ^ (2 * (a + 1)) := by
      rw [← sq, ← pow_add]; ring
    dsimp only at hcheck
    rw [hsa, hka] at hcheck
    by_cases hdiv : hasDiv (geomEven p2 a) forbPrimes = true
    · simp only [hdiv, ↓reduceIte] at hcheck
      have ha1' : a + 1 ≤ e2 := exp_succ_of_hasDiv hp2 hae hdvd2 hforb hdiv
      exact ih (a + 1) (by omega) ha1' hcheck
    · have hdiv' : hasDiv (geomEven p2 a) forbPrimes = false := Bool.eq_false_iff.mpr hdiv
      simp only [hdiv', Bool.false_eq_true, ↓reduceIte] at hcheck
      by_cases hfast : p3All (U1 * p2) (V1 * (p2 - 1))
          (N1 * geomEven p2 a) (D1 * p2 ^ (2 * a)) d3 (p2 + 2) B = true
      · exact false_of_p3All hm0 hp3 hp4 hp3o hp4o h34 he3 he4 hA
          (Nat.mul_pos hU1 hp2.pos) (Nat.mul_pos hD1 (pow_pos hp2.pos _)) hB
          (Nat.mul_le_mul hV1 (sub_one_le_pow hp2 (by omega)))
          (mul_ub hub1 hub2_gen) (mul_lb hlb1 (prime_pow_sigma_lb_geom hp2 hae))
          hm2 hsig heq hforb hp2_cur2 hp2_curo hp2_le3 hfast
      have hfast' : p3All (U1 * p2) (V1 * (p2 - 1))
          (N1 * geomEven p2 a) (D1 * p2 ^ (2 * a)) d3 (p2 + 2) B = false :=
        Bool.eq_false_iff.mpr hfast
      simp only [hfast', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
      by_cases heq_a : e2 = a
      · exact false_of_p3All hm0 hp3 hp4 hp3o hp4o h34 he3 he4 hA
          (Nat.mul_pos hU1 (geomEven_pos p2 a)) (Nat.mul_pos hD1 (pow_pos hp2.pos _)) hB
          (Nat.mul_le_mul hV1 (by rw [heq_a]))
          (mul_ub hub1 (prime_pow_sigma_ub_geom hp2 heq_a))
          (mul_lb hlb1 (prime_pow_sigma_lb_geom hp2 hae))
          hm2 hsig heq hforb hp2_cur2 hp2_curo hp2_le3 hcheck.1
      · exact ih (a + 1) (by omega) (by omega) hcheck.2

private lemma false_of_p2Elim {m p1 p2 p3 p4 e1 e2 e3 e4 U1 V1 N1 D1 d3 B : ℕ}
    (hm0 : m ≠ 0) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp2o : p2 % 2 = 1) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1)
    (h23 : p2 < p3) (h34 : p3 < p4)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hU1 : 0 < U1) (hD1 : 0 < D1) (hB : 0 < B) (hV1 : V1 ≤ p1 ^ (2 * e1))
    (hub1 : sigma 1 (p1 ^ (2 * e1)) * V1 ≤ p1 ^ (2 * e1) * U1)
    (hlb1 : N1 * p1 ^ (2 * e1) ≤ D1 * sigma 1 (p1 ^ (2 * e1)))
    (hm2 : m ^ 2 = (p1 ^ (2 * e1) * p2 ^ (2 * e2)) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      (sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2))) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hforb : ∀ q ∈ forbPrimes, ¬ q ∣ sigma 1 (m ^ 2))
    (hcheck : p2Elim U1 V1 N1 D1 p2 d3 B = true) : False := by
  unfold p2Elim at hcheck
  by_cases hdiv2 : hasSmallDiv p2 p2SmallDivs = true
  · exact absurd hp2 (not_prime_of_hasSmallDiv hdiv2 p2SmallDivs_ge2)
  have hdiv2' : hasSmallDiv p2 p2SmallDivs = false := Bool.eq_false_iff.mpr hdiv2
  rw [hdiv2'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have h1 : geomEven p2 1 = p2 ^ 2 + p2 + 1 := by simp [geomEven]
  rw [← h1, show p2 ^ 2 = p2 ^ (2 * 1) by norm_num] at hcheck
  exact false_of_p2ElimLoop hm0 hp1 hp2 hp3 hp4 hp2o hp3o hp4o h23 h34 he3 he4
    hU1 hD1 hB hV1 hub1 hlb1 hm2 hsig heq hforb 5 1 le_rfl he2 hcheck

private lemma p2_gt_of_lb {m p1 p2 p3 p4 e1 e2 e3 e4 N1 D1 B : ℕ}
    (hm0 : m ≠ 0) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (he2 : 1 ≤ e2)
    (hm2 : m ^ 2 = (p1 ^ (2 * e1) * p2 ^ (2 * e2)) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      (sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2))) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hl1 : N1 * p1 ^ (2 * e1) ≤ D1 * sigma 1 (p1 ^ (2 * e1)))
    (hDpos : 0 < D1 * B ^ 2 * 1)
    (hfail : 27 * (D1 * B ^ 2 * 1) ≤ 26 * (N1 * (B ^ 2 + B + 1) * 1)) :
    B + 1 ≤ p2 := by
  by_contra hlt
  have hle : p2 ≤ B := by omega
  have hl12 := mul_lb hl1 (prime_pow_sigma_lower2_le hp2 he2 hle)
  have hl3 : 1 * p3 ^ (2 * e3) ≤ 1 * sigma 1 (p3 ^ (2 * e3)) := by
    simp only [one_mul]; exact self_le_sigma_one (pow_ne_zero _ hp3.ne_zero)
  have hl4 : 1 * p4 ^ (2 * e4) ≤ 1 * sigma 1 (p4 ^ (2 * e4)) := by
    simp only [one_mul]; exact self_le_sigma_one (pow_ne_zero _ hp4.ne_zero)
  have hDpos' : 0 < (D1 * B ^ 2) * 1 * 1 := by simpa using hDpos
  exact elim_lower_3 hm0 hm2 hsig heq hl12 hl3 hl4 hDpos' (by linarith only [hfail])

private lemma p2_lt_of_ub {m p1 p2 p3 p4 e1 e2 e3 e4 U1 V1 B : ℕ}
    (hm0 : m ≠ 0) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h23 : p2 < p3) (h34 : p3 < p4)
    (hp2o : p2 % 2 = 1) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hU1 : 0 < U1) (hV1 : V1 ≤ p1 ^ (2 * e1))
    (hub1 : sigma 1 (p1 ^ (2 * e1)) * V1 ≤ p1 ^ (2 * e1) * U1)
    (hm2 : m ^ 2 = (p1 ^ (2 * e1) * p2 ^ (2 * e2)) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      (sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2))) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hB : 2 ≤ B)
    (hfail : 26 * U1 * B * (B + 2) * (B + 4) < 27 * V1 * (B - 1) * (B + 1) * (B + 3)) :
    p2 < B := by
  have hA : 0 < p1 ^ (2 * e1) * p2 ^ (2 * e2) :=
    Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)
  have hup := upper_ratio_3 hm0 hp3 hp4 he4 hA (Nat.mul_pos hU1 hp2.pos)
    (Nat.mul_le_mul hV1 (sub_one_le_pow hp2 (by omega))) hp3.pos (sub_one_le_pow hp3 (by omega))
    hm2 hsig heq (mul_ub hub1 (sigma_prime_pow_mul_sub_le p2 (2 * e2) hp2))
    (sigma_prime_pow_mul_sub_le p3 (2 * e3) hp3)
  by_contra hge
  have hp2B : B ≤ p2 := by omega
  have hp3B : B + 2 ≤ p3 := by omega
  have hp4B : B + 4 ≤ p4 := by omega
  have r1 : (B - 1) * p2 ≤ B * (p2 - 1) := by
    have h1 : 1 ≤ B := by omega
    have h2 : 1 ≤ p2 := hp2.one_le
    zify [h1, h2] at hp2B ⊢; linarith only [hp2B]
  have r2 : (B + 1) * p3 ≤ (B + 2) * (p3 - 1) := by
    have h2 : 1 ≤ p3 := hp3.one_le
    zify [h2] at hp3B ⊢; linarith only [hp3B]
  have r3 : (B + 3) * p4 ≤ (B + 4) * (p4 - 1) := by
    have h2 : 1 ≤ p4 := hp4.one_le
    zify [h2] at hp4B ⊢; linarith only [hp4B]
  have r123 : (B - 1) * (B + 1) * (B + 3) * (p2 * p3 * p4) ≤
      B * (B + 2) * (B + 4) * ((p2 - 1) * (p3 - 1) * (p4 - 1)) := by
    calc (B - 1) * (B + 1) * (B + 3) * (p2 * p3 * p4)
        = ((B - 1) * p2) * ((B + 1) * p3) * ((B + 3) * p4) := by ring
      _ ≤ (B * (p2 - 1)) * ((B + 2) * (p3 - 1)) * ((B + 4) * (p4 - 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3
      _ = B * (B + 2) * (B + 4) * ((p2 - 1) * (p3 - 1) * (p4 - 1)) := by ring
  have h1 : 27 * V1 * (B - 1) * (B + 1) * (B + 3) * (p2 * p3 * p4) ≤
      27 * V1 * B * (B + 2) * (B + 4) * ((p2 - 1) * (p3 - 1) * (p4 - 1)) := by
    calc 27 * V1 * (B - 1) * (B + 1) * (B + 3) * (p2 * p3 * p4)
        = (27 * V1) * ((B - 1) * (B + 1) * (B + 3) * (p2 * p3 * p4)) := by ring
      _ ≤ (27 * V1) * (B * (B + 2) * (B + 4) * ((p2 - 1) * (p3 - 1) * (p4 - 1))) :=
          Nat.mul_le_mul_left _ r123
      _ = 27 * V1 * B * (B + 2) * (B + 4) * ((p2 - 1) * (p3 - 1) * (p4 - 1)) := by ring
  have h2 : 27 * V1 * B * (B + 2) * (B + 4) * ((p2 - 1) * (p3 - 1) * (p4 - 1)) ≤
      26 * U1 * B * (B + 2) * (B + 4) * (p2 * p3 * p4) := by
    calc 27 * V1 * B * (B + 2) * (B + 4) * ((p2 - 1) * (p3 - 1) * (p4 - 1))
        = (B * (B + 2) * (B + 4)) * (27 * (V1 * (p2 - 1) * (p3 - 1)) * (p4 - 1)) := by ring
      _ ≤ (B * (B + 2) * (B + 4)) * (26 * (U1 * p2 * p3) * p4) := Nat.mul_le_mul_left _ hup
      _ = 26 * U1 * B * (B + 2) * (B + 4) * (p2 * p3 * p4) := by ring
  have h3 : 26 * U1 * B * (B + 2) * (B + 4) * (p2 * p3 * p4) <
      27 * V1 * (B - 1) * (B + 1) * (B + 3) * (p2 * p3 * p4) :=
    Nat.mul_lt_mul_of_pos_right hfail (Nat.mul_pos (Nat.mul_pos hp2.pos hp3.pos) hp4.pos)
  exact (lt_of_le_of_lt (le_trans h1 h2) h3).false

private def p2Tree (U1 V1 N1 D1 d3 B : ℕ) : ℕ → ℕ → Bool
  | 0, cur =>
    if 26 * U1 * cur * (cur + 2) * (cur + 4) < 27 * V1 * (cur - 1) * (cur + 1) * (cur + 3) then
      true
    else if 27 * D1 * cur ^ 2 ≤ 26 * N1 * (cur ^ 2 + cur + 1) then true
    else p2Elim U1 V1 N1 D1 cur d3 B
  | d + 1, lo =>
    let hi := lo + 2 ^ (d + 2) - 2
    if 26 * U1 * lo * (lo + 2) * (lo + 4) < 27 * V1 * (lo - 1) * (lo + 1) * (lo + 3) then true
    else if 27 * D1 * hi ^ 2 ≤ 26 * N1 * (hi ^ 2 + hi + 1) then true
    else p2Tree U1 V1 N1 D1 d3 B d lo && p2Tree U1 V1 N1 D1 d3 B d (lo + 2 ^ (d + 1))

private def p2All (U1 V1 N1 D1 d2 d3 lo B : ℕ) : Bool :=
  let N1w := weakenN N1 D1 B
  let D1w := weakenD D1 B
  decide (26 * U1 * (lo + 2 ^ (d2 + 1)) * (lo + 2 ^ (d2 + 1) + 2) * (lo + 2 ^ (d2 + 1) + 4) <
    27 * V1 * (lo + 2 ^ (d2 + 1) - 1) * (lo + 2 ^ (d2 + 1) + 1) * (lo + 2 ^ (d2 + 1) + 3)) &&
  p2Tree U1 V1 N1w D1w d3 B d2 lo

private lemma false_of_p2Tree {m p1 p2 p3 p4 e1 e2 e3 e4 U1 V1 N1 D1 d3 B : ℕ}
    (hm0 : m ≠ 0) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp2o : p2 % 2 = 1) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1)
    (h23 : p2 < p3) (h34 : p3 < p4)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hU1 : 0 < U1) (hD1 : 0 < D1) (hB : 0 < B) (hV1 : V1 ≤ p1 ^ (2 * e1))
    (hub1 : sigma 1 (p1 ^ (2 * e1)) * V1 ≤ p1 ^ (2 * e1) * U1)
    (hlb1 : N1 * p1 ^ (2 * e1) ≤ D1 * sigma 1 (p1 ^ (2 * e1)))
    (hm2 : m ^ 2 = (p1 ^ (2 * e1) * p2 ^ (2 * e2)) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      (sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2))) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hforb : ∀ q ∈ forbPrimes, ¬ q ∣ sigma 1 (m ^ 2)) :
    ∀ (d lo : ℕ), 2 ≤ lo → lo % 2 = 1 → lo ≤ p2 → p2 < lo + 2 ^ (d + 1) →
      p2Tree U1 V1 N1 D1 d3 B d lo = true → False := by
  intro d
  induction d with
  | zero =>
    intro lo hlo2 hloo hle hlt htree
    have heqc : p2 = lo := by omega
    subst heqc
    unfold p2Tree at htree
    by_cases hub : 26 * U1 * p2 * (p2 + 2) * (p2 + 4) <
        27 * V1 * (p2 - 1) * (p2 + 1) * (p2 + 3)
    · have := p2_lt_of_ub hm0 hp1 hp2 hp3 hp4 h23 h34 hp2o hp3o hp4o he2 he3 he4
        hU1 hV1 hub1 hm2 hsig heq hlo2 hub
      omega
    simp only [hub, ↓reduceIte] at htree
    by_cases hlb : 27 * D1 * p2 ^ 2 ≤ 26 * N1 * (p2 ^ 2 + p2 + 1)
    · have hDpos : 0 < D1 * p2 ^ 2 * 1 := by positivity
      have := p2_gt_of_lb hm0 hp2 hp3 hp4 he2 hm2 hsig heq hlb1 hDpos (by linarith only [hlb])
      omega
    simp only [hlb, ↓reduceIte] at htree
    exact false_of_p2Elim hm0 hp1 hp2 hp3 hp4 hp2o hp3o hp4o h23 h34 he2 he3 he4
      hU1 hD1 hB hV1 hub1 hlb1 hm2 hsig heq hforb htree
  | succ d ih =>
    intro lo hlo2 hloo hle hlt htree
    unfold p2Tree at htree
    dsimp only at htree
    by_cases hub : 26 * U1 * lo * (lo + 2) * (lo + 4) <
        27 * V1 * (lo - 1) * (lo + 1) * (lo + 3)
    · have := p2_lt_of_ub hm0 hp1 hp2 hp3 hp4 h23 h34 hp2o hp3o hp4o he2 he3 he4
        hU1 hV1 hub1 hm2 hsig heq hlo2 hub
      omega
    simp only [hub, ↓reduceIte] at htree
    set hi := lo + 2 ^ (d + 2) - 2
    by_cases hlb : 27 * D1 * hi ^ 2 ≤ 26 * N1 * (hi ^ 2 + hi + 1)
    · have hhi_pos : 0 < hi := by
        have : 2 ≤ 2 ^ (d + 2) := le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ d + 2))
        omega
      have hDpos : 0 < D1 * hi ^ 2 * 1 := by positivity
      have hgt := p2_gt_of_lb hm0 hp2 hp3 hp4 he2 hm2 hsig heq hlb1 hDpos (by linarith only [hlb])
      have h2ev : 2 ^ (d + 2) % 2 = 0 := by
        rw [show d + 2 = (d + 1) + 1 by omega, pow_succ]; omega
      have hpeq : 2 ^ (d + 1 + 1) = 2 ^ (d + 2) := rfl
      omega
    simp only [hlb, ↓reduceIte, Bool.and_eq_true] at htree
    by_cases hmid : p2 < lo + 2 ^ (d + 1)
    · exact ih lo hlo2 hloo hle hmid htree.1
    · have h2 : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
      have hev : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      exact ih (lo + 2 ^ (d + 1)) (by omega) (by omega) (by omega) (by omega) htree.2

private lemma false_of_p2All {m p1 p2 p3 p4 e1 e2 e3 e4 U1 V1 N1 D1 d2 d3 lo B : ℕ}
    (hm0 : m ≠ 0) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp2o : p2 % 2 = 1) (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1)
    (h23 : p2 < p3) (h34 : p3 < p4)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hU1 : 0 < U1) (hD1 : 0 < D1) (hB : 0 < B) (hV1 : V1 ≤ p1 ^ (2 * e1))
    (hub1 : sigma 1 (p1 ^ (2 * e1)) * V1 ≤ p1 ^ (2 * e1) * U1)
    (hlb1 : N1 * p1 ^ (2 * e1) ≤ D1 * sigma 1 (p1 ^ (2 * e1)))
    (hm2 : m ^ 2 = (p1 ^ (2 * e1) * p2 ^ (2 * e2)) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (m ^ 2) =
      (sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2))) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hforb : ∀ q ∈ forbPrimes, ¬ q ∣ sigma 1 (m ^ 2))
    (hlo2 : 2 ≤ lo) (hloo : lo % 2 = 1) (hle : lo ≤ p2)
    (hall : p2All U1 V1 N1 D1 d2 d3 lo B = true) : False := by
  unfold p2All at hall
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  have hlt := p2_lt_of_ub hm0 hp1 hp2 hp3 hp4 h23 h34 hp2o hp3o hp4o he2 he3 he4
    hU1 hV1 hub1 hm2 hsig heq (le_trans hlo2 (Nat.le_add_right _ _)) hall.1
  exact false_of_p2Tree hm0 hp1 hp2 hp3 hp4 hp2o hp3o hp4o h23 h34 he2 he3 he4
    hU1 (weakenD_pos hD1 hB) hB hV1 hub1 (lb_weaken hD1 hlb1) hm2 hsig heq hforb
    d2 lo hlo2 hloo hle hlt hall.2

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
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4)) :=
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

private lemma p3Tree_succ_of {U0 V0 N0 D0 d lo : ℕ}
    (h1 : p3Tree U0 V0 N0 D0 d lo = true)
    (h2 : p3Tree U0 V0 N0 D0 d (lo + 2 ^ (d + 1)) = true) :
    p3Tree U0 V0 N0 D0 (d + 1) lo = true := by
  unfold p3Tree; dsimp only; split_ifs <;> simp [h1, h2]

private lemma p3All_of_tree {U0 V0 N0 D0 d lo B : ℕ}
    (hub : 26 * U0 * (lo + 2 ^ (d + 1)) * (lo + 2 ^ (d + 1) + 2) <
      27 * V0 * (lo + 2 ^ (d + 1) - 1) * (lo + 2 ^ (d + 1) + 1))
    (htree : p3Tree U0 V0 (weakenN N0 D0 B) (weakenD D0 B) d lo = true) :
    p3All U0 V0 N0 D0 d lo B = true := by
  unfold p3All; simp [hub, htree]

private lemma p2Tree_succ_of {U1 V1 N1 D1 d3 B d lo : ℕ}
    (h1 : p2Tree U1 V1 N1 D1 d3 B d lo = true)
    (h2 : p2Tree U1 V1 N1 D1 d3 B d (lo + 2 ^ (d + 1)) = true) :
    p2Tree U1 V1 N1 D1 d3 B (d + 1) lo = true := by
  unfold p2Tree; dsimp only; split_ifs <;> simp [h1, h2]

private lemma p2All_of_tree {U1 V1 N1 D1 d2 d3 lo B : ℕ}
    (hub : 26 * U1 * (lo + 2 ^ (d2 + 1)) * (lo + 2 ^ (d2 + 1) + 2) * (lo + 2 ^ (d2 + 1) + 4) <
      27 * V1 * (lo + 2 ^ (d2 + 1) - 1) * (lo + 2 ^ (d2 + 1) + 1) * (lo + 2 ^ (d2 + 1) + 3))
    (htree : p2Tree U1 V1 (weakenN N1 D1 B) (weakenD D1 B) d3 B d2 lo = true) :
    p2All U1 V1 N1 D1 d2 d3 lo B = true := by
  unfold p2All; simp [hub, htree]

private lemma hall_31_3_a1 :
    p2Tree 917087137 887503681 917087137 887503681 13 (10 ^ 18) 5 161 = true := by decide
private lemma hall_31_3_a2 :
    p2Tree 917087137 887503681 917087137 887503681 13 (10 ^ 18) 5 225 = true := by decide
private lemma hall_31_3_b :
    p2Tree 917087137 887503681 917087137 887503681 13 (10 ^ 18) 7 289 = true := by decide
private lemma hall_31_3_c :
    p2Tree 917087137 887503681 917087137 887503681 13 (10 ^ 18) 8 545 = true := by decide

private lemma hall_31_3 :
    p2All 917087137 887503681 917087137 887503681 9 13 33 (10 ^ 18) = true := by
  refine p2All_of_tree (by decide) ?_
  change p2Tree 917087137 887503681 917087137 887503681 13 (10 ^ 18) 9 33 = true
  exact p2Tree_succ_of
    (p2Tree_succ_of (p2Tree_succ_of (by decide) (p2Tree_succ_of hall_31_3_a1 hall_31_3_a2)) hall_31_3_b)
    hall_31_3_c

private lemma hall_31_6_a1 :
    p2Tree 31 30 (weakenN 813918209914834753 787662783788549761 (10 ^ 18))
      (weakenD 787662783788549761 (10 ^ 18)) 13 (10 ^ 18) 5 161 = true := by decide
private lemma hall_31_6_a2 :
    p2Tree 31 30 (weakenN 813918209914834753 787662783788549761 (10 ^ 18))
      (weakenD 787662783788549761 (10 ^ 18)) 13 (10 ^ 18) 5 225 = true := by decide
private lemma hall_31_6_b :
    p2Tree 31 30 (weakenN 813918209914834753 787662783788549761 (10 ^ 18))
      (weakenD 787662783788549761 (10 ^ 18)) 13 (10 ^ 18) 7 289 = true := by decide
private lemma hall_31_6_c :
    p2Tree 31 30 (weakenN 813918209914834753 787662783788549761 (10 ^ 18))
      (weakenD 787662783788549761 (10 ^ 18)) 13 (10 ^ 18) 8 545 = true := by decide

private lemma hall_31_6 :
    p2All 31 30 813918209914834753 787662783788549761 9 13 33 (10 ^ 18) = true := by
  refine p2All_of_tree (by decide) ?_
  exact p2Tree_succ_of
    (p2Tree_succ_of (p2Tree_succ_of (by decide) (p2Tree_succ_of hall_31_6_a1 hall_31_6_a2)) hall_31_6_b)
    hall_31_6_c

private lemma hall_37_3 :
    p2All 2636996587 2565726409 2636996587 2565726409 8 12 39 (10 ^ 14) = true := by decide

private lemma hall_37_5 :
    p2All 37 36 4942156160540567 4808584372417849 8 12 39 (10 ^ 15) = true := by decide

private lemma hall_41_5 :
    p2All 41 40 13758225792906211 13422659310152401 8 12 43 (10 ^ 15) = true := by decide

private lemma hall_43_ge73 :
    p2All 43 42 22126041415981493 21611482313284249 8 12 73 (10 ^ 14) = true := by decide

private lemma hall_43_71_1_a1 :
    p3Tree (43 * 5113) (42 * 5041)
      (weakenN (22126041415981493 * 5113) (21611482313284249 * 5041) (10 ^ 20))
      (weakenD (21611482313284249 * 5041) (10 ^ 20)) 12 32841 = true := by decide
private lemma hall_43_71_1_a2 :
    p3Tree (43 * 5113) (42 * 5041)
      (weakenN (22126041415981493 * 5113) (21611482313284249 * 5041) (10 ^ 20))
      (weakenD (21611482313284249 * 5041) (10 ^ 20)) 12 41033 = true := by decide
private lemma hall_43_71_1_b1 :
    p3Tree (43 * 5113) (42 * 5041)
      (weakenN (22126041415981493 * 5113) (21611482313284249 * 5041) (10 ^ 20))
      (weakenD (21611482313284249 * 5041) (10 ^ 20)) 12 49225 = true := by decide
private lemma hall_43_71_1_b2 :
    p3Tree (43 * 5113) (42 * 5041)
      (weakenN (22126041415981493 * 5113) (21611482313284249 * 5041) (10 ^ 20))
      (weakenD (21611482313284249 * 5041) (10 ^ 20)) 12 57417 = true := by decide
private lemma hall_43_71_1_c :
    p3Tree (43 * 5113) (42 * 5041)
      (weakenN (22126041415981493 * 5113) (21611482313284249 * 5041) (10 ^ 20))
      (weakenD (21611482313284249 * 5041) (10 ^ 20)) 14 65609 = true := by decide

private lemma hall_43_71_1 :
    p3All (43 * 5113) (42 * 5041) (22126041415981493 * 5113) (21611482313284249 * 5041)
      16 73 (10 ^ 20) = true := by
  refine p3All_of_tree (by decide) ?_
  exact p3Tree_succ_of
    (p3Tree_succ_of (by decide)
      (p3Tree_succ_of (p3Tree_succ_of hall_43_71_1_a1 hall_43_71_1_a2)
        (p3Tree_succ_of hall_43_71_1_b1 hall_43_71_1_b2)))
    (p3Tree_succ_of hall_43_71_1_c (by decide))

private lemma hall_43_71_4_a1 :
    p3Tree (43 * 71) (42 * 70)
      (weakenN (22126041415981493 * 654978581692129) (21611482313284249 * 645753531245761) (10 ^ 18))
      (weakenD (21611482313284249 * 645753531245761) (10 ^ 18)) 12 32841 = true := by decide
private lemma hall_43_71_4_a2 :
    p3Tree (43 * 71) (42 * 70)
      (weakenN (22126041415981493 * 654978581692129) (21611482313284249 * 645753531245761) (10 ^ 18))
      (weakenD (21611482313284249 * 645753531245761) (10 ^ 18)) 12 41033 = true := by decide
private lemma hall_43_71_4_b1 :
    p3Tree (43 * 71) (42 * 70)
      (weakenN (22126041415981493 * 654978581692129) (21611482313284249 * 645753531245761) (10 ^ 18))
      (weakenD (21611482313284249 * 645753531245761) (10 ^ 18)) 12 49225 = true := by decide
private lemma hall_43_71_4_b2 :
    p3Tree (43 * 71) (42 * 70)
      (weakenN (22126041415981493 * 654978581692129) (21611482313284249 * 645753531245761) (10 ^ 18))
      (weakenD (21611482313284249 * 645753531245761) (10 ^ 18)) 12 57417 = true := by decide
private lemma hall_43_71_4_c1 :
    p3Tree (43 * 71) (42 * 70)
      (weakenN (22126041415981493 * 654978581692129) (21611482313284249 * 645753531245761) (10 ^ 18))
      (weakenD (21611482313284249 * 645753531245761) (10 ^ 18)) 12 65609 = true := by decide
private lemma hall_43_71_4_c2 :
    p3Tree (43 * 71) (42 * 70)
      (weakenN (22126041415981493 * 654978581692129) (21611482313284249 * 645753531245761) (10 ^ 18))
      (weakenD (21611482313284249 * 645753531245761) (10 ^ 18)) 12 73801 = true := by decide

private lemma hall_43_71_4 :
    p3All (43 * 71) (42 * 70)
      (22126041415981493 * 654978581692129) (21611482313284249 * 645753531245761)
      16 73 (10 ^ 18) = true := by
  refine p3All_of_tree (by decide) ?_
  exact p3Tree_succ_of
    (p3Tree_succ_of (by decide)
      (p3Tree_succ_of (p3Tree_succ_of hall_43_71_4_a1 hall_43_71_4_a2)
        (p3Tree_succ_of hall_43_71_4_b1 hall_43_71_4_b2)))
    (p3Tree_succ_of
      (p3Tree_succ_of (p3Tree_succ_of hall_43_71_4_c1 hall_43_71_4_c2) (by decide))
      (by decide))

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro m hodd hc4 hge31 hle43 _hm3 _hm7 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 _h13 _h4 heq_raw
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := by omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, h27m, hsig_ge] at heq_raw ⊢
    linarith only [heq_raw]
  have hforb : ∀ q ∈ forbPrimes, ¬ q ∣ sigma 1 (m ^ 2) := by
    intro q hq
    simp only [forbPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      assumption
  obtain ⟨p1, p2, p3, p4, h12, h23, h34, hp1, hp2, hp3, hp4, h1d, h2d, h3d, h4d, hpf⟩ :=
    omega4_decompose hc4
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp1_o := hodd_p hp1 h1d
  have hp2_o := hodd_p hp2 h2d
  have hp3_o := hodd_p hp3 h3d
  have hp4_o := hodd_p hp4 h4d
  have hp1_ge : 31 ≤ p1 := hge31 p1 hp1 h1d
  have hp1_le : p1 ≤ 43 := by
    obtain ⟨q, hqp, hqd, hq43⟩ := hle43
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl <;> omega
  have ⟨hm2, hsig⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have he_pos : ∀ {p : ℕ}, p.Prime → p ∣ m → 1 ≤ m.factorization p := fun hp hd =>
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp, hd, hm0⟩))
  have he1_1 := he_pos hp1 h1d
  have he2_1 := he_pos hp2 h2d
  have he3_1 := he_pos hp3 h3d
  have he4_1 := he_pos hp4 h4d
  have hp1_cases : p1 = 31 ∨ p1 = 37 ∨ p1 = 41 ∨ p1 = 43 := by
    interval_cases p1 <;> first
      | (simp; done)
      | exact absurd hp1_o (by decide)
      | exact absurd hp1 (by norm_num)
  rcases hp1_cases with rfl | rfl | rfl | rfl
  · have hd1 : sigma 1 (31 ^ (2 * m.factorization 31)) ∣ sigma 1 (m ^ 2) := by
      rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have he1_2 : 2 ≤ m.factorization 31 := force_exp_succ hp1 he1_1 hd1 hs3
      (v := 993) (by norm_num) ⟨331, by norm_num⟩
    have he1_3 : 3 ≤ m.factorization 31 := force_exp_succ hp1 he1_2 hd1 hs5
      (v := 954305) (by norm_num) ⟨190861, by norm_num⟩
    by_cases he1_eq3 : m.factorization 31 = 3
    · have hub1 : sigma 1 (31 ^ (2 * m.factorization 31)) * 887503681 ≤
          31 ^ (2 * m.factorization 31) * 917087137 := by
        simpa using prime_pow_sigma_ub_exact hp1 he1_eq3 (v := 917087137) (by norm_num)
      have hlb1 : 917087137 * 31 ^ (2 * m.factorization 31) ≤
          887503681 * sigma 1 (31 ^ (2 * m.factorization 31)) := by
        simpa using prime_pow_sigma_lb hp1 he1_3 (v := 917087137) (by norm_num)
      have hV1 : 887503681 ≤ 31 ^ (2 * m.factorization 31) := by rw [he1_eq3]; norm_num
      exact false_of_p2All hm0 hp1 hp2 hp3 hp4 hp2_o hp3_o hp4_o h23 h34 he2_1 he3_1 he4_1
        (by decide) (by decide) (by positivity) hV1 hub1 hlb1 hm2 hsig heq hforb
        (by decide) (by decide) (by omega) hall_31_3
    · have he1_4 : 4 ≤ m.factorization 31 := by omega
      have he1_5 : 5 ≤ m.factorization 31 := force_exp_succ hp1 he1_4 hd1 hs3
        (v := 881320738689) (by norm_num) ⟨293773579563, by norm_num⟩
      have hs617 : ¬ 617 ∣ sigma 1 (m ^ 2) :=
        hs_e 617 (by norm_num) (by decide) euler_bad_617
      have he1_6 : 6 ≤ m.factorization 31 := force_exp_succ hp1 he1_5 hd1 hs617
        (v := 846949229880161) (by norm_num) ⟨1372689189433, by norm_num⟩
      have hub1 : sigma 1 (31 ^ (2 * m.factorization 31)) * 30 ≤
          31 ^ (2 * m.factorization 31) * 31 :=
        sigma_prime_pow_mul_sub_le 31 (2 * m.factorization 31) hp1
      have hlb1 : 813918209914834753 * 31 ^ (2 * m.factorization 31) ≤
          787662783788549761 * sigma 1 (31 ^ (2 * m.factorization 31)) := by
        simpa using prime_pow_sigma_lb hp1 he1_6 (v := 813918209914834753) (by norm_num)
      have hV1 : 30 ≤ 31 ^ (2 * m.factorization 31) := sub_one_le_pow hp1 (by omega)
      exact false_of_p2All hm0 hp1 hp2 hp3 hp4 hp2_o hp3_o hp4_o h23 h34 he2_1 he3_1 he4_1
        (by decide) (by decide) (by positivity) hV1 hub1 hlb1 hm2 hsig heq hforb
        (by decide) (by decide) (by omega) hall_31_6
  · have hd1 : sigma 1 (37 ^ (2 * m.factorization 37)) ∣ sigma 1 (m ^ 2) := by
      rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have he1_2 : 2 ≤ m.factorization 37 := force_exp_succ hp1 he1_1 hd1 hs3
      (v := 1407) (by norm_num) ⟨469, by norm_num⟩
    have he1_3 : 3 ≤ m.factorization 37 := force_exp_succ hp1 he1_2 hd1 hs41
      (v := 1926221) (by norm_num) ⟨46981, by norm_num⟩
    by_cases he1_eq3 : m.factorization 37 = 3
    · have hub1 : sigma 1 (37 ^ (2 * m.factorization 37)) * 2565726409 ≤
          37 ^ (2 * m.factorization 37) * 2636996587 := by
        simpa using prime_pow_sigma_ub_exact hp1 he1_eq3 (v := 2636996587) (by norm_num)
      have hlb1 : 2636996587 * 37 ^ (2 * m.factorization 37) ≤
          2565726409 * sigma 1 (37 ^ (2 * m.factorization 37)) := by
        simpa using prime_pow_sigma_lb hp1 he1_3 (v := 2636996587) (by norm_num)
      have hV1 : 2565726409 ≤ 37 ^ (2 * m.factorization 37) := by rw [he1_eq3]; norm_num
      exact false_of_p2All hm0 hp1 hp2 hp3 hp4 hp2_o hp3_o hp4_o h23 h34 he2_1 he3_1 he4_1
        (by decide) (by decide) (by positivity) hV1 hub1 hlb1 hm2 hsig heq hforb
        (by decide) (by decide) (by omega) hall_37_3
    · have he1_4 : 4 ≤ m.factorization 37 := by omega
      have he1_5 : 5 ≤ m.factorization 37 := force_exp_succ hp1 he1_4 hd1 hs3
        (v := 3610048327641) (by norm_num) ⟨1203349442547, by norm_num⟩
      have hub1 : sigma 1 (37 ^ (2 * m.factorization 37)) * 36 ≤
          37 ^ (2 * m.factorization 37) * 37 :=
        sigma_prime_pow_mul_sub_le 37 (2 * m.factorization 37) hp1
      have hlb1 : 4942156160540567 * 37 ^ (2 * m.factorization 37) ≤
          4808584372417849 * sigma 1 (37 ^ (2 * m.factorization 37)) := by
        simpa using prime_pow_sigma_lb hp1 he1_5 (v := 4942156160540567) (by norm_num)
      have hV1 : 36 ≤ 37 ^ (2 * m.factorization 37) := sub_one_le_pow hp1 (by omega)
      exact false_of_p2All hm0 hp1 hp2 hp3 hp4 hp2_o hp3_o hp4_o h23 h34 he2_1 he3_1 he4_1
        (by decide) (by decide) (by positivity) hV1 hub1 hlb1 hm2 hsig heq hforb
        (by decide) (by decide) (by omega) hall_37_5
  · have hd1 : sigma 1 (41 ^ (2 * m.factorization 41)) ∣ sigma 1 (m ^ 2) := by
      rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have hs1723 : ¬ 1723 ∣ sigma 1 (m ^ 2) :=
      hs_e 1723 (by norm_num) (by decide) euler_bad_1723
    have he1_2 : 2 ≤ m.factorization 41 := force_exp_succ hp1 he1_1 hd1 hs1723
      (v := 1723) (by norm_num) dvd_rfl
    have he1_3 : 3 ≤ m.factorization 41 := force_exp_succ hp1 he1_2 hd1 hs5
      (v := 2896405) (by norm_num) ⟨579281, by norm_num⟩
    have he1_4 : 4 ≤ m.factorization 41 := force_exp_succ hp1 he1_3 hd1 hs43
      (v := 4868856847) (by norm_num) ⟨113229229, by norm_num⟩
    have he1_5 : 5 ≤ m.factorization 41 := force_exp_succ hp1 he1_4 hd1 hs1723
      (v := 8184548359849) (by norm_num) ⟨4750173163, by norm_num⟩
    have hub1 : sigma 1 (41 ^ (2 * m.factorization 41)) * 40 ≤
        41 ^ (2 * m.factorization 41) * 41 :=
      sigma_prime_pow_mul_sub_le 41 (2 * m.factorization 41) hp1
    have hlb1 : 13758225792906211 * 41 ^ (2 * m.factorization 41) ≤
        13422659310152401 * sigma 1 (41 ^ (2 * m.factorization 41)) := by
      simpa using prime_pow_sigma_lb hp1 he1_5 (v := 13758225792906211) (by norm_num)
    have hV1 : 40 ≤ 41 ^ (2 * m.factorization 41) := sub_one_le_pow hp1 (by omega)
    exact false_of_p2All hm0 hp1 hp2 hp3 hp4 hp2_o hp3_o hp4_o h23 h34 he2_1 he3_1 he4_1
      (by decide) (by decide) (by positivity) hV1 hub1 hlb1 hm2 hsig heq hforb
      (by decide) (by decide) (by omega) hall_41_5
  · have hd1 : sigma 1 (43 ^ (2 * m.factorization 43)) ∣ sigma 1 (m ^ 2) := by
      rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have hs3500201 : ¬ 3500201 ∣ sigma 1 (m ^ 2) :=
      hs_e 3500201 prime_3500201 (by decide) euler_bad_3500201
    have he1_2 : 2 ≤ m.factorization 43 := force_exp_succ hp1 he1_1 hd1 hs3
      (v := 1893) (by norm_num) ⟨631, by norm_num⟩
    have he1_3 : 3 ≤ m.factorization 43 := force_exp_succ hp1 he1_2 hd1 hs3500201
      (v := 3500201) (by norm_num) dvd_rfl
    have he1_4 : 4 ≤ m.factorization 43 := force_exp_succ hp1 he1_3 hd1 hs7
      (v := 6471871693) (by norm_num) ⟨924553099, by norm_num⟩
    have he1_5 : 5 ≤ m.factorization 43 := force_exp_succ hp1 he1_4 hd1 hs3
      (v := 11966490760401) (by norm_num) ⟨3988830253467, by norm_num⟩
    have hub1 : sigma 1 (43 ^ (2 * m.factorization 43)) * 42 ≤
        43 ^ (2 * m.factorization 43) * 43 :=
      sigma_prime_pow_mul_sub_le 43 (2 * m.factorization 43) hp1
    have hlb1 : 22126041415981493 * 43 ^ (2 * m.factorization 43) ≤
        21611482313284249 * sigma 1 (43 ^ (2 * m.factorization 43)) := by
      simpa using prime_pow_sigma_lb hp1 he1_5 (v := 22126041415981493) (by norm_num)
    have hV1 : 42 ≤ 43 ^ (2 * m.factorization 43) := sub_one_le_pow hp1 (by omega)
    have hp2_ge70 : 70 ≤ p2 :=
      p2_gt_of_lb hm0 hp2 hp3 hp4 he2_1 hm2 hsig heq hlb1 (B := 69) (by positivity) (by norm_num)
    by_cases hp2_71 : p2 = 71
    · subst hp2_71
      have hA : 0 < 43 ^ (2 * m.factorization 43) * 71 ^ (2 * m.factorization 71) :=
        Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)
      by_cases he2_eq1 : m.factorization 71 = 1
      · have hub2 : sigma 1 (71 ^ (2 * m.factorization 71)) * 5041 ≤
            71 ^ (2 * m.factorization 71) * 5113 := by
          simpa using prime_pow_sigma_ub_exact hp2 he2_eq1 (v := 5113) (by norm_num)
        have hlb2 : 5113 * 71 ^ (2 * m.factorization 71) ≤
            5041 * sigma 1 (71 ^ (2 * m.factorization 71)) := by
          simpa using prime_pow_sigma_lb hp2 he2_1 (v := 5113) (by norm_num)
        have hV2 : 5041 ≤ 71 ^ (2 * m.factorization 71) := by rw [he2_eq1]; norm_num
        exact false_of_p3All hm0 hp3 hp4 hp3_o hp4_o h34 he3_1 he4_1 hA
          (by decide) (by decide) (by positivity) (Nat.mul_le_mul hV1 hV2)
          (mul_ub hub1 hub2) (mul_lb hlb1 hlb2) hm2 hsig heq hforb
          (by decide) (by decide) (by omega) hall_43_71_1
      · have hd2 : sigma 1 (71 ^ (2 * m.factorization 71)) ∣ sigma 1 (m ^ 2) := by
          rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
        have he2_2 : 2 ≤ m.factorization 71 := by omega
        have he2_3 : 3 ≤ m.factorization 71 := force_exp_succ hp2 he2_2 hd2 hs5
          (v := 25774705) (by norm_num) ⟨5154941, by norm_num⟩
        have he2_4 : 4 ≤ m.factorization 71 := force_exp_succ hp2 he2_3 hd2 hs7
          (v := 129930287977) (by norm_num) ⟨18561469711, by norm_num⟩
        have hub2 : sigma 1 (71 ^ (2 * m.factorization 71)) * 70 ≤
            71 ^ (2 * m.factorization 71) * 71 :=
          sigma_prime_pow_mul_sub_le 71 (2 * m.factorization 71) hp2
        have hlb2 : 654978581692129 * 71 ^ (2 * m.factorization 71) ≤
            645753531245761 * sigma 1 (71 ^ (2 * m.factorization 71)) := by
          simpa using prime_pow_sigma_lb hp2 he2_4 (v := 654978581692129) (by norm_num)
        have hV2 : 70 ≤ 71 ^ (2 * m.factorization 71) := sub_one_le_pow hp2 (by omega)
        exact false_of_p3All hm0 hp3 hp4 hp3_o hp4_o h34 he3_1 he4_1 hA
          (by decide) (by decide) (by positivity) (Nat.mul_le_mul hV1 hV2)
          (mul_ub hub1 hub2) (mul_lb hlb1 hlb2) hm2 hsig heq hforb
          (by decide) (by decide) (by omega) hall_43_71_4
    · exact false_of_p2All hm0 hp1 hp2 hp3 hp4 hp2_o hp3_o hp4_o h23 h34 he2_1 he3_1 he4_1
        (by decide) (by decide) (by positivity) hV1 hub1 hlb1 hm2 hsig heq hforb
        (by decide) (by decide) (by omega) hall_43_ge73
