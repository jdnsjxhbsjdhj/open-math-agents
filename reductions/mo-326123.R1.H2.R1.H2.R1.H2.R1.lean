import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1

-- Reduction mo-326123.R1.H2.R1.H2.R1.H2.R1 of step mo-326123.R1.H2.R1.H2.R1.H2
-- (MathOverflow 326123 / OEIS A006517)
-- Credit: @bigdegenenergy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
Structural reduction of the cubic super-Wieferich branch `mo-326123.R1.H2.R1.H2.R1.H2`.

Suppose `n = p ^ 2 * m` divides `2 ^ n + 2`, where `p ≥ 200000` is a prime with `p % 8 = 3`,
`p ∣ m`, `p ^ 3 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 3 ∣ 2 ^ k + 1` (for `k := orderOf (2 : ZMod p) / 2`),
`p ^ 3 ∣ 2 ^ (m - 1) + 1`, `m % 16 ∈ {2, 6}`, `k ∣ m - 1`, and every odd prime divisor `q ∣ n`
satisfies `q % 8 ∈ {1, 3}`, `orderOf (2 : ZMod q) % 4 = 2`, and `Nat.Coprime k_q n`.

Write `m = p * r` so `n = p ^ 3 * r`. We prove unconditionally:
* `r % 16 = 2 ∨ r % 16 = 6`, `k ∣ r - 1`, and `p ^ 3 ∣ 2 ^ (r - 1) + 1`.
* For every odd prime `q ∣ p ^ 3 * r`, letting `k_q := orderOf (2 : ZMod q) / 2`, the cubic
  cofactor `r` is a cube modulo `k_q`: `∃ x : ZMod k_q, x ^ 3 = (r : ZMod k_q)` (since
  `p ^ 3 * r = 1` in `ZMod k_q` gives `(p ^ 2 * r) ^ 3 = r`).
* Once `600000 ≤ p`, `p ^ 3 ≤ 2 ^ k + 1` with `Odd k` raises the half-order bound from `37 ≤ k`
  to `59 ≤ k`, and combining `r % 16 ∈ {2, 6}`, small prime exclusions, the cubic-residue
  obstruction at `q = 43` (ruling out `r = 86`), coprimality at `q = 19` (ruling out `r = 114`),
  and the cofactor bound `(2 ^ 65 + 1) / (3 * 11 * 131 * 2731) < 200000 ^ 3` (ruling out `r = 66`)
  raises the cubic cofactor bound to `118 ≤ r`.
* When `p ∣ r`, writing `r = p * s` (so `n = p ^ 4 * s`), `p` lifts to a quartic super-Wieferich
  prime with `p ^ 4 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 4 ∣ 2 ^ k + 1`, `p ^ 4 ∣ 2 ^ (s - 1) + 1`,
  `77 ≤ k`, `k ∣ s - 1`, `s % 16 ∈ {2, 6}`, and the quartic-residue obstruction
  `∃ x : ZMod k_q, x ^ 4 = (s : ZMod k_q)` at every odd prime `q ∣ n`. Combining these with
  `(2 ^ 85 + 1) / (3 * 11 * 43691) < 200000 ^ 4` raises the quartic cofactor bound to `358 ≤ s`.

This splits `mo-326123.R1.H2.R1.H2.R1.H2` into:
* `H1`: no prime `p` with `200000 ≤ p < 600000` and `p % 8 = 3` satisfies
  `p ^ 3 ∣ 2 ^ ((p - 1) / 2) + 1`.
* `H2`: quartic super-Wieferich branch (`p ^ 4 ∣ n`, `600000 ≤ p`, `77 ≤ k`, `358 ≤ s`).
* `H3`: exact-cube super-Wieferich branch (`Nat.Coprime p r`, `600000 ≤ p`, `59 ≤ k`, `118 ≤ r`).
-/

namespace OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1

/-- Power formula in a commutative ring when `a ^ 2 = 0`: `(1 + a) ^ j = 1 + j * a`. -/
private theorem one_add_pow_of_sq_zero {R : Type*} [CommRing R] {a : R} (ha : a ^ 2 = 0) :
    ∀ j : ℕ, (1 + a) ^ j = 1 + (j : R) * a
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, one_add_pow_of_sq_zero ha j]
    push_cast
    linear_combination (j : R) * ha

/-- Power formula in a commutative ring when `a ^ 4 = 0`. -/
private theorem one_add_pow_of_fourth_zero {R : Type*} [CommRing R] {a : R} (ha : a ^ 4 = 0) :
    ∀ j : ℕ, (1 + a) ^ j =
      1 + (j : R) * a + (Nat.choose j 2 : R) * a ^ 2 + (Nat.choose j 3 : R) * a ^ 3
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, one_add_pow_of_fourth_zero ha j,
      Nat.choose_succ_succ j 1, Nat.choose_one_right,
      Nat.choose_succ_succ j 2]
    push_cast
    linear_combination (Nat.choose j 3 : R) * ha

/-- If `p ≥ 5` is prime and `x : ZMod (p ^ 4)` projects to `1` in `ZMod p`, then `x ^ (p ^ 3) = 1`. -/
private theorem pow_p_cube_eq_one_mod_fourth {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {x : ZMod (p ^ 4)}
    (hx : ZMod.castHom (dvd_pow_self p (by norm_num : 4 ≠ 0)) (ZMod p) x = 1) :
    x ^ (p ^ 3) = 1 := by
  have : NeZero (p ^ 4) := ⟨pow_ne_zero 4 hp.ne_zero⟩
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | ho
    · omega
    · exact ho
  have hsub : ZMod.castHom (dvd_pow_self p (by norm_num : 4 ≠ 0)) (ZMod p) (x - 1) = 0 := by
    rw [map_sub, map_one, hx, sub_self]
  set v : ℕ := (x - 1).val with hvdef
  have hv_cast : ((v : ℕ) : ZMod (p ^ 4)) = x - 1 := ZMod.natCast_zmod_val (x - 1)
  have hvp : ((v : ℕ) : ZMod p) = 0 := by
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 4 ≠ 0)) (ZMod p)) hv_cast
    simpa [hsub] using h1
  have hpdvd : p ∣ v := (ZMod.natCast_eq_zero_iff v p).1 hvp
  obtain ⟨c, hc⟩ := hpdvd
  have ha : x - 1 = (p : ZMod (p ^ 4)) * (c : ZMod (p ^ 4)) := by
    rw [← hv_cast, hc]
    push_cast
    rfl
  have hp4 : ((p : ZMod (p ^ 4)) ^ 4) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ 4) (p ^ 4)).2 dvd_rfl
  have ha4 : (x - 1) ^ 4 = 0 := by
    rw [ha]
    linear_combination (c : ZMod (p ^ 4)) ^ 4 * hp4
  have hx1 : x = 1 + (x - 1) := by ring
  have hch2 : Nat.choose p 2 = p * ((p - 1) / 2) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_assoc p (by omega)
  have hch3_dvd : p ∣ Nat.choose p 3 := hp.dvd_choose_self (by norm_num) (by omega)
  obtain ⟨t, ht⟩ := hch3_dvd
  set d : ZMod (p ^ 4) :=
    (c : ZMod (p ^ 4)) + (p : ZMod (p ^ 4)) * (((p - 1) / 2 : ℕ) : ZMod (p ^ 4)) * (c : ZMod (p ^ 4)) ^ 2
  have hxp : x ^ p = 1 + (p : ZMod (p ^ 4)) ^ 2 * d := by
    rw [hx1, one_add_pow_of_fourth_zero ha4 p, hch2, ht, ha]
    push_cast
    dsimp only [d]
    linear_combination (t : ZMod (p ^ 4)) * (c : ZMod (p ^ 4)) ^ 3 * hp4
  have hb2 : ((p : ZMod (p ^ 4)) ^ 2 * d) ^ 2 = 0 := by
    linear_combination d ^ 2 * hp4
  have hxp2 : x ^ (p ^ 2) = 1 + (p : ZMod (p ^ 4)) ^ 3 * d := by
    rw [sq, pow_mul, hxp, one_add_pow_of_sq_zero hb2 p]
    ring
  have hc2 : ((p : ZMod (p ^ 4)) ^ 3 * d) ^ 2 = 0 := by
    linear_combination (p : ZMod (p ^ 4)) ^ 2 * d ^ 2 * hp4
  have hp3eq : p ^ 3 = p ^ 2 * p := by ring
  rw [hp3eq, pow_mul, hxp2, one_add_pow_of_sq_zero hc2 p]
  linear_combination d * hp4

/-- If `p % 8 = 3` and `(p * t) % 16 ∈ {2, 6}`, then `t % 16 ∈ {2, 6}`. -/
private theorem cofactor_mod_sixteen_div {p t : ℕ} (hp8 : p % 8 = 3)
    (hpt : (p * t) % 16 = 2 ∨ (p * t) % 16 = 6) : t % 16 = 2 ∨ t % 16 = 6 := by
  have hmul : (p * t) % 16 = (p % 16 * (t % 16)) % 16 := Nat.mul_mod p t 16
  have hp16 : p % 16 = 3 ∨ p % 16 = 11 := by omega
  rcases hp16 with hp3 | hp11
  · rw [hp3] at hmul; omega
  · rw [hp11] at hmul; omega

/-- If `n = p ^ e * t` divides `2 ^ n + 2` and `q ∣ n` is an odd prime with
`orderOf (2 : ZMod q) % 4 = 2`, then `t` is an `e`-th power in `ZMod (orderOf (2 : ZMod q) / 2)`. -/
private theorem pow_residue_of_dvd {e p t q : ℕ} (he : 1 ≤ e) (hp : p.Prime) (htpos : 0 < t)
    (hdvd : p ^ e * t ∣ 2 ^ (p ^ e * t) + 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqn : q ∣ p ^ e * t) (hord4 : orderOf (2 : ZMod q) % 4 = 2) :
    ∃ x : ZMod (orderOf (2 : ZMod q) / 2),
      x ^ e = (t : ZMod (orderOf (2 : ZMod q) / 2)) := by
  have := Fact.mk hq
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h2
    have hdv := (ZMod.natCast_eq_zero_iff 2 q).1 h2'
    have := Nat.le_of_dvd (by norm_num) hdv
    have := hq.two_le
    omega
  have h1le : 1 ≤ p ^ e * t := by
    have hp1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
    nlinarith
  have h1 : (2 : ZMod q) ^ (p ^ e * t - 1) = -1 := by
    have hM : q ∣ 2 ^ ((p ^ e * t - 1) + 1) + 2 := by
      rw [Nat.sub_add_cancel h1le]
      exact hqn.trans hdvd
    exact OMA.R_mo_326123_R1.two_pow_eq_neg_one hM (Ne.isUnit h2ne)
  have hd_2n : orderOf (2 : ZMod q) ∣ 2 * (p ^ e * t - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, h1]
    norm_num
  set kq := orderOf (2 : ZMod q) / 2 with hkqdef
  have hkq_dvd : kq ∣ p ^ e * t - 1 := by
    have h2 : 2 * kq ∣ 2 * (p ^ e * t - 1) := by
      rw [show 2 * kq = orderOf (2 : ZMod q) by omega]
      exact hd_2n
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
  have h0 : ((p ^ e * t - 1 : ℕ) : ZMod kq) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hkq_dvd
  rw [Nat.cast_sub h1le] at h0
  push_cast at h0
  have hpt1 : (p : ZMod kq) ^ e * (t : ZMod kq) = 1 := sub_eq_zero.1 h0
  refine ⟨(p : ZMod kq) ^ (e - 1) * (t : ZMod kq), ?_⟩
  calc ((p : ZMod kq) ^ (e - 1) * (t : ZMod kq)) ^ e
      = (p : ZMod kq) ^ ((e - 1) * e) * (t : ZMod kq) ^ e := by rw [mul_pow, ← pow_mul]
    _ = (p : ZMod kq) ^ (e * (e - 1)) * (t : ZMod kq) ^ ((e - 1) + 1) := by
        rw [mul_comm (e - 1) e, Nat.sub_add_cancel he]
    _ = ((p : ZMod kq) ^ e) ^ (e - 1) * ((t : ZMod kq) ^ (e - 1) * (t : ZMod kq)) := by
        rw [pow_mul, pow_succ]
    _ = ((p : ZMod kq) ^ e * (t : ZMod kq)) ^ (e - 1) * (t : ZMod kq) := by
        rw [mul_pow]; ring
    _ = (t : ZMod kq) := by rw [hpt1, one_pow, one_mul]

/-- Quartic super-Wieferich lifting when `n = p ^ 4 * s` divides `2 ^ n + 2`:
`p ^ 4 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 4 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`, and
`p ^ 4 ∣ 2 ^ (s - 1) + 1`. -/
private theorem quartic_wieferich_of_dvd {s p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp8 : p % 8 = 3)
    (hs4 : s % 4 = 2) (hdvd : p ^ 4 * s ∣ 2 ^ (p ^ 4 * s) + 2)
    (hord4 : orderOf (2 : ZMod p) % 4 = 2) :
    p ^ 4 ∣ 2 ^ ((p - 1) / 2) + 1 ∧
      p ^ 4 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 ∧
      p ^ 4 ∣ 2 ^ (s - 1) + 1 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hcop2 : Nat.Coprime 2 (p ^ 4) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  set u₄ : (ZMod (p ^ 4))ˣ := ZMod.unitOfCoprime 2 hcop2 with hu₄def
  have hu₄ : ((u₄ : ZMod (p ^ 4))) = 2 := by
    rw [hu₄def, ZMod.coe_unitOfCoprime]
    norm_num
  have hpos : 1 ≤ p ^ 4 * s := by
    have : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p hp.pos
    have : 2 ≤ s := by omega
    nlinarith
  have hM : p ^ 4 ∣ 2 ^ ((p ^ 4 * s - 1) + 1) + 2 := by
    rw [Nat.sub_add_cancel hpos]
    exact (dvd_mul_right (p ^ 4) s).trans hdvd
  have h2ns : (2 : ZMod (p ^ 4)) ^ (p ^ 4 * s - 1) = -1 :=
    OMA.R_mo_326123_R1.two_pow_eq_neg_one hM (hu₄ ▸ u₄.isUnit)
  have hu₄_ns : u₄ ^ (p ^ 4 * s - 1) = -1 := by
    ext
    rw [Units.val_pow_eq_pow_val, hu₄, h2ns, Units.val_neg, Units.val_one]
  set d₄ := orderOf u₄ with hd₄def
  have hd₄_2ns : d₄ ∣ 2 * (p ^ 4 * s - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₄_ns, neg_one_sq]
  have hd₄_phi : d₄ ∣ p ^ 3 * (p - 1) := by
    have h := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u₄)
    simpa [Nat.totient_prime_pow hp (by norm_num : 0 < 4)] using h
  have hnotp : ¬ p ∣ 2 * (p ^ 4 * s - 1) := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h2 | hns
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
    · have hpn : p ∣ (p ^ 4 * s - 1) + 1 := by
        rw [Nat.sub_add_cancel hpos]
        exact (dvd_pow_self p (by norm_num : 4 ≠ 0)).trans (dvd_mul_right (p ^ 4) s)
      have hp1 : p ∣ 1 := (Nat.dvd_add_right hns).1 hpn
      exact hp.one_lt.ne' (Nat.dvd_one.1 hp1)
  have hcop_d₄_p : Nat.Coprime d₄ p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hp).2
    intro h
    exact hnotp (h.trans hd₄_2ns)
  have hd₄_pm1 : d₄ ∣ p - 1 := (hcop_d₄_p.pow_right 3).dvd_of_dvd_mul_left hd₄_phi
  have hu₄_pm1 : u₄ ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.1 hd₄_pm1
  have hexp : p ^ 4 * s - 1 = (p - 1) * ((p ^ 3 + p ^ 2 + p + 1) * s) + (s - 1) := by
    zify [hpos, show 1 ≤ p by omega, show 1 ≤ s by omega]
    ring
  have hu₄_s : u₄ ^ (s - 1) = -1 := by
    rw [hexp, pow_add, pow_mul, hu₄_pm1, one_pow, one_mul] at hu₄_ns
    exact hu₄_ns
  set d := orderOf (2 : ZMod p) with hddef
  set k := d / 2 with hkdef
  have hd2k : d = 2 * k := by omega
  have hkodd : Odd k := Nat.odd_iff.2 (by omega)
  have hd_dvd_d₄ : d ∣ d₄ := by
    apply orderOf_dvd_of_pow_eq_one
    have h1 : ((u₄ ^ d₄ : (ZMod (p ^ 4))ˣ) : ZMod (p ^ 4)) = 1 := by
      rw [hd₄def, pow_orderOf_eq_one, Units.val_one]
    rw [Units.val_pow_eq_pow_val, hu₄] at h1
    have h2 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 4 ≠ 0)) (ZMod p)) h1
    rw [map_pow, map_ofNat, map_one] at h2
    exact h2
  have hd₄_dvd_dp3 : d₄ ∣ d * p ^ 3 := by
    apply orderOf_dvd_of_pow_eq_one
    ext
    rw [Units.val_pow_eq_pow_val, hu₄, Units.val_one, pow_mul]
    apply pow_p_cube_eq_one_mod_fourth hp hp5
    rw [map_pow, map_ofNat, hddef, pow_orderOf_eq_one]
  have hd₄_dvd_d : d₄ ∣ d := (hcop_d₄_p.pow_right 3).dvd_of_dvd_mul_right hd₄_dvd_dp3
  have hd₄_eq_d : d₄ = d := Nat.dvd_antisymm hd₄_dvd_d hd_dvd_d₄
  have hd₄_2s : d₄ ∣ 2 * (s - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₄_s, neg_one_sq]
  have hk_s : k ∣ s - 1 := by
    rw [hd₄_eq_d, hd2k] at hd₄_2s
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd₄_2s
  obtain ⟨u, hu⟩ := hk_s
  have huodd : Odd u := by
    have hku : (k * u) % 2 = 1 := by rw [← hu]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hku
    exact Nat.odd_iff.2 hku
  have hu₄_k : u₄ ^ k = -1 := by
    have hx2 : (u₄ ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hd2k, ← hd₄_eq_d, hd₄def, pow_orderOf_eq_one]
    obtain ⟨t, ht⟩ := huodd
    have hcalc : u₄ ^ (s - 1) = u₄ ^ k := by
      rw [hu, pow_mul, ht, pow_add, pow_mul, hx2, one_pow, one_mul, pow_one]
    rw [← hcalc, hu₄_s]
  have hk_pm1 : k ∣ (p - 1) / 2 := by
    have h1 : 2 * k ∣ 2 * ((p - 1) / 2) := by
      rw [← hd2k, ← hd₄_eq_d, show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact hd₄_pm1
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
  obtain ⟨v, hv⟩ := hk_pm1
  have hvodd : Odd v := by
    have hkv : (k * v) % 2 = 1 := by rw [← hv]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hkv
    exact Nat.odd_iff.2 hkv
  have hu₄_half : u₄ ^ ((p - 1) / 2) = -1 := by
    rw [hv, pow_mul, hu₄_k, hvodd.neg_one_pow]
  have to_dvd : ∀ e : ℕ, u₄ ^ e = -1 → p ^ 4 ∣ 2 ^ e + 1 := by
    intro e he
    have h2e : (2 : ZMod (p ^ 4)) ^ e = -1 := by
      have := congrArg (fun w : (ZMod (p ^ 4))ˣ => (w : ZMod (p ^ 4))) he
      simpa [Units.val_pow_eq_pow_val, hu₄] using this
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h2e]
    ring
  exact ⟨to_dvd _ hu₄_half, to_dvd _ hu₄_k, to_dvd _ hu₄_s⟩

/-- If `2 ^ a = 1` in `ZMod q` for an odd `a`, then `orderOf (2 : ZMod q) % 4 ≠ 2`. -/
private theorem order_mod_four_ne_two_of_pow_odd {q a : ℕ} (ha : a % 2 = 1)
    (hpow : (2 : ZMod q) ^ a = 1) : orderOf (2 : ZMod q) % 4 ≠ 2 := by
  intro hord
  have hd : orderOf (2 : ZMod q) ∣ a := orderOf_dvd_of_pow_eq_one hpow
  have h2d : 2 ∣ orderOf (2 : ZMod q) := by omega
  have h2a : 2 ∣ a := h2d.trans hd
  omega

/-- If `2 ^ (4 * b) = 1` and `2 ^ (2 * b) ≠ 1` in `ZMod q`, then `orderOf (2 : ZMod q) % 4 ≠ 2`. -/
private theorem order_mod_four_ne_two_of_pow_even {q b : ℕ}
    (h4 : (2 : ZMod q) ^ (4 * b) = 1) (h2 : (2 : ZMod q) ^ (2 * b) ≠ 1) :
    orderOf (2 : ZMod q) % 4 ≠ 2 := by
  intro hord
  set k := orderOf (2 : ZMod q) / 2
  have hdk : orderOf (2 : ZMod q) = 2 * k := by omega
  have hkodd : Nat.Coprime k 2 := Nat.coprime_two_right.2 (Nat.odd_iff.2 (by omega))
  have hd4 : 2 * k ∣ 2 * (2 * b) := by
    rw [← hdk, show 2 * (2 * b) = 4 * b by ring]
    exact orderOf_dvd_of_pow_eq_one h4
  have hk2b : k ∣ 2 * b := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd4
  have hkb : k ∣ b := hkodd.dvd_of_dvd_mul_left hk2b
  have h2k2b : orderOf (2 : ZMod q) ∣ 2 * b := by
    rw [hdk]
    exact Nat.mul_dvd_mul_left 2 hkb
  exact h2 (orderOf_dvd_iff_pow_eq_one.1 h2k2b)

/-- Prime-factor detection for `orderOf (2 : ZMod q) / 2`: if `2 ^ (2 * (ℓ ^ a * b)) = 1` and
`2 ^ (2 * b) ≠ 1` in `ZMod q` with `ℓ` prime and `orderOf (2 : ZMod q) % 4 = 2`, then
`ℓ ∣ orderOf (2 : ZMod q) / 2`. -/
private theorem prime_dvd_half_order {q ℓ a b : ℕ} (hℓ : ℓ.Prime)
    (hord : orderOf (2 : ZMod q) % 4 = 2)
    (hpow1 : (2 : ZMod q) ^ (2 * (ℓ ^ a * b)) = 1)
    (hpow2 : (2 : ZMod q) ^ (2 * b) ≠ 1) :
    ℓ ∣ orderOf (2 : ZMod q) / 2 := by
  set k := orderOf (2 : ZMod q) / 2
  have hdk : orderOf (2 : ZMod q) = 2 * k := by omega
  have hd : 2 * k ∣ 2 * (ℓ ^ a * b) := by
    rw [← hdk]
    exact orderOf_dvd_of_pow_eq_one hpow1
  have hk : k ∣ ℓ ^ a * b := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd
  by_contra hnot
  have hcop : Nat.Coprime k ℓ := (Nat.Prime.coprime_iff_not_dvd hℓ).2 hnot |>.symm
  have hkb : k ∣ b := (hcop.pow_right a).dvd_of_dvd_mul_left hk
  have hd2b : orderOf (2 : ZMod q) ∣ 2 * b := by
    rw [hdk]
    exact Nat.mul_dvd_mul_left 2 hkb
  exact hpow2 (orderOf_dvd_iff_pow_eq_one.1 hd2b)

/-- Projecting a `d`-th power witness from `ZMod kq` to `ZMod ℓ` when `ℓ ∣ kq`. -/
private theorem not_pow_of_mod_dvd {kq ℓ d t : ℕ} (hℓ : ℓ ∣ kq)
    (hno : ∀ x : ZMod ℓ, x ^ d ≠ (t : ZMod ℓ)) :
    ¬ ∃ x : ZMod kq, x ^ d = (t : ZMod kq) := by
  rintro ⟨x, hx⟩
  have hproj := congrArg (ZMod.castHom hℓ (ZMod ℓ)) hx
  rw [map_pow, map_natCast] at hproj
  exact hno _ hproj

/-- Fermat helper for concrete odd primes: `(2 : ZMod q) ^ (q - 1) = 1`. -/
private theorem two_pow_pred_eq_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    (2 : ZMod q) ^ (q - 1) = 1 := by
  have := Fact.mk hq
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h2
    have hdv := (ZMod.natCast_eq_zero_iff 2 q).1 h2'
    have := Nat.le_of_dvd (by norm_num) hdv
    have := hq.two_le
    omega
  exact ZMod.pow_card_sub_one_eq_one h2ne

/-- Unconditional improvement of the cubic cofactor bound from `60 ≤ r` to `118 ≤ r`. -/
private theorem cubic_cofactor_ge_118 {r p : ℕ} (hp : p.Prime) (hp200000 : 200000 ≤ p)
    (hr16 : r % 16 = 2 ∨ r % 16 = 6) (hr60 : 60 ≤ r) (hpr3 : p ^ 3 ∣ 2 ^ (r - 1) + 1)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 3 * r →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 3 * r) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 3 = (r : ZMod (orderOf (2 : ZMod q) / 2))) :
    118 ≤ r := by
  have hne66 : r ≠ 66 := by
    intro h66
    subst h66
    have hfac65 : 2 ^ 65 + 1 = (3 * 11 * 131 * 2731) * 3124947910241 := by norm_num
    change p ^ 3 ∣ 2 ^ 65 + 1 at hpr3
    rw [hfac65] at hpr3
    have hcop_q : ∀ q : ℕ, 1 ≤ q → q < 200000 → Nat.Coprime p q := by
      intro q hq1 hqlt
      refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdv => ?_
      have := Nat.le_of_dvd (by omega) hdv
      omega
    have hcop : Nat.Coprime (p ^ 3) (3 * 11 * 131 * 2731) := by
      refine Nat.Coprime.pow_left 3 ?_
      refine ((hcop_q 3 (by norm_num) (by norm_num)).mul_right
        (hcop_q 11 (by norm_num) (by norm_num))).mul_right
        ((hcop_q 131 (by norm_num) (by norm_num)).mul_right
        (hcop_q 2731 (by norm_num) (by norm_num))) |> fun h => by
          simpa [mul_assoc] using h
    have hdvd_rem : p ^ 3 ∣ 3124947910241 := hcop.dvd_of_dvd_mul_left hpr3
    have hle : p ^ 3 ≤ 3124947910241 := Nat.le_of_dvd (by norm_num) hdvd_rem
    have hlo : 200000 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp200000 3
    norm_num at hlo
    omega
  have hne70 : r ≠ 70 := by
    intro h70; subst h70
    have h := (hfac 5 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)).1
    omega
  have hne82 : r ≠ 82 := by
    intro h82; subst h82
    have hord := (hfac 41 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)).2.1
    exact order_mod_four_ne_two_of_pow_even (q := 41) (b := 5)
      (by decide +kernel) (by decide +kernel) hord
  have hne86 : r ≠ 86 := by
    intro h86; subst h86
    have hinfo := hfac 43 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h7 : 7 ∣ orderOf (2 : ZMod 43) / 2 :=
      prime_dvd_half_order (q := 43) (ℓ := 7) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (by decide +kernel) (by decide +kernel)
    exact not_pow_of_mod_dvd h7 (by decide +kernel) hinfo.2.2.2
  have hne98 : r ≠ 98 := by
    intro h98; subst h98
    have h := (hfac 7 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)).1
    omega
  have hne102 : r ≠ 102 := by
    intro h102; subst h102
    have hord := (hfac 17 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)).2.1
    exact order_mod_four_ne_two_of_pow_even (q := 17) (b := 2)
      (by decide +kernel) (by decide +kernel) hord
  have hne114 : r ≠ 114 := by
    intro h114; subst h114
    have hinfo := hfac 19 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 19) / 2 :=
      prime_dvd_half_order (q := 19) (ℓ := 3) (a := 2) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 3 * 114 := dvd_mul_of_dvd_right (by norm_num) _
    have h3g : 3 ∣ Nat.gcd (orderOf (2 : ZMod 19) / 2) (p ^ 3 * 114) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at h3g
    norm_num at h3g
  omega

/-- Unconditional improvement of the quartic cofactor bound from `78 ≤ s` to `358 ≤ s`. -/
private theorem quartic_cofactor_ge_358 {s p : ℕ} (hp : p.Prime) (hp200000 : 200000 ≤ p)
    (hs16 : s % 16 = 2 ∨ s % 16 = 6) (hs78 : 78 ≤ s) (hps4 : p ^ 4 ∣ 2 ^ (s - 1) + 1)
    (hdvd : p ^ 4 * s ∣ 2 ^ (p ^ 4 * s) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 4 * s →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 4 * s) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 4 = (s : ZMod (orderOf (2 : ZMod q) / 2))) :
    358 ≤ s := by
  have hpos : 0 < p ^ 4 * s := by
    have : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p hp.pos
    nlinarith
  have hnot5 : ¬ 5 ∣ s := fun h => by
    have h8 := (hfac 5 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot7 : ¬ 7 ∣ s := fun h => by
    have h8 := (hfac 7 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot13 : ¬ 13 ∣ s := fun h => by
    have h8 := (hfac 13 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot9 : ¬ 9 ∣ s := fun h => by
    have h3sq : 3 ^ 2 ∣ p ^ 4 * s := dvd_mul_of_dvd_right (by simpa using h) _
    have hw3 := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) h3sq
    norm_num at hw3
  have hnot121 : ¬ 121 ∣ s := fun h => by
    have h11sq : 11 ^ 2 ∣ p ^ 4 * s := dvd_mul_of_dvd_right (by simpa using h) _
    have hw11 := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) h11sq
    norm_num at hw11
  have hnot17 : ¬ 17 ∣ s := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 17) (b := 2) (by decide +kernel) (by decide +kernel)
      (hfac 17 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot41 : ¬ 41 ∣ s := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 41) (b := 5) (by decide +kernel) (by decide +kernel)
      (hfac 41 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot73 : ¬ 73 ∣ s := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 73) (a := 9) (by norm_num) (by decide +kernel)
      (hfac 73 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot89 : ¬ 89 ∣ s := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 89) (a := 11) (by norm_num) (by decide +kernel)
      (hfac 89 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot97 : ¬ 97 ∣ s := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 97) (b := 12) (by decide +kernel) (by decide +kernel)
      (hfac 97 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot113 : ¬ 113 ∣ s := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 113) (b := 7) (by decide +kernel) (by decide +kernel)
      (hfac 113 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot137 : ¬ 137 ∣ s := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 137) (b := 17) (by decide +kernel) (by decide +kernel)
      (hfac 137 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne86 : s ≠ 86 := by
    intro h86; subst h86
    have hfac85 : 2 ^ 85 + 1 = (3 * 11 * 43691) * 26831423036065352611 := by norm_num
    rw [hfac85] at hps4
    have hcop_q : ∀ q : ℕ, 1 ≤ q → q < 200000 → Nat.Coprime p q := by
      intro q hq1 hqlt
      refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdv => ?_
      have := Nat.le_of_dvd (by omega) hdv
      omega
    have hcop : Nat.Coprime (p ^ 4) (3 * 11 * 43691) := by
      refine Nat.Coprime.pow_left 4 ?_
      exact ((hcop_q 3 (by norm_num) (by norm_num)).mul_right
        (hcop_q 11 (by norm_num) (by norm_num))).mul_right
        (hcop_q 43691 (by norm_num) (by norm_num))
    have hdvd_rem : p ^ 4 ∣ 26831423036065352611 := hcop.dvd_of_dvd_mul_left hps4
    have hle : p ^ 4 ≤ 26831423036065352611 := Nat.le_of_dvd (by norm_num) hdvd_rem
    have hlo : 200000 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp200000 4
    norm_num at hlo
    omega
  have hne114 : s ≠ 114 := by
    intro h114; subst h114
    have hinfo := hfac 19 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 19) / 2 :=
      prime_dvd_half_order (q := 19) (ℓ := 3) (a := 2) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 4 * 114 := dvd_mul_of_dvd_right (by norm_num) _
    have h3g : 3 ∣ Nat.gcd (orderOf (2 : ZMod 19) / 2) (p ^ 4 * 114) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at h3g
    norm_num at h3g
  have hne118 : s ≠ 118 := by
    intro h118; subst h118
    have hinfo := hfac 59 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h29 : 29 ∣ orderOf (2 : ZMod 59) / 2 :=
      prime_dvd_half_order (q := 59) (ℓ := 29) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h29 (by decide +kernel) hinfo.2.2.2
  have hne134 : s ≠ 134 := by
    intro h134; subst h134
    have hinfo := hfac 67 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 67) / 2 :=
      prime_dvd_half_order (q := 67) (ℓ := 3) (a := 1) (b := 11)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne166 : s ≠ 166 := by
    intro h166; subst h166
    have hinfo := hfac 83 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h41 : 41 ∣ orderOf (2 : ZMod 83) / 2 :=
      prime_dvd_half_order (q := 83) (ℓ := 41) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h41 (by decide +kernel) hinfo.2.2.2
  have hne214 : s ≠ 214 := by
    intro h214; subst h214
    have hinfo := hfac 107 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h53 : 53 ∣ orderOf (2 : ZMod 107) / 2 :=
      prime_dvd_half_order (q := 107) (ℓ := 53) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h53 (by decide +kernel) hinfo.2.2.2
  have hne258 : s ≠ 258 := by
    intro h258; subst h258
    have hinfo := hfac 43 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h7 : 7 ∣ orderOf (2 : ZMod 43) / 2 :=
      prime_dvd_half_order (q := 43) (ℓ := 7) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (by decide +kernel) (by decide +kernel)
    exact not_pow_of_mod_dvd h7 (by decide +kernel) hinfo.2.2.2
  have hne262 : s ≠ 262 := by
    intro h262; subst h262
    have hinfo := hfac 131 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 131) / 2 :=
      prime_dvd_half_order (q := 131) (ℓ := 5) (a := 1) (b := 13)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h5 (by decide +kernel) hinfo.2.2.2
  have hne278 : s ≠ 278 := by
    intro h278; subst h278
    have hinfo := hfac 139 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 139) / 2 :=
      prime_dvd_half_order (q := 139) (ℓ := 3) (a := 1) (b := 23)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne326 : s ≠ 326 := by
    intro h326; subst h326
    have hinfo := hfac 163 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 163) / 2 :=
      prime_dvd_half_order (q := 163) (ℓ := 3) (a := 4) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne354 : s ≠ 354 := by
    intro h354; subst h354
    have hinfo := hfac 59 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h29 : 29 ∣ orderOf (2 : ZMod 59) / 2 :=
      prime_dvd_half_order (q := 59) (ℓ := 29) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h29 (by decide +kernel) hinfo.2.2.2
  by_contra hlt
  have hcases :
      s = 82 ∨ s = 86 ∨ s = 98 ∨ s = 102 ∨ s = 114 ∨ s = 118 ∨
      s = 130 ∨ s = 134 ∨ s = 146 ∨ s = 150 ∨ s = 162 ∨ s = 166 ∨
      s = 178 ∨ s = 182 ∨ s = 194 ∨ s = 198 ∨ s = 210 ∨ s = 214 ∨
      s = 226 ∨ s = 230 ∨ s = 242 ∨ s = 246 ∨ s = 258 ∨ s = 262 ∨
      s = 274 ∨ s = 278 ∨ s = 290 ∨ s = 294 ∨ s = 306 ∨ s = 310 ∨
      s = 322 ∨ s = 326 ∨ s = 338 ∨ s = 342 ∨ s = 354 := by
    clear hnot5 hnot7 hnot13 hnot9 hnot121 hnot17 hnot41 hnot73 hnot89 hnot97 hnot113 hnot137
      hne86 hne114 hne118 hne134 hne166 hne214 hne258 hne262 hne278 hne326 hne354
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hnot41 (by decide)
  · exact hne86 rfl
  · exact hnot7 (by decide)
  · exact hnot17 (by decide)
  · exact hne114 rfl
  · exact hne118 rfl
  · exact hnot5 (by decide)
  · exact hne134 rfl
  · exact hnot73 (by decide)
  · exact hnot5 (by decide)
  · exact hnot9 (by decide)
  · exact hne166 rfl
  · exact hnot89 (by decide)
  · exact hnot7 (by decide)
  · exact hnot97 (by decide)
  · exact hnot9 (by decide)
  · exact hnot5 (by decide)
  · exact hne214 rfl
  · exact hnot113 (by decide)
  · exact hnot5 (by decide)
  · exact hnot121 (by decide)
  · exact hnot41 (by decide)
  · exact hne258 rfl
  · exact hne262 rfl
  · exact hnot137 (by decide)
  · exact hne278 rfl
  · exact hnot5 (by decide)
  · exact hnot7 (by decide)
  · exact hnot9 (by decide)
  · exact hnot5 (by decide)
  · exact hnot7 (by decide)
  · exact hne326 rfl
  · exact hnot13 (by decide)
  · exact hnot9 (by decide)
  · exact hne354 rfl

/-- No prime `p` with `200000 ≤ p < 600000` and `p % 8 = 3` satisfies
`p ^ 3 ∣ 2 ^ ((p - 1) / 2) + 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 200000 ≤ p → p < 600000 → p % 8 = 3 →
    ¬ p ^ 3 ∣ 2 ^ ((p - 1) / 2) + 1

/-- Quartic super-Wieferich branch (`p ^ 4 ∣ n`, writing `n = p ^ 4 * s`) with `600000 ≤ p`,
`p % 8 = 3`, `p ^ 4 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 4 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`,
`p ^ 4 ∣ 2 ^ (s - 1) + 1`, `s % 16 ∈ {2, 6}`, `358 ≤ s`, `77 ≤ orderOf (2 : ZMod p) / 2`,
`orderOf (2 : ZMod p) / 2 ∣ s - 1`, and coprimality + quartic-residue constraints at every odd
prime divisor `q ∣ p ^ 4 * s`. -/
def H2 : Prop :=
  ∀ s p : ℕ, p.Prime → 600000 ≤ p → p % 8 = 3 →
    p ^ 4 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 4 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 4 ∣ 2 ^ (s - 1) + 1 →
    (s % 16 = 2 ∨ s % 16 = 6) → 358 ≤ s →
    77 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ s - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 4 * s →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 4 * s) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 4 = (s : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 4 * s ∣ 2 ^ (p ^ 4 * s) + 2)

/-- Exact-cube super-Wieferich branch (`p ^ 3 ∥ n`, writing `n = p ^ 3 * r` with `Nat.Coprime p r`),
with `600000 ≤ p`, `p % 8 = 3`, `p ^ 3 ∣ 2 ^ ((p - 1) / 2) + 1`,
`p ^ 3 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`, `p ^ 3 ∣ 2 ^ (r - 1) + 1`, `r % 16 ∈ {2, 6}`,
`118 ≤ r`, `59 ≤ orderOf (2 : ZMod p) / 2`, `orderOf (2 : ZMod p) / 2 ∣ r - 1`, and coprimality +
cubic-residue constraints at every odd prime divisor `q ∣ p ^ 3 * r`. -/
def H3 : Prop :=
  ∀ r p : ℕ, p.Prime → 600000 ≤ p → p % 8 = 3 → Nat.Coprime p r →
    p ^ 3 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 3 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 3 ∣ 2 ^ (r - 1) + 1 →
    (r % 16 = 2 ∨ r % 16 = 6) → 118 ≤ r →
    59 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ r - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 3 * r →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 3 * r) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 3 = (r : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 3 * r ∣ 2 ^ (p ^ 3 * r) + 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_326123_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 m p hp hp200000 hp8 hpm_dvd hw3 hpk3 hpm3 hm16 hm86 hk37 hk_m hfac hdvd
  have hp600000 : 600000 ≤ p := by
    by_contra hlt
    exact h1 p hp hp200000 (by omega) hp8 hw3
  obtain ⟨r, rfl⟩ := hpm_dvd
  have hneq : p ^ 2 * (p * r) = p ^ 3 * r := by ring
  rw [hneq] at hfac hdvd
  have hr16 : r % 16 = 2 ∨ r % 16 = 6 := cofactor_mod_sixteen_div hp8 hm16
  have hrpos : 0 < r := by omega
  have hp_dvd_n : p ∣ p ^ 3 * r :=
    (dvd_pow_self p (by norm_num : 3 ≠ 0)).trans (dvd_mul_right _ _)
  have hp_ord4 : orderOf (2 : ZMod p) % 4 = 2 := (hfac p hp (by omega) hp_dvd_n).2.1
  set k := orderOf (2 : ZMod p) / 2 with hkdef
  have hkodd : k % 2 = 1 := by omega
  have hk_pm1 : k ∣ p - 1 := by
    have h2p : (2 : ZMod p) ^ (p - 1) = 1 := two_pow_pred_eq_one hp (by omega)
    have hd : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one h2p
    have h2k : 2 * k = orderOf (2 : ZMod p) := by omega
    exact (dvd_mul_left k 2).trans (h2k ▸ hd)
  have hk_r : k ∣ r - 1 := by
    have hpr : p * r - 1 = (p - 1) * r + (r - 1) := by
      have : 1 ≤ p * r := by nlinarith
      zify [this, show 1 ≤ p by omega, show 1 ≤ r by omega]
      ring
    rw [hpr] at hk_m
    exact (Nat.dvd_add_right (hk_pm1.mul_right r)).1 hk_m
  have hpr3 : p ^ 3 ∣ 2 ^ (r - 1) + 1 := by
    have h2hw : (2 : ZMod (p ^ 3)) ^ ((p - 1) / 2) = -1 := by
      have h0 : ((2 ^ ((p - 1) / 2) + 1 : ℕ) : ZMod (p ^ 3)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 hw3
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
    have h2pm1 : (2 : ZMod (p ^ 3)) ^ (p - 1) = 1 := by
      rw [show p - 1 = ((p - 1) / 2) * 2 by omega, pow_mul, h2hw]
      norm_num
    have h2m : (2 : ZMod (p ^ 3)) ^ (p * r - 1) = -1 := by
      have h0 : ((2 ^ (p * r - 1) + 1 : ℕ) : ZMod (p ^ 3)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 hpm3
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hpr : p * r - 1 = (p - 1) * r + (r - 1) := by
      have : 1 ≤ p * r := by nlinarith
      zify [this, show 1 ≤ p by omega, show 1 ≤ r by omega]
      ring
    have h2r : (2 : ZMod (p ^ 3)) ^ (r - 1) = -1 := by
      rw [hpr, pow_add, pow_mul, h2pm1, one_pow, one_mul] at h2m
      exact h2m
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h2r]
    ring
  have hk59 : 59 ≤ k := by
    by_contra hlt
    have hk57 : k ≤ 57 := by omega
    have hle : p ^ 3 ≤ 2 ^ k + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpk3
    have hpow : 2 ^ k ≤ 2 ^ 57 := Nat.pow_le_pow_right (by norm_num) hk57
    have hlo : 600000 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp600000 3
    norm_num at hpow hlo
    omega
  have hr60 : 60 ≤ r := by
    have hr1pos : 0 < r - 1 := by omega
    have hle : k ≤ r - 1 := Nat.le_of_dvd hr1pos hk_r
    omega
  have hfac_cube : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 3 * r →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 3 * r) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2),
        x ^ 3 = (r : ZMod (orderOf (2 : ZMod q) / 2)) := by
    intro q hq hq2 hqn
    obtain ⟨hq8, hqord, hqcop, _⟩ := hfac q hq hq2 hqn
    exact ⟨hq8, hqord, hqcop, pow_residue_of_dvd (by norm_num) hp hrpos hdvd hq hq2 hqn hqord⟩
  have hr118 : 118 ≤ r := cubic_cofactor_ge_118 hp hp200000 hr16 hr60 hpr3 hfac_cube
  by_cases hpr_dvd : p ∣ r
  · obtain ⟨s, rfl⟩ := hpr_dvd
    have hneq4 : p ^ 3 * (p * s) = p ^ 4 * s := by ring
    rw [hneq4] at hfac hdvd
    have hs16 : s % 16 = 2 ∨ s % 16 = 6 := cofactor_mod_sixteen_div hp8 hr16
    have hspos : 0 < s := by omega
    have hs4 : s % 4 = 2 := by omega
    obtain ⟨hw4, hpk4, hps4⟩ := quartic_wieferich_of_dvd hp (by omega) hp8 hs4 hdvd hp_ord4
    have hk_s : k ∣ s - 1 := by
      have hps : p * s - 1 = (p - 1) * s + (s - 1) := by
        have : 1 ≤ p * s := by nlinarith
        zify [this, show 1 ≤ p by omega, show 1 ≤ s by omega]
        ring
      rw [hps] at hk_r
      exact (Nat.dvd_add_right (hk_pm1.mul_right s)).1 hk_r
    have hk77 : 77 ≤ k := by
      by_contra hlt
      have hk75 : k ≤ 75 := by omega
      have hle : p ^ 4 ≤ 2 ^ k + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpk4
      have hpow : 2 ^ k ≤ 2 ^ 75 := Nat.pow_le_pow_right (by norm_num) hk75
      have hlo : 600000 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp600000 4
      norm_num at hpow hlo
      omega
    have hs78 : 78 ≤ s := by
      have hs1pos : 0 < s - 1 := by omega
      have hle : k ≤ s - 1 := Nat.le_of_dvd hs1pos hk_s
      omega
    have hfac_quart : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 4 * s →
        (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
        Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 4 * s) ∧
        ∃ x : ZMod (orderOf (2 : ZMod q) / 2),
          x ^ 4 = (s : ZMod (orderOf (2 : ZMod q) / 2)) := by
      intro q hq hq2 hqn
      obtain ⟨hq8, hqord, hqcop, _⟩ := hfac q hq hq2 hqn
      exact ⟨hq8, hqord, hqcop, pow_residue_of_dvd (by norm_num) hp hspos hdvd hq hq2 hqn hqord⟩
    have hs358 : 358 ≤ s := quartic_cofactor_ge_358 hp hp200000 hs16 hs78 hps4 hdvd hfac_quart
    exact h2 s p hp hp600000 hp8 hw4 hpk4 hps4 hs16 hs358 hk77 hk_s hfac_quart hdvd
  · have hcop_pr : Nat.Coprime p r := (Nat.Prime.coprime_iff_not_dvd hp).2 hpr_dvd
    exact h3 r p hp hp600000 hp8 hcop_pr hw3 hpk3 hpr3 hr16 hr118 hk59 hk_r hfac_cube hdvd

end OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1
