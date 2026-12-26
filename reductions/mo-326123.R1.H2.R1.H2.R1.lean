import OMAReductions.R_mo_326123_R1_H2_R1

-- Reduction mo-326123.R1.H2.R1.H2.R1 of step mo-326123.R1.H2.R1.H2 (MathOverflow 326123 / OEIS A006517)
-- Credit: @bigdegenenergy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
Further arithmetic reduction of the `p % 8 = 3` Wieferich case `mo-326123.R1.H2.R1.H2`.

Suppose `n = p ^ 2 * m` divides `2 ^ n + 2`, where `p ≥ 10000` is a prime with `p % 8 = 3` and
`p ^ 2 ∣ 2 ^ ((p - 1) / 2) + 1`, `m % 4 = 2`, `38 ≤ m`, `p ^ 2 ∣ 2 ^ (m - 1) + 1`, and every
odd prime divisor `q ∣ n` satisfies `q % 8 ∈ {1, 3}` and `orderOf (2 : ZMod q) % 4 = 2`.

We prove unconditionally:
* `m % 16 = 2 ∨ m % 16 = 6` (since `{1, 3} (mod 8)` is closed under multiplication, so the odd
  part `m / 2` lies in `{1, 3} (mod 8)`).
* Letting `k := orderOf (2 : ZMod p) / 2`, we have `Odd k`, `k ∣ (p - 1) / 2`, `k ∣ m - 1`, and
  the sharp Wieferich congruence `p ^ 2 ∣ 2 ^ k + 1` (by lifting `orderOf (2 : ZMod (p ^ 2)) = 2 * k`).
* For every odd prime `q ∣ p ^ 2 * m`, letting `k_q := orderOf (2 : ZMod q) / 2`, we have
  `k_q ∣ p ^ 2 * m - 1`, `Nat.Coprime k_q (p ^ 2 * m)`, and the quadratic-residue obstruction
  `IsSquare (m : ZMod k_q)` (since `(p * m) ^ 2 = (p ^ 2 * m) * m = m` in `ZMod k_q`).
* Combining `m % 16 ∈ {2, 6}`, the quadratic-residue obstruction (ruling out `m = 38` via `q = 19`),
  the non-Wieferich square exclusion (ruling out `m = 54` via `3 ^ 2 ∣ 54`), the explicit prime
  factorization of `2 ^ 65 + 1` (ruling out `m = 66`), and small prime exclusions (`5`, `41`),
  we raise the cofactor bound unconditionally to `86 ≤ m`.
* Once `200000 ≤ p`, the bound `p ^ 2 ≤ 2 ^ k + 1` with `Odd k` forces `37 ≤ k`.
* When `p ∣ m` (i.e. `p ^ 3 ∣ n`), `p` lifts to a super-Wieferich prime satisfying
  `p ^ 3 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 3 ∣ 2 ^ k + 1`, and `p ^ 3 ∣ 2 ^ (m - 1) + 1`.

This splits `mo-326123.R1.H2.R1.H2` into:
* `H1`: no prime `p` with `10000 ≤ p < 200000` and `p % 8 = 3` satisfies `p ^ 2 ∣ 2 ^ ((p - 1) / 2) + 1`.
* `H2`: super-Wieferich case (`p ∣ m`, `200000 ≤ p`, `p ^ 3 ∣ 2 ^ k + 1`, `86 ≤ m`, `37 ≤ k`).
* `H3`: exact-square case (`Nat.Coprime p m`, `200000 ≤ p`, `p ^ 2 ∣ 2 ^ k + 1`, `86 ≤ m`, `37 ≤ k`).
-/

namespace OMA.R_mo_326123_R1_H2_R1_H2_R1

/-- If every prime factor of `r > 0` lies in `{1, 3} (mod 8)`, then so does `r`. -/
private theorem mod_eight_in_one_three_of_prime_factors :
    ∀ r : ℕ, 0 < r → (∀ q : ℕ, q.Prime → q ∣ r → q % 8 = 1 ∨ q % 8 = 3) →
      r % 8 = 1 ∨ r % 8 = 3 := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr hq
    rcases Nat.lt_or_ge r 2 with h1 | h1
    · have hr1 : r = 1 := by omega
      subst hr1
      left
      decide
    · have hmin := Nat.minFac_prime (show r ≠ 1 by omega)
      obtain ⟨t, ht⟩ := Nat.minFac_dvd r
      have htpos : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · rw [h0, mul_zero] at ht
          omega
        · exact h0
      have htlt : t < r := by
        rw [ht]
        have := hmin.two_le
        nlinarith
      have ht8 : t % 8 = 1 ∨ t % 8 = 3 :=
        ih t htlt htpos fun q hq' hqt => hq q hq' (by rw [ht]; exact Dvd.dvd.mul_left hqt _)
      have hp8 : r.minFac % 8 = 1 ∨ r.minFac % 8 = 3 := hq _ hmin ⟨t, ht⟩
      rw [ht, Nat.mul_mod]
      rcases hp8 with h1' | h1' <;> rcases ht8 with h2' | h2' <;> rw [h1', h2'] <;> decide

/-- From `m % 4 = 2` and every odd prime factor of `m` lying in `{1, 3} (mod 8)`,
we obtain `m % 16 = 2 ∨ m % 16 = 6`. -/
private theorem cofactor_mod_sixteen {m p : ℕ} (hm4 : m % 4 = 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 2 * m →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2) :
    m % 16 = 2 ∨ m % 16 = 6 := by
  set r := m / 2 with hrdef
  have hm2r : m = 2 * r := by omega
  have hrpos : 0 < r := by omega
  have hrodd : r % 2 = 1 := by omega
  have hr8 : r % 8 = 1 ∨ r % 8 = 3 := by
    apply mod_eight_in_one_three_of_prime_factors r hrpos
    intro q hq hqr
    have hq2 : q ≠ 2 := by
      rintro rfl
      omega
    have hqm : q ∣ p ^ 2 * m := by
      have h1 : q ∣ m := hqr.trans ⟨2, by omega⟩
      exact dvd_mul_of_dvd_right h1 (p ^ 2)
    exact (hfac q hq hq2 hqm).1
  omega

/-- Power formula in a commutative ring when `a ^ 2 = 0`: `(1 + a) ^ j = 1 + j * a`. -/
private theorem one_add_pow_of_sq_zero {R : Type*} [CommRing R] {a : R} (ha : a ^ 2 = 0) :
    ∀ j : ℕ, (1 + a) ^ j = 1 + (j : R) * a
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, one_add_pow_of_sq_zero ha j]
    push_cast
    linear_combination (j : R) * ha

/-- Power formula in a commutative ring when `a ^ 3 = 0`:
`(1 + a) ^ j = 1 + j * a + (j.choose 2) * a ^ 2`. -/
private theorem one_add_pow_of_cube_zero {R : Type*} [CommRing R] {a : R} (ha : a ^ 3 = 0) :
    ∀ j : ℕ, (1 + a) ^ j = 1 + (j : R) * a + (Nat.choose j 2 : R) * a ^ 2
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, one_add_pow_of_cube_zero ha j, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linear_combination (Nat.choose j 2 : R) * ha

/-- If `x : ZMod (p ^ 2)` projects to `1` in `ZMod p`, then `x ^ p = 1`. -/
private theorem pow_p_eq_one_mod_sq {p : ℕ} (hp0 : p ≠ 0) {x : ZMod (p ^ 2)}
    (hx : ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) x = 1) :
    x ^ p = 1 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp0⟩
  have hsub : ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) (x - 1) = 0 := by
    rw [map_sub, map_one, hx, sub_self]
  set v : ℕ := (x - 1).val with hvdef
  have hv_cast : ((v : ℕ) : ZMod (p ^ 2)) = x - 1 := ZMod.natCast_zmod_val (x - 1)
  have hvp : ((v : ℕ) : ZMod p) = 0 := by
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)) hv_cast
    simpa [hsub] using h1
  have hpdvd : p ∣ v := (ZMod.natCast_eq_zero_iff v p).1 hvp
  obtain ⟨c, hc⟩ := hpdvd
  have ha : x - 1 = (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2)) := by
    rw [← hv_cast, hc]
    push_cast
    rfl
  have hp2 : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ 2) (p ^ 2)).2 dvd_rfl
  have ha2 : (x - 1) ^ 2 = 0 := by
    rw [ha]
    linear_combination (c : ZMod (p ^ 2)) ^ 2 * hp2
  have hx1 : x = 1 + (x - 1) := by ring
  rw [hx1, one_add_pow_of_sq_zero ha2 p, ha]
  linear_combination (c : ZMod (p ^ 2)) * hp2

/-- If `p` is an odd prime and `x : ZMod (p ^ 3)` projects to `1` in `ZMod p`, then `x ^ (p ^ 2) = 1`. -/
private theorem pow_p_sq_eq_one_mod_cube {p : ℕ} (hpodd : p % 2 = 1) {x : ZMod (p ^ 3)}
    (hx : ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p) x = 1) :
    x ^ (p ^ 2) = 1 := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 (by omega)⟩
  have hsub : ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p) (x - 1) = 0 := by
    rw [map_sub, map_one, hx, sub_self]
  set v : ℕ := (x - 1).val with hvdef
  have hv_cast : ((v : ℕ) : ZMod (p ^ 3)) = x - 1 := ZMod.natCast_zmod_val (x - 1)
  have hvp : ((v : ℕ) : ZMod p) = 0 := by
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)) hv_cast
    simpa [hsub] using h1
  have hpdvd : p ∣ v := (ZMod.natCast_eq_zero_iff v p).1 hvp
  obtain ⟨c, hc⟩ := hpdvd
  have ha : x - 1 = (p : ZMod (p ^ 3)) * (c : ZMod (p ^ 3)) := by
    rw [← hv_cast, hc]
    push_cast
    rfl
  have hp3 : ((p : ZMod (p ^ 3)) ^ 3) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ 3) (p ^ 3)).2 dvd_rfl
  have ha3 : (x - 1) ^ 3 = 0 := by
    rw [ha]
    linear_combination (c : ZMod (p ^ 3)) ^ 3 * hp3
  have hx1 : x = 1 + (x - 1) := by ring
  have hch : Nat.choose p 2 = p * ((p - 1) / 2) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_assoc p (by omega)
  have hxp : x ^ p = 1 + (p : ZMod (p ^ 3)) ^ 2 * (c : ZMod (p ^ 3)) := by
    rw [hx1, one_add_pow_of_cube_zero ha3 p, hch, ha]
    push_cast
    linear_combination (((p - 1) / 2 : ℕ) : ZMod (p ^ 3)) * (c : ZMod (p ^ 3)) ^ 2 * hp3
  have hb2 : ((p : ZMod (p ^ 3)) ^ 2 * (c : ZMod (p ^ 3))) ^ 2 = 0 := by
    linear_combination (p : ZMod (p ^ 3)) * (c : ZMod (p ^ 3)) ^ 2 * hp3
  rw [sq, pow_mul, hxp, one_add_pow_of_sq_zero hb2 p]
  linear_combination (c : ZMod (p ^ 3)) * hp3

/-- Sharp half-order properties at `p ^ 2`: for `k := orderOf (2 : ZMod p) / 2`, we have
`Odd k`, `k ∣ (p - 1) / 2`, `k ∣ m - 1`, and `p ^ 2 ∣ 2 ^ k + 1`. -/
private theorem half_order_props_sq {m p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hw : p ^ 2 ∣ 2 ^ ((p - 1) / 2) + 1) (hm4 : m % 4 = 2)
    (hpm : p ^ 2 ∣ 2 ^ (m - 1) + 1) (hord4 : orderOf (2 : ZMod p) % 4 = 2) :
    Odd (orderOf (2 : ZMod p) / 2) ∧
      orderOf (2 : ZMod p) / 2 ∣ (p - 1) / 2 ∧
      orderOf (2 : ZMod p) / 2 ∣ m - 1 ∧
      p ^ 2 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hp3 : 3 ≤ p := by omega
  set d := orderOf (2 : ZMod p) with hddef
  set k := d / 2 with hkdef
  have hd2k : d = 2 * k := by omega
  have hkodd : Odd k := Nat.odd_iff.2 (by omega)
  have h2ne_p : (2 : ZMod p) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
    have hdv := (ZMod.natCast_eq_zero_iff 2 p).1 h2'
    have := Nat.le_of_dvd (by norm_num) hdv
    omega
  have hd_pm1 : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne_p
  have hk_pm1 : k ∣ (p - 1) / 2 := by
    have h1 : 2 * k ∣ 2 * ((p - 1) / 2) := by
      rw [← hd2k, show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact hd_pm1
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
  have hcop2 : Nat.Coprime 2 (p ^ 2) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  set u₂ : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime 2 hcop2 with hu₂def
  have hu₂ : ((u₂ : ZMod (p ^ 2))) = 2 := by
    rw [hu₂def, ZMod.coe_unitOfCoprime]
    norm_num
  have h2hw : (2 : ZMod (p ^ 2)) ^ ((p - 1) / 2) = -1 := by
    have h0 : ((2 ^ ((p - 1) / 2) + 1 : ℕ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hw
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hu₂_pm1 : u₂ ^ (p - 1) = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, hu₂, Units.val_one]
    rw [show p - 1 = ((p - 1) / 2) * 2 by omega, pow_mul, h2hw]
    norm_num
  have h2m : (2 : ZMod (p ^ 2)) ^ (m - 1) = -1 := by
    have h0 : ((2 ^ (m - 1) + 1 : ℕ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hpm
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hu₂_m : u₂ ^ (m - 1) = -1 := by
    ext
    rw [Units.val_pow_eq_pow_val, hu₂, h2m, Units.val_neg, Units.val_one]
  set d₂ := orderOf u₂ with hd₂def
  have hd₂_pm1 : d₂ ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu₂_pm1
  have hd_dvd_d₂ : d ∣ d₂ := by
    apply orderOf_dvd_of_pow_eq_one
    have h1 : ((u₂ ^ d₂ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) = 1 := by
      rw [hd₂def, pow_orderOf_eq_one, Units.val_one]
    rw [Units.val_pow_eq_pow_val, hu₂] at h1
    have h2 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)) h1
    rw [map_pow, map_ofNat, map_one] at h2
    exact h2
  have hd₂_dvd_dp : d₂ ∣ d * p := by
    apply orderOf_dvd_of_pow_eq_one
    ext
    rw [Units.val_pow_eq_pow_val, hu₂, Units.val_one, pow_mul]
    apply pow_p_eq_one_mod_sq hp.ne_zero
    rw [map_pow, map_ofNat, hddef, pow_orderOf_eq_one]
  have hcop_d₂_p : Nat.Coprime d₂ p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hp).2
    intro hpd
    have hp_pm1 : p ∣ p - 1 := hpd.trans hd₂_pm1
    have hle := Nat.le_of_dvd (by omega) hp_pm1
    omega
  have hd₂_dvd_d : d₂ ∣ d := hcop_d₂_p.dvd_of_dvd_mul_right hd₂_dvd_dp
  have hd₂_eq_d : d₂ = d := Nat.dvd_antisymm hd₂_dvd_d hd_dvd_d₂
  have hd₂_2m : d₂ ∣ 2 * (m - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₂_m, neg_one_sq]
  have hk_m : k ∣ m - 1 := by
    rw [hd₂_eq_d, hd2k] at hd₂_2m
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd₂_2m
  obtain ⟨r, hr⟩ := hk_m
  have hrodd : Odd r := by
    have hkr : (k * r) % 2 = 1 := by rw [← hr]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hkr
    exact Nat.odd_iff.2 hkr
  have hu₂_k : u₂ ^ k = -1 := by
    have hx2 : (u₂ ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hd2k, ← hd₂_eq_d, hd₂def, pow_orderOf_eq_one]
    obtain ⟨t, ht⟩ := hrodd
    have hcalc : u₂ ^ (m - 1) = u₂ ^ k := by
      rw [hr, pow_mul, ht, pow_add, pow_mul, hx2, one_pow, one_mul, pow_one]
    rw [← hcalc, hu₂_m]
  have h2k : (2 : ZMod (p ^ 2)) ^ k = -1 := by
    have := congrArg (fun v : (ZMod (p ^ 2))ˣ => (v : ZMod (p ^ 2))) hu₂_k
    simpa [Units.val_pow_eq_pow_val, hu₂] using this
  have hpk : p ^ 2 ∣ 2 ^ k + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h2k]
    ring
  exact ⟨hkodd, hk_pm1, ⟨r, hr⟩, hpk⟩

/-- Super-Wieferich lifting when `p ∣ m` (so `p ^ 3 ∣ p ^ 2 * m`):
`p ^ 3 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 3 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`, and
`p ^ 3 ∣ 2 ^ (m - 1) + 1`. -/
private theorem super_wieferich_of_dvd {m p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hm4 : m % 4 = 2) (hpm_dvd : p ∣ m) (hdvd : p ^ 2 * m ∣ 2 ^ (p ^ 2 * m) + 2)
    (hord4 : orderOf (2 : ZMod p) % 4 = 2) :
    p ^ 3 ∣ 2 ^ ((p - 1) / 2) + 1 ∧
      p ^ 3 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 ∧
      p ^ 3 ∣ 2 ^ (m - 1) + 1 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hpodd : p % 2 = 1 := by omega
  have hp3_dvd : p ^ 3 ∣ p ^ 2 * m := by
    obtain ⟨t, ht⟩ := hpm_dvd
    exact ⟨t, by rw [ht]; ring⟩
  have hcop2 : Nat.Coprime 2 (p ^ 3) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  set u₃ : (ZMod (p ^ 3))ˣ := ZMod.unitOfCoprime 2 hcop2 with hu₃def
  have hu₃ : ((u₃ : ZMod (p ^ 3))) = 2 := by
    rw [hu₃def, ZMod.coe_unitOfCoprime]
    norm_num
  have hpos : 1 ≤ p ^ 2 * m := by
    have : 2 ≤ p := hp.two_le
    have : 2 ≤ m := by omega
    nlinarith
  have hM : p ^ 3 ∣ 2 ^ ((p ^ 2 * m - 1) + 1) + 2 := by
    rw [Nat.sub_add_cancel hpos]
    exact hp3_dvd.trans hdvd
  have h2nm : (2 : ZMod (p ^ 3)) ^ (p ^ 2 * m - 1) = -1 :=
    OMA.R_mo_326123_R1.two_pow_eq_neg_one hM (hu₃ ▸ u₃.isUnit)
  have hu₃_nm : u₃ ^ (p ^ 2 * m - 1) = -1 := by
    ext
    rw [Units.val_pow_eq_pow_val, hu₃, h2nm, Units.val_neg, Units.val_one]
  set d₃ := orderOf u₃ with hd₃def
  have hd₃_2nm : d₃ ∣ 2 * (p ^ 2 * m - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₃_nm, neg_one_sq]
  have hd₃_phi : d₃ ∣ p ^ 2 * (p - 1) := by
    have h := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u₃)
    simpa [Nat.totient_prime_pow hp (by norm_num : 0 < 3)] using h
  have hnotp : ¬ p ∣ 2 * (p ^ 2 * m - 1) := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h2 | hnm
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
    · have hpn : p ∣ (p ^ 2 * m - 1) + 1 := by
        rw [Nat.sub_add_cancel hpos]
        exact (dvd_pow_self p (by norm_num : 2 ≠ 0)).trans (dvd_mul_right (p ^ 2) m)
      have hp1 : p ∣ 1 := (Nat.dvd_add_right hnm).1 hpn
      exact hp.one_lt.ne' (Nat.dvd_one.1 hp1)
  have hcop_d₃_p : Nat.Coprime d₃ p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hp).2
    intro h
    exact hnotp (h.trans hd₃_2nm)
  have hd₃_pm1 : d₃ ∣ p - 1 := (hcop_d₃_p.pow_right 2).dvd_of_dvd_mul_left hd₃_phi
  have hu₃_pm1 : u₃ ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.1 hd₃_pm1
  have hexp : p ^ 2 * m - 1 = (p - 1) * ((p + 1) * m) + (m - 1) := by
    zify [hpos, show 1 ≤ p by omega, show 1 ≤ m by omega]
    ring
  have hu₃_m : u₃ ^ (m - 1) = -1 := by
    rw [hexp, pow_add, pow_mul, hu₃_pm1, one_pow, one_mul] at hu₃_nm
    exact hu₃_nm
  set d := orderOf (2 : ZMod p) with hddef
  set k := d / 2 with hkdef
  have hd2k : d = 2 * k := by omega
  have hkodd : Odd k := Nat.odd_iff.2 (by omega)
  have hd_dvd_d₃ : d ∣ d₃ := by
    apply orderOf_dvd_of_pow_eq_one
    have h1 : ((u₃ ^ d₃ : (ZMod (p ^ 3))ˣ) : ZMod (p ^ 3)) = 1 := by
      rw [hd₃def, pow_orderOf_eq_one, Units.val_one]
    rw [Units.val_pow_eq_pow_val, hu₃] at h1
    have h2 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)) h1
    rw [map_pow, map_ofNat, map_one] at h2
    exact h2
  have hd₃_dvd_dp2 : d₃ ∣ d * p ^ 2 := by
    apply orderOf_dvd_of_pow_eq_one
    ext
    rw [Units.val_pow_eq_pow_val, hu₃, Units.val_one, pow_mul]
    apply pow_p_sq_eq_one_mod_cube hpodd
    rw [map_pow, map_ofNat, hddef, pow_orderOf_eq_one]
  have hd₃_dvd_d : d₃ ∣ d := (hcop_d₃_p.pow_right 2).dvd_of_dvd_mul_right hd₃_dvd_dp2
  have hd₃_eq_d : d₃ = d := Nat.dvd_antisymm hd₃_dvd_d hd_dvd_d₃
  have hd₃_2m : d₃ ∣ 2 * (m - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₃_m, neg_one_sq]
  have hk_m : k ∣ m - 1 := by
    rw [hd₃_eq_d, hd2k] at hd₃_2m
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd₃_2m
  obtain ⟨r, hr⟩ := hk_m
  have hrodd : Odd r := by
    have hkr : (k * r) % 2 = 1 := by rw [← hr]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hkr
    exact Nat.odd_iff.2 hkr
  have hu₃_k : u₃ ^ k = -1 := by
    have hx2 : (u₃ ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hd2k, ← hd₃_eq_d, hd₃def, pow_orderOf_eq_one]
    obtain ⟨t, ht⟩ := hrodd
    have hcalc : u₃ ^ (m - 1) = u₃ ^ k := by
      rw [hr, pow_mul, ht, pow_add, pow_mul, hx2, one_pow, one_mul, pow_one]
    rw [← hcalc, hu₃_m]
  have hk_pm1 : k ∣ (p - 1) / 2 := by
    have h1 : 2 * k ∣ 2 * ((p - 1) / 2) := by
      rw [← hd2k, ← hd₃_eq_d, show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact hd₃_pm1
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
  obtain ⟨s, hs⟩ := hk_pm1
  have hsodd : Odd s := by
    have hks : (k * s) % 2 = 1 := by rw [← hs]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hks
    exact Nat.odd_iff.2 hks
  have hu₃_half : u₃ ^ ((p - 1) / 2) = -1 := by
    rw [hs, pow_mul, hu₃_k, hsodd.neg_one_pow]
  have to_dvd : ∀ e : ℕ, u₃ ^ e = -1 → p ^ 3 ∣ 2 ^ e + 1 := by
    intro e he
    have h2e : (2 : ZMod (p ^ 3)) ^ e = -1 := by
      have := congrArg (fun v : (ZMod (p ^ 3))ˣ => (v : ZMod (p ^ 3))) he
      simpa [Units.val_pow_eq_pow_val, hu₃] using this
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h2e]
    ring
  exact ⟨to_dvd _ hu₃_half, to_dvd _ hu₃_k, to_dvd _ hu₃_m⟩

/-- For every odd prime `q ∣ p ^ 2 * m`, the half-order `k_q := orderOf (2 : ZMod q) / 2`
divides `p ^ 2 * m - 1`, is coprime to `p ^ 2 * m`, and satisfies `IsSquare (m : ZMod k_q)`. -/
private theorem odd_prime_half_order_props {m p q : ℕ} (hp : p.Prime) (hmpos : 0 < m)
    (hdvd : p ^ 2 * m ∣ 2 ^ (p ^ 2 * m) + 2) (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ p ^ 2 * m)
    (hord4 : orderOf (2 : ZMod q) % 4 = 2) :
    Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 2 * m) ∧
      IsSquare (m : ZMod (orderOf (2 : ZMod q) / 2)) := by
  have := Fact.mk hq
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h2
    have hdv := (ZMod.natCast_eq_zero_iff 2 q).1 h2'
    have := Nat.le_of_dvd (by norm_num) hdv
    have := hq.two_le
    omega
  have h1le : 1 ≤ p ^ 2 * m := by
    have := hp.two_le
    nlinarith
  have h1 : (2 : ZMod q) ^ (p ^ 2 * m - 1) = -1 := by
    have hM : q ∣ 2 ^ ((p ^ 2 * m - 1) + 1) + 2 := by
      rw [Nat.sub_add_cancel h1le]
      exact hqn.trans hdvd
    exact OMA.R_mo_326123_R1.two_pow_eq_neg_one hM (Ne.isUnit h2ne)
  have hd_2n : orderOf (2 : ZMod q) ∣ 2 * (p ^ 2 * m - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, h1]
    norm_num
  set kq := orderOf (2 : ZMod q) / 2 with hkqdef
  have hkq_dvd : kq ∣ p ^ 2 * m - 1 := by
    have h2 : 2 * kq ∣ 2 * (p ^ 2 * m - 1) := by
      rw [show 2 * kq = orderOf (2 : ZMod q) by omega]
      exact hd_2n
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
  have hcop : Nat.Coprime kq (p ^ 2 * m) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.dvd_one.1
    have hg1 : Nat.gcd kq (p ^ 2 * m) ∣ p ^ 2 * m - 1 := (Nat.gcd_dvd_left _ _).trans hkq_dvd
    have hg2 : Nat.gcd kq (p ^ 2 * m) ∣ (p ^ 2 * m - 1) + 1 := by
      rw [Nat.sub_add_cancel h1le]
      exact Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right hg1).1 hg2
  have hsq : IsSquare (m : ZMod kq) := by
    have h0 : ((p ^ 2 * m - 1 : ℕ) : ZMod kq) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hkq_dvd
    rw [Nat.cast_sub h1le] at h0
    push_cast at h0
    have hpm1 : (p : ZMod kq) ^ 2 * (m : ZMod kq) = 1 := sub_eq_zero.1 h0
    refine ⟨(p : ZMod kq) * (m : ZMod kq), ?_⟩
    calc (m : ZMod kq) = 1 * (m : ZMod kq) := (one_mul _).symm
      _ = ((p : ZMod kq) ^ 2 * (m : ZMod kq)) * (m : ZMod kq) := by rw [hpm1]
      _ = ((p : ZMod kq) * (m : ZMod kq)) * ((p : ZMod kq) * (m : ZMod kq)) := by ring
  exact ⟨hcop, hsq⟩

/-- Trial-division primality check for odd numbers up to `2 * m + 1`. -/
private def noOddDvd (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (n % (2 * k + 3) != 0) && noOddDvd n k

private theorem noOddDvd_sound (n : ℕ) :
    ∀ m, noOddDvd n m = true → ∀ d, 3 ≤ d → d % 2 = 1 → d ≤ 2 * m + 1 → ¬ d ∣ n
  | 0, _, _, h3, _, hle => by omega
  | m + 1, h, d, h3, hodd, hle => by
    simp only [noOddDvd, Bool.and_eq_true, bne_iff_ne] at h
    by_cases hd : d = 2 * m + 3
    · subst hd
      intro hdvd
      exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact noOddDvd_sound n m h.2 d h3 hodd (by omega)

private theorem prime_of_noOddDvd {n m : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1)
    (hsq : n < (2 * m + 3) ^ 2) (hcheck : noOddDvd n m = true) : Nat.Prime n := by
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun d hd2 hdlt hdvd => ?_⟩
  have hdodd : d % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one d with h0 | h1'
    · have h2n : 2 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hdvd
      omega
    · exact h1'
  have hq_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hdvd
  have hqodd : (n / d) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (n / d) with h0 | h1'
    · have h2n : 2 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hq_dvd
      omega
    · exact h1'
  have hd_le_or : d ≤ 2 * m + 1 ∨ n / d ≤ 2 * m + 1 := by
    by_contra h
    have h1 : 2 * m + 3 ≤ d := by omega
    have h2 : 2 * m + 3 ≤ n / d := by omega
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    nlinarith
  rcases hd_le_or with hle | hle
  · exact noOddDvd_sound n m hcheck d (by omega) hdodd hle hdvd
  · have hq_ge : 2 ≤ n / d := by
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      by_contra hlt
      have : n / d ≤ 1 := by omega
      nlinarith
    exact noOddDvd_sound n m hcheck (n / d) (by omega) hqodd hle hq_dvd

private theorem prime_409891 : Nat.Prime 409891 :=
  prime_of_noOddDvd (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel : noOddDvd 409891 320 = true)

private theorem prime_7623851 : Nat.Prime 7623851 :=
  prime_of_noOddDvd (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel : noOddDvd 7623851 1380 = true)

/-- Unconditional improvement of the cofactor lower bound from `38 ≤ m` to `86 ≤ m`. -/
private theorem cofactor_ge_86 {m p : ℕ} (hp : p.Prime) (hp10000 : 10000 ≤ p)
    (hm16 : m % 16 = 2 ∨ m % 16 = 6) (hm38 : 38 ≤ m) (hpm : p ^ 2 ∣ 2 ^ (m - 1) + 1)
    (hdvd : p ^ 2 * m ∣ 2 ^ (p ^ 2 * m) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 2 * m →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 2 * m) ∧
      IsSquare (m : ZMod (orderOf (2 : ZMod q) / 2))) :
    86 ≤ m := by
  have hne38 : m ≠ 38 := by
    intro h38
    subst h38
    have h19 : 19 ∣ p ^ 2 * 38 := dvd_mul_of_dvd_right (by norm_num) _
    have hinfo := hfac 19 (by norm_num) (by norm_num) h19
    have hord4 := hinfo.2.1
    have hsq19 := hinfo.2.2.2
    have h218 : (2 : ZMod 19) ^ 18 = 1 := by decide +kernel
    have hd18 : orderOf (2 : ZMod 19) ∣ 18 := orderOf_dvd_of_pow_eq_one h218
    have hle18 : orderOf (2 : ZMod 19) ≤ 18 := Nat.le_of_dvd (by norm_num) hd18
    have hne2 : orderOf (2 : ZMod 19) ≠ 2 := by
      intro h2
      have : (2 : ZMod 19) ^ 2 = 1 := by rw [← h2, pow_orderOf_eq_one]
      exact absurd this (by decide +kernel)
    have h3dvd : 3 ∣ orderOf (2 : ZMod 19) / 2 := by
      have : orderOf (2 : ZMod 19) = 6 ∨ orderOf (2 : ZMod 19) = 18 := by
        have hcases : orderOf (2 : ZMod 19) = 6 ∨ orderOf (2 : ZMod 19) = 10 ∨
            orderOf (2 : ZMod 19) = 14 ∨ orderOf (2 : ZMod 19) = 18 := by omega
        rcases hcases with h | h | h | h
        · exact Or.inl h
        · rw [h] at hd18; norm_num at hd18
        · rw [h] at hd18; norm_num at hd18
        · exact Or.inr h
      rcases this with h | h
      · rw [h]
      · rw [h]; norm_num
    obtain ⟨r, hr⟩ := hsq19
    have hr3 := congrArg (ZMod.castHom h3dvd (ZMod 3)) hr
    rw [map_mul, map_natCast] at hr3
    have hno : ∀ x : ZMod 3, ((38 : ℕ) : ZMod 3) ≠ x * x := by decide +kernel
    exact hno _ hr3
  have hne50 : m ≠ 50 := by
    intro h50
    subst h50
    have h5 : 5 ∣ p ^ 2 * 50 := dvd_mul_of_dvd_right (by norm_num) _
    have h8 := (hfac 5 (by norm_num) (by norm_num) h5).1
    omega
  have hne54 : m ≠ 54 := by
    intro h54
    subst h54
    have h9 : 3 ^ 2 ∣ p ^ 2 * 54 := dvd_mul_of_dvd_right (by norm_num) _
    have hpos : 0 < p ^ 2 * 54 := by nlinarith [hp.two_le]
    have hw3 := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) h9
    norm_num at hw3
  have hne66 : m ≠ 66 := by
    intro h66
    subst h66
    have hfac65 : 2 ^ 65 + 1 = 3 * 11 * 131 * 2731 * 409891 * 7623851 := by norm_num
    have hp_dvd : p ∣ 3 * 11 * 131 * 2731 * 409891 * 7623851 := by
      rw [← hfac65]
      exact (dvd_pow_self p (by norm_num : 2 ≠ 0)).trans hpm
    have hcases : p ∣ 409891 ∨ p ∣ 7623851 := by
      rcases hp.dvd_mul.1 hp_dvd with h1 | h2
      · rcases hp.dvd_mul.1 h1 with h3 | h4
        · rcases hp.dvd_mul.1 h3 with h5 | h6
          · rcases hp.dvd_mul.1 h5 with h7 | h8
            · rcases hp.dvd_mul.1 h7 with h9 | h10
              · have := Nat.le_of_dvd (by norm_num) h9; omega
              · have := Nat.le_of_dvd (by norm_num) h10; omega
            · have := Nat.le_of_dvd (by norm_num) h8; omega
          · have := Nat.le_of_dvd (by norm_num) h6; omega
        · exact Or.inl h4
      · exact Or.inr h2
    rcases hcases with h409 | h762
    · have hpeq : p = 409891 := (Nat.prime_dvd_prime_iff_eq hp prime_409891).1 h409
      subst hpeq
      norm_num at hpm
    · have hpeq : p = 7623851 := (Nat.prime_dvd_prime_iff_eq hp prime_7623851).1 h762
      subst hpeq
      norm_num at hpm
  have hne70 : m ≠ 70 := by
    intro h70
    subst h70
    have h5 : 5 ∣ p ^ 2 * 70 := dvd_mul_of_dvd_right (by norm_num) _
    have h8 := (hfac 5 (by norm_num) (by norm_num) h5).1
    omega
  have hne82 : m ≠ 82 := by
    intro h82
    subst h82
    have h41 : 41 ∣ p ^ 2 * 82 := dvd_mul_of_dvd_right (by norm_num) _
    have hord4 := (hfac 41 (by norm_num) (by norm_num) h41).2.1
    have h220 : (2 : ZMod 41) ^ 20 = 1 := by decide +kernel
    have hd20 : orderOf (2 : ZMod 41) ∣ 20 := orderOf_dvd_of_pow_eq_one h220
    have hle20 : orderOf (2 : ZMod 41) ≤ 20 := Nat.le_of_dvd (by norm_num) hd20
    have hcases : orderOf (2 : ZMod 41) = 2 ∨ orderOf (2 : ZMod 41) = 10 := by
      have h5 : orderOf (2 : ZMod 41) = 2 ∨ orderOf (2 : ZMod 41) = 6 ∨
          orderOf (2 : ZMod 41) = 10 ∨ orderOf (2 : ZMod 41) = 14 ∨
          orderOf (2 : ZMod 41) = 18 := by omega
      rcases h5 with h | h | h | h | h
      · exact Or.inl h
      · rw [h] at hd20; norm_num at hd20
      · exact Or.inr h
      · rw [h] at hd20; norm_num at hd20
      · rw [h] at hd20; norm_num at hd20
    rcases hcases with h2 | h10
    · have : (2 : ZMod 41) ^ 2 = 1 := by rw [← h2, pow_orderOf_eq_one]
      exact absurd this (by decide +kernel)
    · have : (2 : ZMod 41) ^ 10 = 1 := by rw [← h10, pow_orderOf_eq_one]
      exact absurd this (by decide +kernel)
  omega

/-- No prime `p` with `10000 ≤ p < 200000` and `p % 8 = 3` satisfies
`p ^ 2 ∣ 2 ^ ((p - 1) / 2) + 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 10000 ≤ p → p < 200000 → p % 8 = 3 →
    ¬ p ^ 2 ∣ 2 ^ ((p - 1) / 2) + 1

/-- Super-Wieferich branch (`p ∣ m`, so `p ^ 3 ∣ n`) with `200000 ≤ p`, `p % 8 = 3`,
`p ^ 3 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 3 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`,
`p ^ 3 ∣ 2 ^ (m - 1) + 1`, `m % 16 ∈ {2, 6}`, `86 ≤ m`, `37 ≤ orderOf (2 : ZMod p) / 2`,
`orderOf (2 : ZMod p) / 2 ∣ m - 1`, and coprimality + quadratic-residue constraints at every odd
prime divisor `q ∣ p ^ 2 * m`. -/
def H2 : Prop :=
  ∀ m p : ℕ, p.Prime → 200000 ≤ p → p % 8 = 3 → p ∣ m →
    p ^ 3 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 3 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 3 ∣ 2 ^ (m - 1) + 1 →
    (m % 16 = 2 ∨ m % 16 = 6) → 86 ≤ m →
    37 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ m - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 2 * m →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 2 * m) ∧
      IsSquare (m : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 2 * m ∣ 2 ^ (p ^ 2 * m) + 2)

/-- Exact-square branch (`Nat.Coprime p m`) with `200000 ≤ p`, `p % 8 = 3`,
`p ^ 2 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 2 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`,
`p ^ 2 ∣ 2 ^ (m - 1) + 1`, `m % 16 ∈ {2, 6}`, `86 ≤ m`, `37 ≤ orderOf (2 : ZMod p) / 2`,
`orderOf (2 : ZMod p) / 2 ∣ m - 1`, and coprimality + quadratic-residue constraints at every odd
prime divisor `q ∣ p ^ 2 * m`. -/
def H3 : Prop :=
  ∀ m p : ℕ, p.Prime → 200000 ≤ p → p % 8 = 3 → Nat.Coprime p m →
    p ^ 2 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 2 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 2 ∣ 2 ^ (m - 1) + 1 →
    (m % 16 = 2 ∨ m % 16 = 6) → 86 ≤ m →
    37 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ m - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 2 * m →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 2 * m) ∧
      IsSquare (m : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 2 * m ∣ 2 ^ (p ^ 2 * m) + 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_326123_R1_H2_R1.H2 := by
  intro h1 h2 h3 m p hp hp10000 hp8 hw hm4 hm38 hpm hfac hdvd
  have hp200000 : 200000 ≤ p := by
    by_contra hlt
    exact h1 p hp hp10000 (by omega) hp8 hw
  have hm16 : m % 16 = 2 ∨ m % 16 = 6 := cofactor_mod_sixteen hm4 hfac
  have hfac_ext : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 2 * m →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 2 * m) ∧
      IsSquare (m : ZMod (orderOf (2 : ZMod q) / 2)) := by
    intro q hq hq2 hqn
    obtain ⟨hq8, hqord⟩ := hfac q hq hq2 hqn
    obtain ⟨hcop, hsq⟩ := odd_prime_half_order_props hp (by omega) hdvd hq hq2 hqn hqord
    exact ⟨hq8, hqord, hcop, hsq⟩
  have hm86 : 86 ≤ m := cofactor_ge_86 hp hp10000 hm16 hm38 hpm hdvd hfac_ext
  have hp_dvd_n : p ∣ p ^ 2 * m := (dvd_pow_self p (by norm_num : 2 ≠ 0)).trans (dvd_mul_right _ _)
  have hp_ord4 : orderOf (2 : ZMod p) % 4 = 2 := (hfac p hp (by omega) hp_dvd_n).2
  obtain ⟨hkodd, _, hk_m, hpk⟩ := half_order_props_sq hp hp8 hw hm4 hpm hp_ord4
  have hk37 : 37 ≤ orderOf (2 : ZMod p) / 2 := by
    by_contra hlt
    have hk35 : orderOf (2 : ZMod p) / 2 ≤ 35 := by
      obtain ⟨c, hc⟩ := hkodd
      omega
    have hle : p ^ 2 ≤ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpk
    have hpow : 2 ^ (orderOf (2 : ZMod p) / 2) ≤ 2 ^ 35 :=
      Nat.pow_le_pow_right (by norm_num) hk35
    have hsq : 200000 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp200000 2
    norm_num at hpow hsq
    omega
  by_cases hpm_dvd : p ∣ m
  · obtain ⟨hw3, hpk3, hpm3⟩ := super_wieferich_of_dvd hp hp8 hm4 hpm_dvd hdvd hp_ord4
    exact h2 m p hp hp200000 hp8 hpm_dvd hw3 hpk3 hpm3 hm16 hm86 hk37 hk_m hfac_ext hdvd
  · have hcop_pm : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 hpm_dvd
    exact h3 m p hp hp200000 hp8 hcop_pm hw hpk hpm hm16 hm86 hk37 hk_m hfac_ext hdvd

end OMA.R_mo_326123_R1_H2_R1_H2_R1
