import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1

-- Reduction mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step mo-326123.R1.H2.R1.H2.R1.H2.R1.H2
-- (MathOverflow 326123 / OEIS A006517)
-- Credit: @bigdegenenergy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
Structural reduction of the quartic super-Wieferich branch `mo-326123.R1.H2.R1.H2.R1.H2.R1.H2`.

Suppose `n = p ^ 4 * s` divides `2 ^ n + 2`, where `p ≥ 600000` is a prime with `p % 8 = 3`,
`p ^ 4 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 4 ∣ 2 ^ k + 1` (for `k := orderOf (2 : ZMod p) / 2`),
`p ^ 4 ∣ 2 ^ (s - 1) + 1`, `s % 16 ∈ {2, 6}`, `358 ≤ s`, `77 ≤ k`, `k ∣ s - 1`, and every odd
prime divisor `q ∣ n` satisfies `q % 8 ∈ {1, 3}`, `orderOf (2 : ZMod q) % 4 = 2`,
`Nat.Coprime k_q n`, and `∃ x : ZMod k_q, x ^ 4 = s`.

We prove unconditionally (once `1000000 ≤ p` is separated as the finite check `H1`):
* The quartic half-order bound rises from `77 ≤ k` to `81 ≤ k` (since `2 ^ 79 + 1 < 1000000 ^ 4`).
* Combining `s % 16 ∈ {2, 6}`, small prime exclusions, coprimality at `q = 67`, quartic-residue
  obstructions at `q ∈ {11, 211}`, and the primitive-part exclusion of `s = 358` (via the coprime
  split `2 ^ 119 + 1 = (2 ^ 17 + 1) * 43 * 823679683 * 143162553165560959297` for `k = 119`, and a
  5-step Pocklington primality proof of the 53-digit prime factor of `Φ_714(2)` for `k = 357`)
  raises the quartic cofactor bound unconditionally from `358 ≤ s` to `454 ≤ s`.
* When `p ∣ s`, writing `s = p * t` (so `n = p ^ 5 * t`), `p` lifts to a quintic super-Wieferich
  prime with `p ^ 5 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 5 ∣ 2 ^ k + 1`, `p ^ 5 ∣ 2 ^ (t - 1) + 1`,
  `101 ≤ k`, `k ∣ t - 1`, `t % 16 ∈ {2, 6}`, and the quintic-residue obstruction
  `∃ x : ZMod k_q, x ^ 5 = (t : ZMod k_q)` at every odd prime `q ∣ n`. Combining these with
  primitive-part bounds at `t = 118` (`(2 ^ 117 + 1) / (2 ^ 39 + 1) < 1000000 ^ 5`) and `t = 214`
  (`(2 ^ 213 + 1) / ((2 ^ 71 + 1) * 3 * 5113 * 17467 * 102241) < 1000000 ^ 5`) raises the quintic
  cofactor bound to `258 ≤ t`.

This splits `mo-326123.R1.H2.R1.H2.R1.H2.R1.H2` into:
* `H1`: no prime `p` with `600000 ≤ p < 1000000` and `p % 8 = 3` satisfies
  `p ^ 4 ∣ 2 ^ ((p - 1) / 2) + 1`.
* `H2`: quintic super-Wieferich branch (`p ^ 5 ∣ n`, `1000000 ≤ p`, `101 ≤ k`, `258 ≤ t`).
* `H3`: exact-quartic super-Wieferich branch (`Nat.Coprime p s`, `1000000 ≤ p`, `81 ≤ k`, `454 ≤ s`).
-/

namespace OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Tail-recursive fuel-bounded binary modular exponentiation. -/
private def powModAcc : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _, _ => acc
  | fuel + 1, acc, b, e, m =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then acc * b % m else acc
      powModAcc fuel acc' (b * b % m) (e / 2) m

private theorem powModAcc_eq :
    ∀ fuel acc b e m : ℕ, e < 2 ^ fuel → acc < m →
      powModAcc fuel acc b e m = (acc * b ^ e) % m
  | 0, acc, b, e, m, he, hacc => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAcc, Nat.mod_eq_of_lt hacc]
  | fuel + 1, acc, b, e, m, he, hacc => by
    unfold powModAcc
    by_cases h0 : e = 0
    · subst h0
      simp [Nat.mod_eq_of_lt hacc]
    · have hmpos : 0 < m := by omega
      have hhalf_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      simp only [h0, beq_iff_eq, ↓reduceIte]
      by_cases h2 : e % 2 = 1
      · simp only [h2, ↓reduceIte]
        have hacc' : acc * b % m < m := Nat.mod_lt _ hmpos
        rw [powModAcc_eq fuel (acc * b % m) (b * b % m) (e / 2) m hhalf_lt hacc']
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← sq, ← pow_mul]
        rw [mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
      · simp only [h2, ↓reduceIte]
        rw [powModAcc_eq fuel acc (b * b % m) (e / 2) m hhalf_lt hacc]
        rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← sq, ← pow_mul]
        rw [show 2 * (e / 2) = e by omega]

/-- Prime-power order lifting for Pocklington primality certificates. -/
private theorem prime_pow_dvd_orderOf_pocklington {n q a r e : ℕ}
    (hn1 : 1 < n) (hq : q.Prime) (hqn : q ∣ n) (hr : r.Prime) (he : 1 ≤ e)
    (hre : r ^ e ∣ n - 1) (ha1 : a ^ (n - 1) % n = 1)
    (hm_pos : 1 ≤ a ^ ((n - 1) / r) % n)
    (hcop : Nat.Coprime (a ^ ((n - 1) / r) % n - 1) n) :
    r ^ e ∣ orderOf (a : ZMod q) := by
  have := Fact.mk hq
  have hcast_mod : ∀ t : ℕ, ((t % n : ℕ) : ZMod q) = (t : ZMod q) := by
    intro t
    have hdiv := Nat.div_add_mod t n
    have hq0 : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).2 hqn
    have h1 := congrArg (fun x : ℕ => (x : ZMod q)) hdiv
    push_cast at h1
    rw [hq0, zero_mul, zero_add] at h1
    exact h1
  have ha_pow : (a : ZMod q) ^ (n - 1) = 1 := by
    have h1 := hcast_mod (a ^ (n - 1))
    rw [ha1] at h1
    push_cast at h1
    exact h1.symm
  have hd_dvd : orderOf (a : ZMod q) ∣ n - 1 := orderOf_dvd_of_pow_eq_one ha_pow
  have hne : (a : ZMod q) ^ ((n - 1) / r) ≠ 1 := by
    intro heq
    set m := a ^ ((n - 1) / r) % n with hmdef
    have hm1 : (m : ZMod q) = 1 := by
      have h1 := hcast_mod (a ^ ((n - 1) / r))
      push_cast at h1
      rw [hmdef, h1, heq]
    have hm_sub : ((m - 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub hm_pos, hm1, Nat.cast_one, sub_self]
    have hqm : q ∣ m - 1 := (ZMod.natCast_eq_zero_iff (m - 1) q).1 hm_sub
    have hqg : q ∣ Nat.gcd (m - 1) n := Nat.dvd_gcd hqm hqn
    rw [hcop.gcd_eq_one] at hqg
    exact hq.one_lt.ne' (Nat.dvd_one.1 hqg)
  obtain ⟨K, hK⟩ := hre
  by_contra hnot
  set d := orderOf (a : ZMod q) with hddef
  set g := Nat.gcd d (r ^ e) with hgdef
  have hg_dvd_re : g ∣ r ^ e := Nat.gcd_dvd_right d (r ^ e)
  obtain ⟨j, hjle, hgeq⟩ := (Nat.dvd_prime_pow hr).1 hg_dvd_re
  have hjlt : j < e := by
    by_contra hge
    have hje : j = e := by omega
    rw [hje] at hgeq
    exact hnot (hgeq ▸ Nat.gcd_dvd_left d (r ^ e))
  have hgpos : 0 < g := by rw [hgeq]; exact pow_pos hr.pos j
  have hcop_div : Nat.Coprime (d / g) (r ^ e / g) := Nat.coprime_div_gcd_div_gcd hgpos
  have hre_div : r ^ e / g = r ^ (e - j) := by
    rw [hgeq, Nat.pow_div hjle hr.pos]
  rw [hre_div] at hcop_div
  have hr_dvd_pow : r ∣ r ^ (e - j) := dvd_pow_self r (by omega)
  have hcop_r : Nat.Coprime (d / g) r := Nat.Coprime.coprime_dvd_right hr_dvd_pow hcop_div
  have hcop_re : Nat.Coprime (d / g) (r ^ e) := hcop_r.pow_right e
  have hdg_dvd_n1 : d / g ∣ r ^ e * K := by
    rw [← hK]
    exact (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d (r ^ e))).trans hd_dvd
  have hdg_dvd_K : d / g ∣ K := hcop_re.dvd_of_dvd_mul_left hdg_dvd_n1
  have hrj_dvd : r ^ j ∣ r ^ (e - 1) := pow_dvd_pow r (by omega)
  have hd_eq : d = r ^ j * (d / g) := by
    rw [← hgeq]
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left d (r ^ e))).symm
  have hd_dvd_div : d ∣ r ^ (e - 1) * K := by
    rw [hd_eq]
    exact mul_dvd_mul hrj_dvd hdg_dvd_K
  have hdiv_eq : (n - 1) / r = r ^ (e - 1) * K := by
    have hmul : n - 1 = r * (r ^ (e - 1) * K) := by
      rw [hK, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel he]
    rw [hmul, Nat.mul_div_cancel_left _ hr.pos]
  rw [← hdiv_eq] at hd_dvd_div
  exact hne (orderOf_dvd_iff_pow_eq_one.1 hd_dvd_div)

/-- Single-prime Pocklington primality test. -/
private theorem pocklington_one {n r a fuel : ℕ} (hn1 : 1 < n) (hr : r.Prime)
    (hr_dvd : r ∣ n - 1) (hsq : n < r * r) (hf : n - 1 < 2 ^ fuel)
    (h1 : powModAcc fuel 1 a (n - 1) n = 1)
    (hm_pos : 1 ≤ powModAcc fuel 1 a ((n - 1) / r) n)
    (hcop : Nat.Coprime (powModAcc fuel 1 a ((n - 1) / r) n - 1) n) :
    n.Prime := by
  have ha1 : a ^ (n - 1) % n = 1 := by
    have h := powModAcc_eq fuel 1 a (n - 1) n hf hn1
    simpa [h1] using h.symm
  have hdiv_lt : (n - 1) / r < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hf
  have hmr : powModAcc fuel 1 a ((n - 1) / r) n = a ^ ((n - 1) / r) % n := by
    simpa using powModAcc_eq fuel 1 a ((n - 1) / r) n hdiv_lt hn1
  rw [hmr] at hm_pos hcop
  by_contra hnot
  set q := n.minFac with hqdef
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqn : q ∣ n := Nat.minFac_dvd n
  have hqsq : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
  have := Fact.mk hq
  have hr_ord : r ∣ orderOf (a : ZMod q) := by
    simpa [pow_one] using
      prime_pow_dvd_orderOf_pocklington (e := 1) hn1 hq hqn hr (by norm_num)
        (by simpa [pow_one] using hr_dvd) ha1 hm_pos hcop
  have ha_ne0 : (a : ZMod q) ≠ 0 := by
    intro h0
    have hq0 : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).2 hqn
    have hdiv := Nat.div_add_mod (a ^ (n - 1)) n
    have hcast := congrArg (fun x : ℕ => (x : ZMod q)) hdiv
    push_cast at hcast
    rw [hq0, zero_mul, zero_add, ha1, Nat.cast_one, h0, zero_pow (by omega)] at hcast
    exact one_ne_zero hcast
  have hord_q : orderOf (a : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one ha_ne0
  have hr_q : r ∣ q - 1 := hr_ord.trans hord_q
  have hq1pos : 0 < q - 1 := by have := hq.two_le; omega
  have hrle : r ≤ q - 1 := Nat.le_of_dvd hq1pos hr_q
  have hrlt : r < q := by omega
  nlinarith

/-- Two-prime-power Pocklington primality test. -/
private theorem pocklington_two {n r1 e1 r2 e2 a fuel : ℕ} (hn1 : 1 < n)
    (hr1 : r1.Prime) (hr2 : r2.Prime) (hne : r1 ≠ r2) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hdvd : r1 ^ e1 * r2 ^ e2 ∣ n - 1) (hsq : n < (r1 ^ e1 * r2 ^ e2) * (r1 ^ e1 * r2 ^ e2))
    (hf : n - 1 < 2 ^ fuel)
    (h1 : powModAcc fuel 1 a (n - 1) n = 1)
    (hm1_pos : 1 ≤ powModAcc fuel 1 a ((n - 1) / r1) n)
    (hcop1 : Nat.Coprime (powModAcc fuel 1 a ((n - 1) / r1) n - 1) n)
    (hm2_pos : 1 ≤ powModAcc fuel 1 a ((n - 1) / r2) n)
    (hcop2 : Nat.Coprime (powModAcc fuel 1 a ((n - 1) / r2) n - 1) n) :
    n.Prime := by
  have ha1 : a ^ (n - 1) % n = 1 := by
    have h := powModAcc_eq fuel 1 a (n - 1) n hf hn1
    simpa [h1] using h.symm
  have hdiv1_lt : (n - 1) / r1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hf
  have hdiv2_lt : (n - 1) / r2 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hf
  have hmr1 : powModAcc fuel 1 a ((n - 1) / r1) n = a ^ ((n - 1) / r1) % n := by
    simpa using powModAcc_eq fuel 1 a ((n - 1) / r1) n hdiv1_lt hn1
  have hmr2 : powModAcc fuel 1 a ((n - 1) / r2) n = a ^ ((n - 1) / r2) % n := by
    simpa using powModAcc_eq fuel 1 a ((n - 1) / r2) n hdiv2_lt hn1
  rw [hmr1] at hm1_pos hcop1
  rw [hmr2] at hm2_pos hcop2
  by_contra hnot
  set q := n.minFac with hqdef
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqn : q ∣ n := Nat.minFac_dvd n
  have hqsq : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
  have := Fact.mk hq
  have hd1 : r1 ^ e1 ∣ orderOf (a : ZMod q) :=
    prime_pow_dvd_orderOf_pocklington hn1 hq hqn hr1 he1
      ((dvd_mul_right _ _).trans hdvd) ha1 hm1_pos hcop1
  have hd2 : r2 ^ e2 ∣ orderOf (a : ZMod q) :=
    prime_pow_dvd_orderOf_pocklington hn1 hq hqn hr2 he2
      ((dvd_mul_left _ _).trans hdvd) ha1 hm2_pos hcop2
  have hcop_rr : Nat.Coprime (r1 ^ e1) (r2 ^ e2) :=
    ((Nat.coprime_primes hr1 hr2).2 hne).pow e1 e2
  have hF_ord : r1 ^ e1 * r2 ^ e2 ∣ orderOf (a : ZMod q) := hcop_rr.mul_dvd_of_dvd_of_dvd hd1 hd2
  have ha_ne0 : (a : ZMod q) ≠ 0 := by
    intro h0
    have hq0 : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).2 hqn
    have hdiv := Nat.div_add_mod (a ^ (n - 1)) n
    have hcast := congrArg (fun x : ℕ => (x : ZMod q)) hdiv
    push_cast at hcast
    rw [hq0, zero_mul, zero_add, ha1, Nat.cast_one, h0, zero_pow (by omega)] at hcast
    exact one_ne_zero hcast
  have hord_q : orderOf (a : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one ha_ne0
  have hF_q : r1 ^ e1 * r2 ^ e2 ∣ q - 1 := hF_ord.trans hord_q
  have hq1pos : 0 < q - 1 := by have := hq.two_le; omega
  have hFle : r1 ^ e1 * r2 ^ e2 ≤ q - 1 := Nat.le_of_dvd hq1pos hF_q
  have hFlt : r1 ^ e1 * r2 ^ e2 < q := by omega
  have hmul_lt : (r1 ^ e1 * r2 ^ e2) * (r1 ^ e1 * r2 ^ e2) < q * q :=
    Nat.mul_lt_mul'' hFlt hFlt
  rw [sq] at hqsq
  omega

private theorem prime_178853 : Nat.Prime 178853 :=
  pocklington_one (n := 178853) (r := 733) (a := 2) (fuel := 20)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_119483009 : Nat.Prime 119483009 :=
  pocklington_two (n := 119483009) (r1 := 1151) (e1 := 1) (r2 := 811) (e2 := 1) (a := 2) (fuel := 30)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_106819238839 : Nat.Prime 106819238839 :=
  pocklington_two (n := 106819238839) (r1 := 178853) (e1 := 1) (r2 := 13) (e2 := 2) (a := 2) (fuel := 40)
    (by norm_num) prime_178853 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_R33 : Nat.Prime 104886621621366608159532115744039 :=
  pocklington_two (n := 104886621621366608159532115744039)
    (r1 := 106819238839) (e1 := 1) (r2 := 119483009) (e2 := 1) (a := 2) (fuel := 115)
    (by norm_num) prime_106819238839 prime_119483009 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_Q53 :
    Nat.Prime 11075231221618592513745760466207434363249588723425331 :=
  pocklington_one (n := 11075231221618592513745760466207434363249588723425331)
    (r := 104886621621366608159532115744039) (a := 3) (fuel := 180)
    (by norm_num) prime_R33 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Power formula in a commutative ring when `a ^ 2 = 0`: `(1 + a) ^ j = 1 + j * a`. -/
private theorem one_add_pow_of_sq_zero {R : Type*} [CommRing R] {a : R} (ha : a ^ 2 = 0) :
    ∀ j : ℕ, (1 + a) ^ j = 1 + (j : R) * a
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, one_add_pow_of_sq_zero ha j]
    push_cast
    linear_combination (j : R) * ha

/-- Power formula in a commutative ring when `a ^ 3 = 0`. -/
private theorem one_add_pow_of_cube_zero {R : Type*} [CommRing R] {a : R} (ha : a ^ 3 = 0) :
    ∀ j : ℕ, (1 + a) ^ j = 1 + (j : R) * a + (Nat.choose j 2 : R) * a ^ 2
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, one_add_pow_of_cube_zero ha j, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linear_combination (Nat.choose j 2 : R) * ha

/-- Power formula in a commutative ring when `a ^ 5 = 0`. -/
private theorem one_add_pow_of_fifth_zero {R : Type*} [CommRing R] {a : R} (ha : a ^ 5 = 0) :
    ∀ j : ℕ, (1 + a) ^ j =
      1 + (j : R) * a + (Nat.choose j 2 : R) * a ^ 2 +
      (Nat.choose j 3 : R) * a ^ 3 + (Nat.choose j 4 : R) * a ^ 4
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, one_add_pow_of_fifth_zero ha j,
      Nat.choose_succ_succ j 1, Nat.choose_one_right,
      Nat.choose_succ_succ j 2, Nat.choose_succ_succ j 3]
    push_cast
    linear_combination (Nat.choose j 4 : R) * ha

/-- If `p ≥ 5` is prime and `x : ZMod (p ^ 5)` projects to `1` in `ZMod p`, then `x ^ (p ^ 4) = 1`. -/
private theorem pow_p_fourth_eq_one_mod_fifth {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {x : ZMod (p ^ 5)}
    (hx : ZMod.castHom (dvd_pow_self p (by norm_num : 5 ≠ 0)) (ZMod p) x = 1) :
    x ^ (p ^ 4) = 1 := by
  have : NeZero (p ^ 5) := ⟨pow_ne_zero 5 hp.ne_zero⟩
  have hsub : ZMod.castHom (dvd_pow_self p (by norm_num : 5 ≠ 0)) (ZMod p) (x - 1) = 0 := by
    rw [map_sub, map_one, hx, sub_self]
  set v : ℕ := (x - 1).val with hvdef
  have hv_cast : ((v : ℕ) : ZMod (p ^ 5)) = x - 1 := ZMod.natCast_zmod_val (x - 1)
  have hvp : ((v : ℕ) : ZMod p) = 0 := by
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 5 ≠ 0)) (ZMod p)) hv_cast
    simpa [hsub] using h1
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff v p).1 hvp
  have ha : x - 1 = (p : ZMod (p ^ 5)) * (c : ZMod (p ^ 5)) := by
    rw [← hv_cast, hc]
    push_cast
    rfl
  have hp5_zero : ((p : ZMod (p ^ 5)) ^ 5) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ 5) (p ^ 5)).2 dvd_rfl
  have ha5 : (x - 1) ^ 5 = 0 := by
    rw [ha]
    linear_combination (c : ZMod (p ^ 5)) ^ 5 * hp5_zero
  have hx1 : x = 1 + (x - 1) := by ring
  obtain ⟨t2, ht2⟩ := hp.dvd_choose_self (by norm_num : 2 ≠ 0) (by omega)
  obtain ⟨t3, ht3⟩ := hp.dvd_choose_self (by norm_num : 3 ≠ 0) (by omega)
  obtain ⟨t4, ht4⟩ := hp.dvd_choose_self (by norm_num : 4 ≠ 0) (by omega)
  set d : ZMod (p ^ 5) :=
    (c : ZMod (p ^ 5)) +
    (p : ZMod (p ^ 5)) * (t2 : ZMod (p ^ 5)) * (c : ZMod (p ^ 5)) ^ 2 +
    (p : ZMod (p ^ 5)) ^ 2 * (t3 : ZMod (p ^ 5)) * (c : ZMod (p ^ 5)) ^ 3
  have hxp : x ^ p = 1 + (p : ZMod (p ^ 5)) ^ 2 * d := by
    rw [hx1, one_add_pow_of_fifth_zero ha5 p, ht2, ht3, ht4, ha]
    push_cast
    dsimp only [d]
    linear_combination (t4 : ZMod (p ^ 5)) * (c : ZMod (p ^ 5)) ^ 4 * hp5_zero
  have hb3 : ((p : ZMod (p ^ 5)) ^ 2 * d) ^ 3 = 0 := by
    linear_combination (p : ZMod (p ^ 5)) * d ^ 3 * hp5_zero
  have hxp2 : x ^ (p ^ 2) = 1 + (p : ZMod (p ^ 5)) ^ 3 * d := by
    rw [sq, pow_mul, hxp, one_add_pow_of_cube_zero hb3 p, ht2]
    push_cast
    linear_combination (t2 : ZMod (p ^ 5)) * d ^ 2 * hp5_zero
  have hc2 : ((p : ZMod (p ^ 5)) ^ 3 * d) ^ 2 = 0 := by
    linear_combination (p : ZMod (p ^ 5)) * d ^ 2 * hp5_zero
  have hxp3 : x ^ (p ^ 3) = 1 + (p : ZMod (p ^ 5)) ^ 4 * d := by
    rw [show p ^ 3 = p ^ 2 * p by ring, pow_mul, hxp2, one_add_pow_of_sq_zero hc2 p]
    ring
  have hd2 : ((p : ZMod (p ^ 5)) ^ 4 * d) ^ 2 = 0 := by
    linear_combination (p : ZMod (p ^ 5)) ^ 3 * d ^ 2 * hp5_zero
  rw [show p ^ 4 = p ^ 3 * p by ring, pow_mul, hxp3, one_add_pow_of_sq_zero hd2 p]
  linear_combination d * hp5_zero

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

/-- Quintic super-Wieferich lifting when `n = p ^ 5 * t` divides `2 ^ n + 2`. -/
private theorem quintic_wieferich_of_dvd {t p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp8 : p % 8 = 3)
    (ht4 : t % 4 = 2) (hdvd : p ^ 5 * t ∣ 2 ^ (p ^ 5 * t) + 2)
    (hord4 : orderOf (2 : ZMod p) % 4 = 2) :
    p ^ 5 ∣ 2 ^ ((p - 1) / 2) + 1 ∧
      p ^ 5 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 ∧
      p ^ 5 ∣ 2 ^ (t - 1) + 1 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hcop2 : Nat.Coprime 2 (p ^ 5) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  set u₅ : (ZMod (p ^ 5))ˣ := ZMod.unitOfCoprime 2 hcop2 with hu₅def
  have hu₅ : ((u₅ : ZMod (p ^ 5))) = 2 := by
    rw [hu₅def, ZMod.coe_unitOfCoprime]
    norm_num
  have hpos : 1 ≤ p ^ 5 * t := by
    have : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
    have : 2 ≤ t := by omega
    nlinarith
  have hM : p ^ 5 ∣ 2 ^ ((p ^ 5 * t - 1) + 1) + 2 := by
    rw [Nat.sub_add_cancel hpos]
    exact (dvd_mul_right (p ^ 5) t).trans hdvd
  have h2nt : (2 : ZMod (p ^ 5)) ^ (p ^ 5 * t - 1) = -1 :=
    OMA.R_mo_326123_R1.two_pow_eq_neg_one hM (hu₅ ▸ u₅.isUnit)
  have hu₅_nt : u₅ ^ (p ^ 5 * t - 1) = -1 := by
    ext
    rw [Units.val_pow_eq_pow_val, hu₅, h2nt, Units.val_neg, Units.val_one]
  set d₅ := orderOf u₅ with hd₅def
  have hd₅_2nt : d₅ ∣ 2 * (p ^ 5 * t - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₅_nt, neg_one_sq]
  have hd₅_phi : d₅ ∣ p ^ 4 * (p - 1) := by
    have h := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u₅)
    simpa [Nat.totient_prime_pow hp (by norm_num : 0 < 5)] using h
  have hnotp : ¬ p ∣ 2 * (p ^ 5 * t - 1) := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h2 | hnt
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
    · have hpn : p ∣ (p ^ 5 * t - 1) + 1 := by
        rw [Nat.sub_add_cancel hpos]
        exact (dvd_pow_self p (by norm_num : 5 ≠ 0)).trans (dvd_mul_right (p ^ 5) t)
      have hp1 : p ∣ 1 := (Nat.dvd_add_right hnt).1 hpn
      exact hp.one_lt.ne' (Nat.dvd_one.1 hp1)
  have hcop_d₅_p : Nat.Coprime d₅ p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hp).2
    intro h
    exact hnotp (h.trans hd₅_2nt)
  have hd₅_pm1 : d₅ ∣ p - 1 := (hcop_d₅_p.pow_right 4).dvd_of_dvd_mul_left hd₅_phi
  have hu₅_pm1 : u₅ ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.1 hd₅_pm1
  have hexp : p ^ 5 * t - 1 = (p - 1) * ((p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * t) + (t - 1) := by
    zify [hpos, show 1 ≤ p by omega, show 1 ≤ t by omega]
    ring
  have hu₅_t : u₅ ^ (t - 1) = -1 := by
    rw [hexp, pow_add, pow_mul, hu₅_pm1, one_pow, one_mul] at hu₅_nt
    exact hu₅_nt
  set d := orderOf (2 : ZMod p) with hddef
  set k := d / 2 with hkdef
  have hd2k : d = 2 * k := by omega
  have hkodd : Odd k := Nat.odd_iff.2 (by omega)
  have hd_dvd_d₅ : d ∣ d₅ := by
    apply orderOf_dvd_of_pow_eq_one
    have h1 : ((u₅ ^ d₅ : (ZMod (p ^ 5))ˣ) : ZMod (p ^ 5)) = 1 := by
      rw [hd₅def, pow_orderOf_eq_one, Units.val_one]
    rw [Units.val_pow_eq_pow_val, hu₅] at h1
    have h2 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 5 ≠ 0)) (ZMod p)) h1
    rw [map_pow, map_ofNat, map_one] at h2
    exact h2
  have hd₅_dvd_dp4 : d₅ ∣ d * p ^ 4 := by
    apply orderOf_dvd_of_pow_eq_one
    ext
    rw [Units.val_pow_eq_pow_val, hu₅, Units.val_one, pow_mul]
    apply pow_p_fourth_eq_one_mod_fifth hp hp5
    rw [map_pow, map_ofNat, hddef, pow_orderOf_eq_one]
  have hd₅_dvd_d : d₅ ∣ d := (hcop_d₅_p.pow_right 4).dvd_of_dvd_mul_right hd₅_dvd_dp4
  have hd₅_eq_d : d₅ = d := Nat.dvd_antisymm hd₅_dvd_d hd_dvd_d₅
  have hd₅_2t : d₅ ∣ 2 * (t - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₅_t, neg_one_sq]
  have hk_t : k ∣ t - 1 := by
    rw [hd₅_eq_d, hd2k] at hd₅_2t
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd₅_2t
  obtain ⟨u, hu⟩ := hk_t
  have huodd : Odd u := by
    have hku : (k * u) % 2 = 1 := by rw [← hu]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hku
    exact Nat.odd_iff.2 hku
  have hu₅_k : u₅ ^ k = -1 := by
    have hx2 : (u₅ ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hd2k, ← hd₅_eq_d, hd₅def, pow_orderOf_eq_one]
    obtain ⟨w, hw⟩ := huodd
    have hcalc : u₅ ^ (t - 1) = u₅ ^ k := by
      rw [hu, pow_mul, hw, pow_add, pow_mul, hx2, one_pow, one_mul, pow_one]
    rw [← hcalc, hu₅_t]
  have hk_pm1 : k ∣ (p - 1) / 2 := by
    have h1 : 2 * k ∣ 2 * ((p - 1) / 2) := by
      rw [← hd2k, ← hd₅_eq_d, show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact hd₅_pm1
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
  obtain ⟨v, hv⟩ := hk_pm1
  have hvodd : Odd v := by
    have hkv : (k * v) % 2 = 1 := by rw [← hv]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hkv
    exact Nat.odd_iff.2 hkv
  have hu₅_half : u₅ ^ ((p - 1) / 2) = -1 := by
    rw [hv, pow_mul, hu₅_k, hvodd.neg_one_pow]
  have to_dvd : ∀ e : ℕ, u₅ ^ e = -1 → p ^ 5 ∣ 2 ^ e + 1 := by
    intro e he
    have h2e : (2 : ZMod (p ^ 5)) ^ e = -1 := by
      have := congrArg (fun w : (ZMod (p ^ 5))ˣ => (w : ZMod (p ^ 5))) he
      simpa [Units.val_pow_eq_pow_val, hu₅] using this
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h2e]
    ring
  exact ⟨to_dvd _ hu₅_half, to_dvd _ hu₅_k, to_dvd _ hu₅_t⟩

/-- If `orderOf (2 : ZMod p) = 2 * k` and `0 < d < k`, then `Nat.Coprime p (2 ^ d + 1)`. -/
private theorem coprime_two_pow_add_one_of_lt_half_order {p k d : ℕ} (hp : p.Prime)
    (hord : orderOf (2 : ZMod p) = 2 * k) (hdpos : 0 < d) (hdlt : d < k) :
    Nat.Coprime p (2 ^ d + 1) := by
  refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdv => ?_
  have h0 : ((2 ^ d + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdv
  push_cast at h0
  have h2d : (2 : ZMod p) ^ d = -1 := eq_neg_of_add_eq_zero_left h0
  have h22d : (2 : ZMod p) ^ (2 * d) = 1 := by
    rw [mul_comm, pow_mul, h2d]
    norm_num
  have hord_dvd : orderOf (2 : ZMod p) ∣ 2 * d := orderOf_dvd_of_pow_eq_one h22d
  rw [hord] at hord_dvd
  have hle : 2 * k ≤ 2 * d := Nat.le_of_dvd (by omega) hord_dvd
  omega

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

/-- Prime-factor detection for `orderOf (2 : ZMod q) / 2`. -/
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

/-- If `p` is prime and `p ^ e ∣ A * B` with `Nat.Coprime A B`, then `p ^ e ∣ A ∨ p ^ e ∣ B`. -/
private theorem prime_pow_dvd_mul_coprime {p e A B : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime A B) (hdvd : p ^ e ∣ A * B) : p ^ e ∣ A ∨ p ^ e ∣ B := by
  by_cases hpA : p ∣ A
  · left
    have hpB : ¬ p ∣ B := fun hB => by
      have hg : p ∣ Nat.gcd A B := Nat.dvd_gcd hpA hB
      rw [hcop.gcd_eq_one] at hg
      exact hp.one_lt.ne' (Nat.dvd_one.1 hg)
    have hcop_pB : Nat.Coprime (p ^ e) B :=
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hpB).pow_left e
    exact hcop_pB.dvd_of_dvd_mul_right hdvd
  · right
    have hcop_pA : Nat.Coprime (p ^ e) A :=
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hpA).pow_left e
    exact hcop_pA.dvd_of_dvd_mul_left hdvd

/-- Unconditional improvement of the quartic cofactor bound from `358 ≤ s` to `454 ≤ s`
once `1000000 ≤ p` and `81 ≤ orderOf (2 : ZMod p) / 2`. -/
private theorem quartic_cofactor_ge_454 {s p : ℕ} (hp : p.Prime) (hp1M : 1000000 ≤ p)
    (hs16 : s % 16 = 2 ∨ s % 16 = 6) (hs358 : 358 ≤ s)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hk81 : 81 ≤ orderOf (2 : ZMod p) / 2)
    (hk_s : orderOf (2 : ZMod p) / 2 ∣ s - 1)
    (hpk4 : p ^ 4 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 4 * s →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 4 * s) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 4 = (s : ZMod (orderOf (2 : ZMod q) / 2))) :
    454 ≤ s := by
  have hcop_lt : ∀ q : ℕ, 1 ≤ q → q < 1000000 → Nat.Coprime p q := by
    intro q hq1 hqlt
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdv => ?_
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hnot5 : ¬ 5 ∣ s := fun h => by
    have h8 := (hfac 5 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot7 : ¬ 7 ∣ s := fun h => by
    have h8 := (hfac 7 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot73 : ¬ 73 ∣ s := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 73) (a := 9) (by norm_num) (by decide +kernel)
      (hfac 73 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot193 : ¬ 193 ∣ s := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 193) (b := 24) (by decide +kernel) (by decide +kernel)
      (hfac 193 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne358 : s ≠ 358 := by
    intro h358
    subst h358
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk_cases : k = 119 ∨ k = 357 := by
      have hkle : k ≤ 357 := Nat.le_of_dvd (by norm_num) hk_s
      obtain ⟨c, hc⟩ := hk_s
      have hc_le : c ≤ 4 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rcases hk_cases with hk119 | hk357
    · rw [hk119] at hpk4 hord_eq
      have hfac119 :
          2 ^ 119 + 1 = ((2 ^ 17 + 1) * 43) * (823679683 * 143162553165560959297) := by
        norm_num
      rw [hfac119] at hpk4
      have hcop17 : Nat.Coprime p (2 ^ 17 + 1) :=
        coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
      have hcop_pre : Nat.Coprime (p ^ 4) ((2 ^ 17 + 1) * 43) :=
        (hcop17.mul_right (hcop_lt 43 (by norm_num) (by norm_num))).pow_left 4
      have hdvd_AB : p ^ 4 ∣ 823679683 * 143162553165560959297 :=
        hcop_pre.dvd_of_dvd_mul_left hpk4
      have hlo : 1000000 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp1M 4
      rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd_AB with hA | hB
      · have hle := Nat.le_of_dvd (by norm_num) hA
        norm_num at hlo
        omega
      · have hle := Nat.le_of_dvd (by norm_num) hB
        norm_num at hlo
        omega
    · rw [hk357] at hpk4 hord_eq
      have hfac357 :
          2 ^ 357 + 1 =
            ((2 ^ 119 + 1) * (3 * 307 * 2857 * 5419 * 6529 * 428401)) *
            11075231221618592513745760466207434363249588723425331 := by
        decide +kernel
      rw [hfac357] at hpk4
      have hcop119 : Nat.Coprime p (2 ^ 119 + 1) :=
        coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
      have hcop_sm : Nat.Coprime p (3 * 307 * 2857 * 5419 * 6529 * 428401) := by
        refine (((((hcop_lt 3 (by norm_num) (by norm_num)).mul_right
          (hcop_lt 307 (by norm_num) (by norm_num))).mul_right
          (hcop_lt 2857 (by norm_num) (by norm_num))).mul_right
          (hcop_lt 5419 (by norm_num) (by norm_num))).mul_right
          (hcop_lt 6529 (by norm_num) (by norm_num))).mul_right
          (hcop_lt 428401 (by norm_num) (by norm_num))
      have hcop_pre :
          Nat.Coprime (p ^ 4) ((2 ^ 119 + 1) * (3 * 307 * 2857 * 5419 * 6529 * 428401)) :=
        (hcop119.mul_right hcop_sm).pow_left 4
      have hdvd_Q : p ^ 4 ∣ 11075231221618592513745760466207434363249588723425331 :=
        hcop_pre.dvd_of_dvd_mul_left hpk4
      have hp_dvd_Q : p ∣ 11075231221618592513745760466207434363249588723425331 :=
        (dvd_pow_self p (by norm_num : 4 ≠ 0)).trans hdvd_Q
      have hp_eq_Q : p = 11075231221618592513745760466207434363249588723425331 :=
        (Nat.prime_dvd_prime_iff_eq hp prime_Q53).1 hp_dvd_Q
      have hle := Nat.le_of_dvd (by norm_num) hdvd_Q
      rw [hp_eq_Q] at hle
      have hgt : 11075231221618592513745760466207434363249588723425331 <
          11075231221618592513745760466207434363249588723425331 ^ 4 := by
        nlinarith
      omega
  have hne374 : s ≠ 374 := by
    intro h374; subst h374
    have hinfo := hfac 11 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 11) / 2 :=
      prime_dvd_half_order (q := 11) (ℓ := 5) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h5 (by decide +kernel) hinfo.2.2.2
  have hne402 : s ≠ 402 := by
    intro h402; subst h402
    have hinfo := hfac 67 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 67) / 2 :=
      prime_dvd_half_order (q := 67) (ℓ := 3) (a := 1) (b := 11)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 4 * 402 := dvd_mul_of_dvd_right (by norm_num) _
    have h3g : 3 ∣ Nat.gcd (orderOf (2 : ZMod 67) / 2) (p ^ 4 * 402) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at h3g
    norm_num at h3g
  have hne418 : s ≠ 418 := by
    intro h418; subst h418
    have hinfo := hfac 11 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 11) / 2 :=
      prime_dvd_half_order (q := 11) (ℓ := 5) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h5 (by decide +kernel) hinfo.2.2.2
  have hne422 : s ≠ 422 := by
    intro h422; subst h422
    have hinfo := hfac 211 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 211) / 2 :=
      prime_dvd_half_order (q := 211) (ℓ := 3) (a := 1) (b := 35)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  by_contra hlt
  have hcases :
      s = 358 ∨ s = 370 ∨ s = 374 ∨ s = 386 ∨ s = 390 ∨ s = 402 ∨
      s = 406 ∨ s = 418 ∨ s = 422 ∨ s = 434 ∨ s = 438 ∨ s = 450 := by
    clear hcop_lt hnot5 hnot7 hnot73 hnot193 hne358 hne374 hne402 hne418 hne422
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hne358 rfl
  · exact hnot5 (by decide)
  · exact hne374 rfl
  · exact hnot193 (by decide)
  · exact hnot5 (by decide)
  · exact hne402 rfl
  · exact hnot7 (by decide)
  · exact hne418 rfl
  · exact hne422 rfl
  · exact hnot7 (by decide)
  · exact hnot73 (by decide)
  · exact hnot5 (by decide)

/-- Unconditional improvement of the quintic cofactor bound from `102 ≤ t` to `258 ≤ t`
once `1000000 ≤ p` and `101 ≤ orderOf (2 : ZMod p) / 2`. -/
private theorem quintic_cofactor_ge_258 {t p : ℕ} (hp : p.Prime) (hp1M : 1000000 ≤ p)
    (ht16 : t % 16 = 2 ∨ t % 16 = 6) (ht102 : 102 ≤ t)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hk101 : 101 ≤ orderOf (2 : ZMod p) / 2)
    (hk_t : orderOf (2 : ZMod p) / 2 ∣ t - 1)
    (hpk5 : p ^ 5 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hdvd : p ^ 5 * t ∣ 2 ^ (p ^ 5 * t) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 5 * t →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 5 * t) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 5 = (t : ZMod (orderOf (2 : ZMod q) / 2))) :
    258 ≤ t := by
  have hpos : 0 < p ^ 5 * t := by
    have : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
    nlinarith
  have hcop_lt : ∀ q : ℕ, 1 ≤ q → q < 1000000 → Nat.Coprime p q := by
    intro q hq1 hqlt
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdv => ?_
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hnot5 : ¬ 5 ∣ t := fun h => by
    have h8 := (hfac 5 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot7 : ¬ 7 ∣ t := fun h => by
    have h8 := (hfac 7 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot9 : ¬ 9 ∣ t := fun h => by
    have h3sq : 3 ^ 2 ∣ p ^ 5 * t := dvd_mul_of_dvd_right (by simpa using h) _
    have hw3 := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) h3sq
    norm_num at hw3
  have hnot121 : ¬ 121 ∣ t := fun h => by
    have h11sq : 11 ^ 2 ∣ p ^ 5 * t := dvd_mul_of_dvd_right (by simpa using h) _
    have hw11 := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) h11sq
    norm_num at hw11
  have hnot17 : ¬ 17 ∣ t := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 17) (b := 2) (by decide +kernel) (by decide +kernel)
      (hfac 17 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot41 : ¬ 41 ∣ t := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 41) (b := 5) (by decide +kernel) (by decide +kernel)
      (hfac 41 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot73 : ¬ 73 ∣ t := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 73) (a := 9) (by norm_num) (by decide +kernel)
      (hfac 73 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot89 : ¬ 89 ∣ t := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 89) (a := 11) (by norm_num) (by decide +kernel)
      (hfac 89 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot97 : ¬ 97 ∣ t := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 97) (b := 12) (by decide +kernel) (by decide +kernel)
      (hfac 97 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot113 : ¬ 113 ∣ t := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 113) (b := 7) (by decide +kernel) (by decide +kernel)
      (hfac 113 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne114 : t ≠ 114 := by
    intro h114; subst h114
    have hinfo := hfac 19 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 19) / 2 :=
      prime_dvd_half_order (q := 19) (ℓ := 3) (a := 2) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 5 * 114 := dvd_mul_of_dvd_right (by norm_num) _
    have h3g : 3 ∣ Nat.gcd (orderOf (2 : ZMod 19) / 2) (p ^ 5 * 114) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at h3g
    norm_num at h3g
  have hne118 : t ≠ 118 := by
    intro h118; subst h118
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk117 : k = 117 := by
      obtain ⟨c, hc⟩ := hk_t
      have hc1 : c = 1 := by nlinarith
      rw [hc1, mul_one] at hc
      exact hc.symm
    rw [hk117] at hpk5 hord_eq
    have hfac117 : 2 ^ 117 + 1 = (2 ^ 39 + 1) * (2 ^ 78 - 2 ^ 39 + 1) := by norm_num
    rw [hfac117] at hpk5
    have hcop39 : Nat.Coprime (p ^ 5) (2 ^ 39 + 1) :=
      (coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)).pow_left 5
    have hdvd_rem : p ^ 5 ∣ 2 ^ 78 - 2 ^ 39 + 1 := hcop39.dvd_of_dvd_mul_left hpk5
    have hle := Nat.le_of_dvd (by norm_num) hdvd_rem
    have hlo : 1000000 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp1M 5
    norm_num at hlo hle
    omega
  have hne134 : t ≠ 134 := by
    intro h134; subst h134
    have hinfo := hfac 67 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h11 : 11 ∣ orderOf (2 : ZMod 67) / 2 :=
      prime_dvd_half_order (q := 67) (ℓ := 11) (a := 1) (b := 3)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h11 (by decide +kernel) hinfo.2.2.2
  have hne166 : t ≠ 166 := by
    intro h166; subst h166
    have hinfo := hfac 83 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h41 : 41 ∣ orderOf (2 : ZMod 83) / 2 :=
      prime_dvd_half_order (q := 83) (ℓ := 41) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h41 (by decide +kernel) hinfo.2.2.2
  have hne214 : t ≠ 214 := by
    intro h214; subst h214
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk213 : k = 213 := by
      obtain ⟨c, hc⟩ := hk_t
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk213] at hpk5 hord_eq
    have hfac213 :
        2 ^ 213 + 1 =
          ((2 ^ 71 + 1) * (3 * 5113 * 17467 * 102241)) * 203525545766301306933226271929 := by
      decide +kernel
    rw [hfac213] at hpk5
    have hcop71 : Nat.Coprime p (2 ^ 71 + 1) :=
      coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (3 * 5113 * 17467 * 102241) := by
      refine (((hcop_lt 3 (by norm_num) (by norm_num)).mul_right
        (hcop_lt 5113 (by norm_num) (by norm_num))).mul_right
        (hcop_lt 17467 (by norm_num) (by norm_num))).mul_right
        (hcop_lt 102241 (by norm_num) (by norm_num))
    have hcop_pre : Nat.Coprime (p ^ 5) ((2 ^ 71 + 1) * (3 * 5113 * 17467 * 102241)) :=
      (hcop71.mul_right hcop_sm).pow_left 5
    have hdvd_rem : p ^ 5 ∣ 203525545766301306933226271929 :=
      hcop_pre.dvd_of_dvd_mul_left hpk5
    have hle := Nat.le_of_dvd (by norm_num) hdvd_rem
    have hlo : 1000000 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp1M 5
    norm_num at hlo
    omega
  by_contra hlt
  have hcases :
      t = 102 ∨ t = 114 ∨ t = 118 ∨ t = 130 ∨ t = 134 ∨ t = 146 ∨
      t = 150 ∨ t = 162 ∨ t = 166 ∨ t = 178 ∨ t = 182 ∨ t = 194 ∨
      t = 198 ∨ t = 210 ∨ t = 214 ∨ t = 226 ∨ t = 230 ∨ t = 242 ∨
      t = 246 := by
    clear hpos hcop_lt hnot5 hnot7 hnot9 hnot121 hnot17 hnot41 hnot73 hnot89 hnot97 hnot113
      hne114 hne118 hne134 hne166 hne214
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/-- No prime `p` with `600000 ≤ p < 1000000` and `p % 8 = 3` satisfies
`p ^ 4 ∣ 2 ^ ((p - 1) / 2) + 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 600000 ≤ p → p < 1000000 → p % 8 = 3 →
    ¬ p ^ 4 ∣ 2 ^ ((p - 1) / 2) + 1

/-- Quintic super-Wieferich branch (`p ^ 5 ∣ n`, writing `n = p ^ 5 * t`) with `1000000 ≤ p`,
`p % 8 = 3`, `p ^ 5 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 5 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`,
`p ^ 5 ∣ 2 ^ (t - 1) + 1`, `t % 16 ∈ {2, 6}`, `258 ≤ t`, `101 ≤ orderOf (2 : ZMod p) / 2`,
`orderOf (2 : ZMod p) / 2 ∣ t - 1`, and coprimality + quintic-residue constraints at every odd
prime divisor `q ∣ p ^ 5 * t`. -/
def H2 : Prop :=
  ∀ t p : ℕ, p.Prime → 1000000 ≤ p → p % 8 = 3 →
    p ^ 5 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 5 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 5 ∣ 2 ^ (t - 1) + 1 →
    (t % 16 = 2 ∨ t % 16 = 6) → 258 ≤ t →
    101 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ t - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 5 * t →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 5 * t) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 5 = (t : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 5 * t ∣ 2 ^ (p ^ 5 * t) + 2)

/-- Exact-quartic super-Wieferich branch (`p ^ 4 ∥ n`, writing `n = p ^ 4 * s` with
`Nat.Coprime p s`) with `1000000 ≤ p`, `p % 8 = 3`, `p ^ 4 ∣ 2 ^ ((p - 1) / 2) + 1`,
`p ^ 4 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`, `p ^ 4 ∣ 2 ^ (s - 1) + 1`, `s % 16 ∈ {2, 6}`,
`454 ≤ s`, `81 ≤ orderOf (2 : ZMod p) / 2`, `orderOf (2 : ZMod p) / 2 ∣ s - 1`, and coprimality +
quartic-residue constraints at every odd prime divisor `q ∣ p ^ 4 * s`. -/
def H3 : Prop :=
  ∀ s p : ℕ, p.Prime → 1000000 ≤ p → p % 8 = 3 → Nat.Coprime p s →
    p ^ 4 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 4 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 4 ∣ 2 ^ (s - 1) + 1 →
    (s % 16 = 2 ∨ s % 16 = 6) → 454 ≤ s →
    81 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ s - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 4 * s →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 4 * s) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 4 = (s : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 4 * s ∣ 2 ^ (p ^ 4 * s) + 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 s p hp hp600k hp8 hw4 hpk4 hps4 hs16 hs358 hk77 hk_s hfac hdvd
  have hp1M : 1000000 ≤ p := by
    by_contra hlt
    exact h1 p hp hp600k (by omega) hp8 hw4
  have hp_dvd_n : p ∣ p ^ 4 * s :=
    (dvd_pow_self p (by norm_num : 4 ≠ 0)).trans (dvd_mul_right _ _)
  have hp_ord4 : orderOf (2 : ZMod p) % 4 = 2 := (hfac p hp (by omega) hp_dvd_n).2.1
  set k := orderOf (2 : ZMod p) / 2 with hkdef
  have hkodd : k % 2 = 1 := by omega
  have hk_pm1 : k ∣ p - 1 := by
    have h2p : (2 : ZMod p) ^ (p - 1) = 1 := two_pow_pred_eq_one hp (by omega)
    have hd : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one h2p
    have h2k : 2 * k = orderOf (2 : ZMod p) := by omega
    exact (dvd_mul_left k 2).trans (h2k ▸ hd)
  have hk81 : 81 ≤ k := by
    by_contra hlt
    have hk79 : k ≤ 79 := by omega
    have hle : p ^ 4 ≤ 2 ^ k + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpk4
    have hpow : 2 ^ k ≤ 2 ^ 79 := Nat.pow_le_pow_right (by norm_num) hk79
    have hlo : 1000000 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp1M 4
    norm_num at hpow hlo
    omega
  by_cases hps_dvd : p ∣ s
  · obtain ⟨t, rfl⟩ := hps_dvd
    have hneq5 : p ^ 4 * (p * t) = p ^ 5 * t := by ring
    rw [hneq5] at hfac hdvd
    have ht16 : t % 16 = 2 ∨ t % 16 = 6 := cofactor_mod_sixteen_div hp8 hs16
    have htpos : 0 < t := by omega
    have ht4 : t % 4 = 2 := by omega
    obtain ⟨hw5, hpk5, hpt5⟩ := quintic_wieferich_of_dvd hp (by omega) hp8 ht4 hdvd hp_ord4
    have hk_t : k ∣ t - 1 := by
      have hpt : p * t - 1 = (p - 1) * t + (t - 1) := by
        have : 1 ≤ p * t := by nlinarith
        zify [this, show 1 ≤ p by omega, show 1 ≤ t by omega]
        ring
      rw [hpt] at hk_s
      exact (Nat.dvd_add_right (hk_pm1.mul_right t)).1 hk_s
    have hk101 : 101 ≤ k := by
      by_contra hlt
      have hk99 : k ≤ 99 := by omega
      have hle : p ^ 5 ≤ 2 ^ k + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpk5
      have hpow : 2 ^ k ≤ 2 ^ 99 := Nat.pow_le_pow_right (by norm_num) hk99
      have hlo : 1000000 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp1M 5
      norm_num at hpow hlo
      omega
    have ht102 : 102 ≤ t := by
      have ht1pos : 0 < t - 1 := by omega
      have hle : k ≤ t - 1 := Nat.le_of_dvd ht1pos hk_t
      omega
    have hfac_quint : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 5 * t →
        (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
        Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 5 * t) ∧
        ∃ x : ZMod (orderOf (2 : ZMod q) / 2),
          x ^ 5 = (t : ZMod (orderOf (2 : ZMod q) / 2)) := by
      intro q hq hq2 hqn
      obtain ⟨hq8, hqord, hqcop, _⟩ := hfac q hq hq2 hqn
      exact ⟨hq8, hqord, hqcop, pow_residue_of_dvd (by norm_num) hp htpos hdvd hq hq2 hqn hqord⟩
    have ht258 : 258 ≤ t :=
      quintic_cofactor_ge_258 hp hp1M ht16 ht102 hp_ord4 hk101 hk_t hpk5 hdvd hfac_quint
    exact h2 t p hp hp1M hp8 hw5 hpk5 hpt5 ht16 ht258 hk101 hk_t hfac_quint hdvd
  · have hcop_ps : Nat.Coprime p s := (Nat.Prime.coprime_iff_not_dvd hp).2 hps_dvd
    have hs454 : 454 ≤ s :=
      quartic_cofactor_ge_454 hp hp1M hs16 hs358 hp_ord4 hk81 hk_s hpk4 hfac
    exact h3 s p hp hp1M hp8 hcop_ps hw4 hpk4 hps4 hs16 hs454 hk81 hk_s hfac hdvd

end OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1
