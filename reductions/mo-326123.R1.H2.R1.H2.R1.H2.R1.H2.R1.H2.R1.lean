import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- (MathOverflow 326123 / OEIS A006517)
-- Credit: @bigdegenenergy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
Structural reduction of the quintic super-Wieferich branch `mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2`.

Suppose `n = p ^ 5 * t` divides `2 ^ n + 2`, where `p ≥ 1000000` is a prime with `p % 8 = 3`,
`p ^ 5 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 5 ∣ 2 ^ k + 1` (for `k := orderOf (2 : ZMod p) / 2`),
`p ^ 5 ∣ 2 ^ (t - 1) + 1`, `t % 16 ∈ {2, 6}`, `258 ≤ t`, `101 ≤ k`, `k ∣ t - 1`, and every odd
prime divisor `q ∣ n` satisfies `q % 8 ∈ {1, 3}`, `orderOf (2 : ZMod q) % 4 = 2`,
`Nat.Coprime k_q n`, and `∃ x : ZMod k_q, x ^ 5 = t`.

We prove unconditionally (once `1600000 ≤ p` is separated as the finite check `H1`):
* The quintic half-order bound rises from `101 ≤ k` to `105 ≤ k` (since `2 ^ 103 + 1 < 1600000 ^ 5`).
* Combining `t % 16 ∈ {2, 6}`, small prime exclusions (`5, 7, 13, 137`), non-Wieferich square
  exclusions (`9 ∤ t`), and primitive-part exclusions of `t = 258, 262, 278, 326` (via Pocklington
  primality certificates for the 43-digit factor of `Φ_514(2)` and the 34-digit factor of `Φ_650(2)`,
  a combined Pocklington + Morrison `N + 1` primality certificate for the 70-digit factor of `Φ_554(2)`,
  and the coprime small-factor split of `Φ_522(2)`) raises the quintic cofactor bound unconditionally
  from `258 ≤ t` to `354 ≤ t`.
* When `p ∣ t`, writing `t = p * u` (so `n = p ^ 6 * u`), `p` lifts to a sextic super-Wieferich
  prime with `p ^ 6 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 6 ∣ 2 ^ k + 1`, `p ^ 6 ∣ 2 ^ (u - 1) + 1`,
  `125 ≤ k`, `k ∣ u - 1`, `u % 16 ∈ {2, 6}`, and the sextic-residue obstruction
  `∃ x : ZMod k_q, x ^ 6 = (u : ZMod k_q)` at every odd prime `q ∣ n`. Combining these with
  small prime / square exclusions, sextic-residue obstructions at `q ∈ {43, 67, 107, 131, 139, 163}`,
  and the algebraic split `2 ^ 165 + 1 = (2 ^ 55 + 1) * (2 ^ 110 - 2 ^ 55 + 1)` for `u = 166`
  raises the sextic cofactor bound to `354 ≤ u`.

This splits `mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` into:
* `H1`: no prime `p` with `1000000 ≤ p < 1600000` and `p % 8 = 3` satisfies
  `p ^ 5 ∣ 2 ^ ((p - 1) / 2) + 1`.
* `H2`: sextic super-Wieferich branch (`p ^ 6 ∣ n`, `1600000 ≤ p`, `125 ≤ k`, `354 ≤ u`).
* `H3`: exact-quintic super-Wieferich branch (`Nat.Coprime p t`, `1600000 ≤ p`, `105 ≤ k`, `354 ≤ t`).
-/

namespace OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

/-- Quadratic extension `(ZMod q)[√D]` represented as pairs `(a, b)` for Morrison `N + 1` primality tests. -/
private structure QExt (q D : ℕ) where
  re : ZMod q
  im : ZMod q

private theorem QExt.ext_iff {q D : ℕ} {x y : QExt q D} :
    x = y ↔ x.re = y.re ∧ x.im = y.im := by
  cases x; cases y; simp

private instance {q D : ℕ} : Zero (QExt q D) := ⟨⟨0, 0⟩⟩
private instance {q D : ℕ} : One (QExt q D) := ⟨⟨1, 0⟩⟩
private instance {q D : ℕ} : Add (QExt q D) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance {q D : ℕ} : Neg (QExt q D) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance {q D : ℕ} : Sub (QExt q D) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance {q D : ℕ} : Mul (QExt q D) :=
  ⟨fun x y => ⟨x.re * y.re + (D : ZMod q) * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
private instance {q D : ℕ} : NatCast (QExt q D) := ⟨fun n => ⟨(n : ZMod q), 0⟩⟩
private instance {q D : ℕ} : IntCast (QExt q D) := ⟨fun z => ⟨(z : ZMod q), 0⟩⟩

private instance {q D : ℕ} : CommRing (QExt q D) where
  add := (· + ·)
  zero := 0
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  one := 1
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast := Nat.cast
  intCast := Int.cast
  add_assoc a b c := by
    change (⟨(a.re + b.re) + c.re, (a.im + b.im) + c.im⟩ : QExt q D) =
      ⟨a.re + (b.re + c.re), a.im + (b.im + c.im)⟩
    rw [QExt.ext_iff]; constructor <;> ring
  zero_add a := by
    change (⟨0 + a.re, 0 + a.im⟩ : QExt q D) = a
    rw [QExt.ext_iff]; constructor <;> ring
  add_zero a := by
    change (⟨a.re + 0, a.im + 0⟩ : QExt q D) = a
    rw [QExt.ext_iff]; constructor <;> ring
  add_comm a b := by
    change (⟨a.re + b.re, a.im + b.im⟩ : QExt q D) = ⟨b.re + a.re, b.im + a.im⟩
    rw [QExt.ext_iff]; constructor <;> ring
  neg_add_cancel a := by
    change (⟨-a.re + a.re, -a.im + a.im⟩ : QExt q D) = ⟨0, 0⟩
    rw [QExt.ext_iff]; constructor <;> ring
  sub_eq_add_neg a b := by
    change (⟨a.re - b.re, a.im - b.im⟩ : QExt q D) = ⟨a.re + -b.re, a.im + -b.im⟩
    rw [QExt.ext_iff]; constructor <;> ring
  mul_assoc a b c := by
    change (⟨(a.re * b.re + (D : ZMod q) * a.im * b.im) * c.re +
        (D : ZMod q) * (a.re * b.im + a.im * b.re) * c.im,
      (a.re * b.re + (D : ZMod q) * a.im * b.im) * c.im +
        (a.re * b.im + a.im * b.re) * c.re⟩ : QExt q D) =
      ⟨a.re * (b.re * c.re + (D : ZMod q) * b.im * c.im) +
        (D : ZMod q) * a.im * (b.re * c.im + b.im * c.re),
      a.re * (b.re * c.im + b.im * c.re) +
        a.im * (b.re * c.re + (D : ZMod q) * b.im * c.im)⟩
    rw [QExt.ext_iff]; constructor <;> ring
  one_mul a := by
    change (⟨1 * a.re + (D : ZMod q) * 0 * a.im, 1 * a.im + 0 * a.re⟩ : QExt q D) = a
    rw [QExt.ext_iff]; constructor <;> ring
  mul_one a := by
    change (⟨a.re * 1 + (D : ZMod q) * a.im * 0, a.re * 0 + a.im * 1⟩ : QExt q D) = a
    rw [QExt.ext_iff]; constructor <;> ring
  left_distrib a b c := by
    change (⟨a.re * (b.re + c.re) + (D : ZMod q) * a.im * (b.im + c.im),
      a.re * (b.im + c.im) + a.im * (b.re + c.re)⟩ : QExt q D) =
      ⟨(a.re * b.re + (D : ZMod q) * a.im * b.im) + (a.re * c.re + (D : ZMod q) * a.im * c.im),
      (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)⟩
    rw [QExt.ext_iff]; constructor <;> ring
  right_distrib a b c := by
    change (⟨(a.re + b.re) * c.re + (D : ZMod q) * (a.im + b.im) * c.im,
      (a.re + b.re) * c.im + (a.im + b.im) * c.re⟩ : QExt q D) =
      ⟨(a.re * c.re + (D : ZMod q) * a.im * c.im) + (b.re * c.re + (D : ZMod q) * b.im * c.im),
      (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re)⟩
    rw [QExt.ext_iff]; constructor <;> ring
  zero_mul a := by
    change (⟨0 * a.re + (D : ZMod q) * 0 * a.im, 0 * a.im + 0 * a.re⟩ : QExt q D) = ⟨0, 0⟩
    rw [QExt.ext_iff]; constructor <;> ring
  mul_zero a := by
    change (⟨a.re * 0 + (D : ZMod q) * a.im * 0, a.re * 0 + a.im * 0⟩ : QExt q D) = ⟨0, 0⟩
    rw [QExt.ext_iff]; constructor <;> ring
  mul_comm a b := by
    change (⟨a.re * b.re + (D : ZMod q) * a.im * b.im, a.re * b.im + a.im * b.re⟩ : QExt q D) =
      ⟨b.re * a.re + (D : ZMod q) * b.im * a.im, b.re * a.im + b.im * a.re⟩
    rw [QExt.ext_iff]; constructor <;> ring
  natCast_zero := by
    change (⟨((0 : ℕ) : ZMod q), 0⟩ : QExt q D) = ⟨0, 0⟩
    simp
  natCast_succ n := by
    change (⟨((n + 1 : ℕ) : ZMod q), 0⟩ : QExt q D) = ⟨(n : ZMod q) + 1, 0 + 0⟩
    rw [QExt.ext_iff]; simp
  intCast_ofNat n := by
    change (⟨((n : ℤ) : ZMod q), 0⟩ : QExt q D) = ⟨(n : ZMod q), 0⟩
    simp
  intCast_negSucc n := by
    change (⟨((Int.negSucc n : ℤ) : ZMod q), 0⟩ : QExt q D) = ⟨-((n + 1 : ℕ) : ZMod q), -0⟩
    rw [QExt.ext_iff]; simp

private theorem QExt.charP (q D : ℕ) : CharP (QExt q D) q := by
  constructor
  intro n
  change (⟨(n : ZMod q), 0⟩ : QExt q D) = ⟨0, 0⟩ ↔ q ∣ n
  rw [QExt.ext_iff]
  simp [ZMod.natCast_eq_zero_iff]

private theorem QExt.re_pow {q D : ℕ} (a : ZMod q) :
    ∀ k : ℕ, (⟨a, 0⟩ : QExt q D) ^ k = ⟨a ^ k, 0⟩
  | 0 => by
    simp only [pow_zero]
    rfl
  | k + 1 => by
    rw [pow_succ, QExt.re_pow a k]
    change (⟨a ^ k * a + (D : ZMod q) * 0 * 0, a ^ k * 0 + 0 * a⟩ : QExt q D) = ⟨a ^ (k + 1), 0⟩
    rw [QExt.ext_iff]
    constructor <;> ring

private theorem QExt.im_pow_odd {q D : ℕ} (k : ℕ) :
    (⟨0, 1⟩ : QExt q D) ^ (2 * k + 1) = ⟨0, (D : ZMod q) ^ k⟩ := by
  have hsq : (⟨0, 1⟩ : QExt q D) ^ 2 = ⟨(D : ZMod q), 0⟩ := by
    rw [sq]
    change (⟨0 * 0 + (D : ZMod q) * 1 * 1, 0 * 1 + 1 * 0⟩ : QExt q D) = ⟨(D : ZMod q), 0⟩
    rw [QExt.ext_iff]
    constructor <;> ring
  rw [pow_succ, pow_mul, hsq, QExt.re_pow]
  change (⟨(D : ZMod q) ^ k * 0 + (D : ZMod q) * 0 * 1,
    (D : ZMod q) ^ k * 1 + 0 * 0⟩ : QExt q D) = ⟨0, (D : ZMod q) ^ k⟩
  rw [QExt.ext_iff]
  constructor <;> ring

/-- Tail-recursive modular multiplication and exponentiation in `ℤ[√D] / (m)`. -/
private def lucasMul (D m : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + D * x.2 * y.2) % m, (x.1 * y.2 + x.2 * y.1) % m)

private def lucasPowAcc (D m : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ → ℕ × ℕ
  | 0, acc, _, _ => acc
  | fuel + 1, acc, b, e =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then lucasMul D m acc b else acc
      lucasPowAcc D m fuel acc' (lucasMul D m b b) (e / 2)

private def QExt.ofPair (q D : ℕ) (p : ℕ × ℕ) : QExt q D :=
  ⟨(p.1 : ZMod q), (p.2 : ZMod q)⟩

private theorem lucasPowAcc_proj {q D n : ℕ} (hqn : q ∣ n) :
    ∀ fuel (acc b : ℕ × ℕ) (e : ℕ), e < 2 ^ fuel →
      QExt.ofPair q D (lucasPowAcc D n fuel acc b e) =
        QExt.ofPair q D acc * (QExt.ofPair q D b) ^ e := by
  have hcast_mod : ∀ t : ℕ, ((t % n : ℕ) : ZMod q) = (t : ZMod q) := by
    intro t
    have hdiv := Nat.div_add_mod t n
    have hq0 : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).2 hqn
    have h1 := congrArg (fun x : ℕ => (x : ZMod q)) hdiv
    push_cast at h1
    rw [hq0, zero_mul, zero_add] at h1
    exact h1
  have hmul_proj : ∀ x y : ℕ × ℕ,
      QExt.ofPair q D (lucasMul D n x y) = QExt.ofPair q D x * QExt.ofPair q D y := by
    intro x y
    change (⟨(((x.1 * y.1 + D * x.2 * y.2) % n : ℕ) : ZMod q),
      (((x.1 * y.2 + x.2 * y.1) % n : ℕ) : ZMod q)⟩ : QExt q D) =
      ⟨(x.1 : ZMod q) * (y.1 : ZMod q) + (D : ZMod q) * (x.2 : ZMod q) * (y.2 : ZMod q),
        (x.1 : ZMod q) * (y.2 : ZMod q) + (x.2 : ZMod q) * (y.1 : ZMod q)⟩
    rw [QExt.ext_iff]
    constructor
    · exact (hcast_mod _).trans (by push_cast; rfl)
    · exact (hcast_mod _).trans (by push_cast; rfl)
  intro fuel
  induction fuel with
  | zero =>
    intro acc b e he
    have he0 : e = 0 := by omega
    subst he0
    simp [lucasPowAcc]
  | succ fuel ih =>
    intro acc b e he
    unfold lucasPowAcc
    by_cases h0 : e = 0
    · subst h0
      simp
    · have hhalf_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      simp only [h0, beq_iff_eq, ↓reduceIte]
      by_cases h2 : e % 2 = 1
      · simp only [h2, ↓reduceIte]
        rw [ih _ _ _ hhalf_lt, hmul_proj, hmul_proj]
        have he_eq : e = 2 * (e / 2) + 1 := by omega
        calc QExt.ofPair q D acc * QExt.ofPair q D b *
              (QExt.ofPair q D b * QExt.ofPair q D b) ^ (e / 2)
            = QExt.ofPair q D acc *
                (QExt.ofPair q D b * (QExt.ofPair q D b ^ 2) ^ (e / 2)) := by
              rw [sq, mul_assoc]
          _ = QExt.ofPair q D acc * QExt.ofPair q D b ^ e := by
              rw [← pow_mul, ← pow_succ', ← he_eq]
      · simp only [h2, ↓reduceIte]
        rw [ih _ _ _ hhalf_lt, hmul_proj]
        have he_eq : e = 2 * (e / 2) := by omega
        rw [← sq, ← pow_mul, ← he_eq]

/-- Single-prime Morrison `N + 1` primality test using norm-1 element `u + √(u ^ 2 - 1)`. -/
private theorem morrison_one {n r u fuel : ℕ} (hn1 : 1 < n) (hnodd : n % 2 = 1)
    (hr : r.Prime) (hrodd : r % 2 = 1) (hr_dvd : r ∣ n + 1) (hsq : n < r * r)
    (hu2 : 2 ≤ u) (hcopD : Nat.Coprime (u * u - 1) n) (hf : n + 1 < 2 ^ fuel)
    (h1 : lucasPowAcc (u * u - 1) n fuel (1, 0) (u, 1) (n + 1) = (1, 0))
    (hcop2 : Nat.Coprime (lucasPowAcc (u * u - 1) n fuel (1, 0) (u, 1) ((n + 1) / r)).2 n) :
    n.Prime := by
  set D := u * u - 1 with hDdef
  have hDu : D + 1 = u * u := by
    have : 4 ≤ u * u := by nlinarith
    omega
  by_contra hnot
  set q := n.minFac with hqdef
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqn : q ∣ n := Nat.minFac_dvd n
  have hqsq : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h2 | ho
    · rw [h2] at hqn
      omega
    · exact ho
  have := Fact.mk hq
  have : CharP (QExt q D) q := QExt.charP q D
  set α : QExt q D := ⟨(u : ZMod q), 1⟩ with hαdef
  set αbar : QExt q D := ⟨(u : ZMod q), -1⟩ with hαbardef
  have hnorm : α * αbar = 1 := by
    change (⟨(u : ZMod q) * (u : ZMod q) + (D : ZMod q) * 1 * (-1),
      (u : ZMod q) * (-1) + 1 * (u : ZMod q)⟩ : QExt q D) = ⟨1, 0⟩
    rw [QExt.ext_iff]
    constructor
    · have hcast : (D : ZMod q) + 1 = (u : ZMod q) * (u : ZMod q) := by
        have h := congrArg (fun t : ℕ => (t : ZMod q)) hDu
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using h
      linear_combination -hcast
    · ring
  have hDne0 : (D : ZMod q) ≠ 0 := by
    intro h0
    have hqD : q ∣ D := (ZMod.natCast_eq_zero_iff D q).1 h0
    have hqg : q ∣ Nat.gcd D n := Nat.dvd_gcd hqD hqn
    rw [hcopD.gcd_eq_one] at hqg
    exact hq.one_lt.ne' (Nat.dvd_one.1 hqg)
  have hDq_sq : ((D : ZMod q) ^ ((q - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (q - 1) / 2 * 2 = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hDne0
  have hα_frob : α ^ q = ⟨(u : ZMod q), (D : ZMod q) ^ ((q - 1) / 2)⟩ := by
    have hsplit : α = (⟨(u : ZMod q), 0⟩ : QExt q D) + ⟨0, 1⟩ := by
      change α = ⟨(u : ZMod q) + 0, 0 + 1⟩
      rw [QExt.ext_iff]
      simp [hαdef]
    rw [hsplit, add_pow_char, QExt.re_pow, ZMod.pow_card]
    have hq_odd_eq : q = 2 * ((q - 1) / 2) + 1 := by omega
    have him_pow : (⟨0, 1⟩ : QExt q D) ^ q = ⟨0, (D : ZMod q) ^ ((q - 1) / 2)⟩ :=
      (congrArg (fun k : ℕ => (⟨0, 1⟩ : QExt q D) ^ k) hq_odd_eq).trans (QExt.im_pow_odd ((q - 1) / 2))
    rw [him_pow]
    change (⟨(u : ZMod q) + 0, 0 + (D : ZMod q) ^ ((q - 1) / 2)⟩ : QExt q D) =
      ⟨(u : ZMod q), (D : ZMod q) ^ ((q - 1) / 2)⟩
    rw [QExt.ext_iff]
    simp
  have hα_qpm1 : α ^ (q - 1) = 1 ∨ α ^ (q + 1) = 1 := by
    rcases sq_eq_one_iff.1 hDq_sq with hs1 | hsm1
    · left
      have hαq : α ^ q = α := by rw [hα_frob, hs1]
      calc α ^ (q - 1) = α ^ (q - 1) * (α * αbar) := by rw [hnorm, mul_one]
        _ = α ^ ((q - 1) + 1) * αbar := by rw [← mul_assoc, ← pow_succ]
        _ = α ^ q * αbar := by rw [Nat.sub_add_cancel hq.one_lt.le]
        _ = 1 := by rw [hαq, hnorm]
    · right
      have hαq : α ^ q = αbar := by rw [hα_frob, hsm1]
      rw [pow_succ, hαq, mul_comm, hnorm]
  have hof1 : QExt.ofPair q D (1, 0) = 1 := by
    change (⟨((1 : ℕ) : ZMod q), ((0 : ℕ) : ZMod q)⟩ : QExt q D) = ⟨1, 0⟩
    simp
  have hofu : QExt.ofPair q D (u, 1) = α := by
    change (⟨(u : ZMod q), ((1 : ℕ) : ZMod q)⟩ : QExt q D) = ⟨(u : ZMod q), 1⟩
    simp
  have hα_np1 : α ^ (n + 1) = 1 := by
    have hp := lucasPowAcc_proj (D := D) hqn fuel (1, 0) (u, 1) (n + 1) hf
    rw [h1, hof1, hofu, one_mul] at hp
    exact hp.symm
  have hα_div_ne : α ^ ((n + 1) / r) ≠ 1 := by
    intro heq
    have hdiv_lt : (n + 1) / r < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hf
    have hp := lucasPowAcc_proj (D := D) hqn fuel (1, 0) (u, 1) ((n + 1) / r) hdiv_lt
    rw [hof1, hofu, heq, one_mul] at hp
    have him0 : ((lucasPowAcc D n fuel (1, 0) (u, 1) ((n + 1) / r)).2 : ZMod q) = 0 :=
      (QExt.ext_iff.1 hp).2
    have hqim : q ∣ (lucasPowAcc D n fuel (1, 0) (u, 1) ((n + 1) / r)).2 :=
      (ZMod.natCast_eq_zero_iff _ q).1 him0
    have hqg : q ∣ Nat.gcd (lucasPowAcc D n fuel (1, 0) (u, 1) ((n + 1) / r)).2 n :=
      Nat.dvd_gcd hqim hqn
    rw [hcop2.gcd_eq_one] at hqg
    exact hq.one_lt.ne' (Nat.dvd_one.1 hqg)
  have hr_ord : r ∣ orderOf α := by
    by_contra hnotr
    have hd_np1 : orderOf α ∣ n + 1 := orderOf_dvd_of_pow_eq_one hα_np1
    have hcop_dr : Nat.Coprime (orderOf α) r :=
      ((Nat.Prime.coprime_iff_not_dvd hr).2 hnotr).symm
    obtain ⟨K, hK⟩ := hr_dvd
    have hd_K : orderOf α ∣ K := hcop_dr.dvd_of_dvd_mul_left (hK ▸ hd_np1)
    have hdivK : (n + 1) / r = K := by rw [hK, Nat.mul_div_cancel_left _ hr.pos]
    rw [← hdivK] at hd_K
    exact hα_div_ne (orderOf_dvd_iff_pow_eq_one.1 hd_K)
  have hr_le : r ≤ q + 1 := by
    rcases hα_qpm1 with hqm | hqp
    · have hd := hr_ord.trans (orderOf_dvd_of_pow_eq_one hqm)
      have := Nat.le_of_dvd (by have := hq.two_le; omega) hd
      omega
    · have hd := hr_ord.trans (orderOf_dvd_of_pow_eq_one hqp)
      exact Nat.le_of_dvd (by omega) hd
  have hqr : q < r := by
    by_contra hge
    have hle : r ≤ q := by omega
    have hmul : r * r ≤ q * q := Nat.mul_le_mul hle hle
    rw [sq] at hqsq
    omega
  omega

/-- Primality certificate chain for the 34-digit factor of `Φ_650(2)` (`k = 325`). -/
private theorem prime_192480737 : Nat.Prime 192480737 :=
  pocklington_two (n := 192480737) (r1 := 523) (e1 := 1) (r2 := 53) (e2 := 1) (a := 2) (fuel := 29)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_22726970540539 : Nat.Prime 22726970540539 :=
  pocklington_one (n := 22726970540539) (r := 192480737) (a := 2) (fuel := 46)
    (by norm_num) prime_192480737 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_90907882162157 : Nat.Prime 90907882162157 :=
  pocklington_one (n := 90907882162157) (r := 22726970540539) (a := 2) (fuel := 48)
    (by norm_num) prime_22726970540539 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_10497091335638474197781 : Nat.Prime 10497091335638474197781 :=
  pocklington_one (n := 10497091335638474197781) (r := 90907882162157) (a := 2) (fuel := 75)
    (by norm_num) prime_90907882162157 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_Q34 : Nat.Prime 1245660907214169781926561543788801 :=
  pocklington_one (n := 1245660907214169781926561543788801)
    (r := 10497091335638474197781) (a := 3) (fuel := 111)
    (by norm_num) prime_10497091335638474197781 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Primality certificate chain for the 43-digit factor of `Φ_514(2)` (`k = 257`). -/
private theorem prime_78642433 : Nat.Prime 78642433 :=
  pocklington_two (n := 78642433) (r1 := 2) (e1 := 8) (r2 := 107) (e2 := 1) (a := 5) (fuel := 28)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_14089529 : Nat.Prime 14089529 :=
  pocklington_one (n := 14089529) (r := 7369) (a := 2) (fuel := 25)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_571745977638173413 : Nat.Prime 571745977638173413 :=
  pocklington_two (n := 571745977638173413)
    (r1 := 78642433) (e1 := 1) (r2 := 14089529) (e2 := 1) (a := 2) (fuel := 60)
    (by norm_num) prime_78642433 prime_14089529 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_85413737032617366782660493961 :
    Nat.Prime 85413737032617366782660493961 :=
  pocklington_one (n := 85413737032617366782660493961)
    (r := 571745977638173413) (a := 2) (fuel := 98)
    (by norm_num) prime_571745977638173413 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_Q43 :
    Nat.Prime 4000659204579114753312310878847043394855313 :=
  pocklington_one (n := 4000659204579114753312310878847043394855313)
    (r := 85413737032617366782660493961) (a := 3) (fuel := 143)
    (by norm_num) prime_85413737032617366782660493961 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Primality certificate chain for the 70-digit factor of `Φ_554(2)` (`k = 277`). -/
private theorem prime_416881 : Nat.Prime 416881 :=
  pocklington_two (n := 416881) (r1 := 193) (e1 := 1) (r2 := 3) (e2 := 3) (a := 2) (fuel := 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_408283 : Nat.Prime 408283 :=
  pocklington_one (n := 408283) (r := 9721) (a := 2) (fuel := 20)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_899705878257379 : Nat.Prime 899705878257379 :=
  pocklington_two (n := 899705878257379)
    (r1 := 416881) (e1 := 1) (r2 := 408283) (e2 := 1) (a := 2) (fuel := 51)
    (by norm_num) prime_416881 prime_408283 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_16194705808632822001 : Nat.Prime 16194705808632822001 :=
  pocklington_one (n := 16194705808632822001) (r := 899705878257379) (a := 2) (fuel := 65)
    (by norm_num) prime_899705878257379 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_P31 : Nat.Prime 1604245986354756851948997682991 :=
  pocklington_one (n := 1604245986354756851948997682991)
    (r := 16194705808632822001) (a := 2) (fuel := 102)
    (by norm_num) prime_16194705808632822001 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_R61 :
    Nat.Prime 1498334534147365637034212866579536294255395465722849561378133 :=
  morrison_one (n := 1498334534147365637034212866579536294255395465722849561378133)
    (r := 1604245986354756851948997682991) (u := 2) (fuel := 201)
    (by norm_num) (by norm_num) prime_P31 (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_Q70 :
    Nat.Prime 3138280009399679017344631051542622769205877134953845128202334345822857 :=
  pocklington_one (n := 3138280009399679017344631051542622769205877134953845128202334345822857)
    (r := 1498334534147365637034212866579536294255395465722849561378133) (a := 3) (fuel := 232)
    (by norm_num) prime_R61 (by decide +kernel) (by norm_num) (by norm_num)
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

/-- Power formula in a commutative ring when `a ^ 6 = 0`. -/
private theorem one_add_pow_of_sixth_zero {R : Type*} [CommRing R] {a : R} (ha : a ^ 6 = 0) :
    ∀ j : ℕ, (1 + a) ^ j =
      1 + (j : R) * a + (Nat.choose j 2 : R) * a ^ 2 +
      (Nat.choose j 3 : R) * a ^ 3 + (Nat.choose j 4 : R) * a ^ 4 +
      (Nat.choose j 5 : R) * a ^ 5
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, one_add_pow_of_sixth_zero ha j,
      Nat.choose_succ_succ j 1, Nat.choose_one_right,
      Nat.choose_succ_succ j 2, Nat.choose_succ_succ j 3,
      Nat.choose_succ_succ j 4]
    push_cast
    linear_combination (Nat.choose j 5 : R) * ha

/-- If `p ≥ 7` is prime and `x : ZMod (p ^ 6)` projects to `1` in `ZMod p`, then `x ^ (p ^ 5) = 1`. -/
private theorem pow_p_fifth_eq_one_mod_sixth {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {x : ZMod (p ^ 6)}
    (hx : ZMod.castHom (dvd_pow_self p (by norm_num : 6 ≠ 0)) (ZMod p) x = 1) :
    x ^ (p ^ 5) = 1 := by
  have : NeZero (p ^ 6) := ⟨pow_ne_zero 6 hp.ne_zero⟩
  have hsub : ZMod.castHom (dvd_pow_self p (by norm_num : 6 ≠ 0)) (ZMod p) (x - 1) = 0 := by
    rw [map_sub, map_one, hx, sub_self]
  set v : ℕ := (x - 1).val with hvdef
  have hv_cast : ((v : ℕ) : ZMod (p ^ 6)) = x - 1 := ZMod.natCast_zmod_val (x - 1)
  have hvp : ((v : ℕ) : ZMod p) = 0 := by
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 6 ≠ 0)) (ZMod p)) hv_cast
    simpa [hsub] using h1
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff v p).1 hvp
  have ha : x - 1 = (p : ZMod (p ^ 6)) * (c : ZMod (p ^ 6)) := by
    rw [← hv_cast, hc]
    push_cast
    rfl
  have hp6_zero : ((p : ZMod (p ^ 6)) ^ 6) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ 6) (p ^ 6)).2 dvd_rfl
  have ha6 : (x - 1) ^ 6 = 0 := by
    rw [ha]
    linear_combination (c : ZMod (p ^ 6)) ^ 6 * hp6_zero
  have hx1 : x = 1 + (x - 1) := by ring
  obtain ⟨t2, ht2⟩ := hp.dvd_choose_self (by norm_num : 2 ≠ 0) (by omega)
  obtain ⟨t3, ht3⟩ := hp.dvd_choose_self (by norm_num : 3 ≠ 0) (by omega)
  obtain ⟨t4, ht4⟩ := hp.dvd_choose_self (by norm_num : 4 ≠ 0) (by omega)
  obtain ⟨t5, ht5⟩ := hp.dvd_choose_self (by norm_num : 5 ≠ 0) (by omega)
  set d : ZMod (p ^ 6) :=
    (c : ZMod (p ^ 6)) +
    (p : ZMod (p ^ 6)) * (t2 : ZMod (p ^ 6)) * (c : ZMod (p ^ 6)) ^ 2 +
    (p : ZMod (p ^ 6)) ^ 2 * (t3 : ZMod (p ^ 6)) * (c : ZMod (p ^ 6)) ^ 3 +
    (p : ZMod (p ^ 6)) ^ 3 * (t4 : ZMod (p ^ 6)) * (c : ZMod (p ^ 6)) ^ 4
  have hxp : x ^ p = 1 + (p : ZMod (p ^ 6)) ^ 2 * d := by
    rw [hx1, one_add_pow_of_sixth_zero ha6 p, ht2, ht3, ht4, ht5, ha]
    push_cast
    dsimp only [d]
    linear_combination (t5 : ZMod (p ^ 6)) * (c : ZMod (p ^ 6)) ^ 5 * hp6_zero
  have hb3 : ((p : ZMod (p ^ 6)) ^ 2 * d) ^ 3 = 0 := by
    linear_combination d ^ 3 * hp6_zero
  set d' : ZMod (p ^ 6) := d + (p : ZMod (p ^ 6)) ^ 2 * (t2 : ZMod (p ^ 6)) * d ^ 2
  have hxp2 : x ^ (p ^ 2) = 1 + (p : ZMod (p ^ 6)) ^ 3 * d' := by
    rw [sq, pow_mul, hxp, one_add_pow_of_cube_zero hb3 p, ht2]
    push_cast
    dsimp only [d']
    ring
  have hc2 : ((p : ZMod (p ^ 6)) ^ 3 * d') ^ 2 = 0 := by
    linear_combination d' ^ 2 * hp6_zero
  have hxp3 : x ^ (p ^ 3) = 1 + (p : ZMod (p ^ 6)) ^ 4 * d' := by
    rw [show p ^ 3 = p ^ 2 * p by ring, pow_mul, hxp2, one_add_pow_of_sq_zero hc2 p]
    ring
  have hd2 : ((p : ZMod (p ^ 6)) ^ 4 * d') ^ 2 = 0 := by
    linear_combination (p : ZMod (p ^ 6)) ^ 2 * d' ^ 2 * hp6_zero
  have hxp4 : x ^ (p ^ 4) = 1 + (p : ZMod (p ^ 6)) ^ 5 * d' := by
    rw [show p ^ 4 = p ^ 3 * p by ring, pow_mul, hxp3, one_add_pow_of_sq_zero hd2 p]
    ring
  have he2 : ((p : ZMod (p ^ 6)) ^ 5 * d') ^ 2 = 0 := by
    linear_combination (p : ZMod (p ^ 6)) ^ 4 * d' ^ 2 * hp6_zero
  rw [show p ^ 5 = p ^ 4 * p by ring, pow_mul, hxp4, one_add_pow_of_sq_zero he2 p]
  linear_combination d' * hp6_zero

/-- If `p % 8 = 3` and `(p * u) % 16 ∈ {2, 6}`, then `u % 16 ∈ {2, 6}`. -/
private theorem cofactor_mod_sixteen_div {p u : ℕ} (hp8 : p % 8 = 3)
    (hpu : (p * u) % 16 = 2 ∨ (p * u) % 16 = 6) : u % 16 = 2 ∨ u % 16 = 6 := by
  have hmul : (p * u) % 16 = (p % 16 * (u % 16)) % 16 := Nat.mul_mod p u 16
  have hp16 : p % 16 = 3 ∨ p % 16 = 11 := by omega
  rcases hp16 with hp3 | hp11
  · rw [hp3] at hmul; omega
  · rw [hp11] at hmul; omega

/-- If `n = p ^ e * u` divides `2 ^ n + 2` and `q ∣ n` is an odd prime with
`orderOf (2 : ZMod q) % 4 = 2`, then `u` is an `e`-th power in `ZMod (orderOf (2 : ZMod q) / 2)`. -/
private theorem pow_residue_of_dvd {e p u q : ℕ} (he : 1 ≤ e) (hp : p.Prime) (hupos : 0 < u)
    (hdvd : p ^ e * u ∣ 2 ^ (p ^ e * u) + 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqn : q ∣ p ^ e * u) (hord4 : orderOf (2 : ZMod q) % 4 = 2) :
    ∃ x : ZMod (orderOf (2 : ZMod q) / 2),
      x ^ e = (u : ZMod (orderOf (2 : ZMod q) / 2)) := by
  have := Fact.mk hq
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h2
    have hdv := (ZMod.natCast_eq_zero_iff 2 q).1 h2'
    have := Nat.le_of_dvd (by norm_num) hdv
    have := hq.two_le
    omega
  have h1le : 1 ≤ p ^ e * u := by
    have hp1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
    nlinarith
  have h1 : (2 : ZMod q) ^ (p ^ e * u - 1) = -1 := by
    have hM : q ∣ 2 ^ ((p ^ e * u - 1) + 1) + 2 := by
      rw [Nat.sub_add_cancel h1le]
      exact hqn.trans hdvd
    exact OMA.R_mo_326123_R1.two_pow_eq_neg_one hM (Ne.isUnit h2ne)
  have hd_2n : orderOf (2 : ZMod q) ∣ 2 * (p ^ e * u - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, h1]
    norm_num
  set kq := orderOf (2 : ZMod q) / 2 with hkqdef
  have hkq_dvd : kq ∣ p ^ e * u - 1 := by
    have h2 : 2 * kq ∣ 2 * (p ^ e * u - 1) := by
      rw [show 2 * kq = orderOf (2 : ZMod q) by omega]
      exact hd_2n
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
  have h0 : ((p ^ e * u - 1 : ℕ) : ZMod kq) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hkq_dvd
  rw [Nat.cast_sub h1le] at h0
  push_cast at h0
  have hpu1 : (p : ZMod kq) ^ e * (u : ZMod kq) = 1 := sub_eq_zero.1 h0
  refine ⟨(p : ZMod kq) ^ (e - 1) * (u : ZMod kq), ?_⟩
  calc ((p : ZMod kq) ^ (e - 1) * (u : ZMod kq)) ^ e
      = (p : ZMod kq) ^ ((e - 1) * e) * (u : ZMod kq) ^ e := by rw [mul_pow, ← pow_mul]
    _ = (p : ZMod kq) ^ (e * (e - 1)) * (u : ZMod kq) ^ ((e - 1) + 1) := by
        rw [mul_comm (e - 1) e, Nat.sub_add_cancel he]
    _ = ((p : ZMod kq) ^ e) ^ (e - 1) * ((u : ZMod kq) ^ (e - 1) * (u : ZMod kq)) := by
        rw [pow_mul, pow_succ]
    _ = ((p : ZMod kq) ^ e * (u : ZMod kq)) ^ (e - 1) * (u : ZMod kq) := by
        rw [mul_pow]; ring
    _ = (u : ZMod kq) := by rw [hpu1, one_pow, one_mul]

/-- Sextic super-Wieferich lifting when `n = p ^ 6 * u` divides `2 ^ n + 2`. -/
private theorem sextic_wieferich_of_dvd {u p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hp8 : p % 8 = 3)
    (hu4 : u % 4 = 2) (hdvd : p ^ 6 * u ∣ 2 ^ (p ^ 6 * u) + 2)
    (hord4 : orderOf (2 : ZMod p) % 4 = 2) :
    p ^ 6 ∣ 2 ^ ((p - 1) / 2) + 1 ∧
      p ^ 6 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 ∧
      p ^ 6 ∣ 2 ^ (u - 1) + 1 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hcop2 : Nat.Coprime 2 (p ^ 6) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  set u₆ : (ZMod (p ^ 6))ˣ := ZMod.unitOfCoprime 2 hcop2 with hu₆def
  have hu₆ : ((u₆ : ZMod (p ^ 6))) = 2 := by
    rw [hu₆def, ZMod.coe_unitOfCoprime]
    norm_num
  have hpos : 1 ≤ p ^ 6 * u := by
    have : 1 ≤ p ^ 6 := Nat.one_le_pow 6 p hp.pos
    have : 2 ≤ u := by omega
    nlinarith
  have hM : p ^ 6 ∣ 2 ^ ((p ^ 6 * u - 1) + 1) + 2 := by
    rw [Nat.sub_add_cancel hpos]
    exact (dvd_mul_right (p ^ 6) u).trans hdvd
  have h2nu : (2 : ZMod (p ^ 6)) ^ (p ^ 6 * u - 1) = -1 :=
    OMA.R_mo_326123_R1.two_pow_eq_neg_one hM (hu₆ ▸ u₆.isUnit)
  have hu₆_nu : u₆ ^ (p ^ 6 * u - 1) = -1 := by
    ext
    rw [Units.val_pow_eq_pow_val, hu₆, h2nu, Units.val_neg, Units.val_one]
  set d₆ := orderOf u₆ with hd₆def
  have hd₆_2nu : d₆ ∣ 2 * (p ^ 6 * u - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₆_nu, neg_one_sq]
  have hd₆_phi : d₆ ∣ p ^ 5 * (p - 1) := by
    have h := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u₆)
    simpa [Nat.totient_prime_pow hp (by norm_num : 0 < 6)] using h
  have hnotp : ¬ p ∣ 2 * (p ^ 6 * u - 1) := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h2 | hnu
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
    · have hpn : p ∣ (p ^ 6 * u - 1) + 1 := by
        rw [Nat.sub_add_cancel hpos]
        exact (dvd_pow_self p (by norm_num : 6 ≠ 0)).trans (dvd_mul_right (p ^ 6) u)
      have hp1 : p ∣ 1 := (Nat.dvd_add_right hnu).1 hpn
      exact hp.one_lt.ne' (Nat.dvd_one.1 hp1)
  have hcop_d₆_p : Nat.Coprime d₆ p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hp).2
    intro h
    exact hnotp (h.trans hd₆_2nu)
  have hd₆_pm1 : d₆ ∣ p - 1 := (hcop_d₆_p.pow_right 5).dvd_of_dvd_mul_left hd₆_phi
  have hu₆_pm1 : u₆ ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.1 hd₆_pm1
  have hexp :
      p ^ 6 * u - 1 = (p - 1) * ((p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * u) + (u - 1) := by
    zify [hpos, show 1 ≤ p by omega, show 1 ≤ u by omega]
    ring
  have hu₆_u : u₆ ^ (u - 1) = -1 := by
    rw [hexp, pow_add, pow_mul, hu₆_pm1, one_pow, one_mul] at hu₆_nu
    exact hu₆_nu
  set d := orderOf (2 : ZMod p) with hddef
  set k := d / 2 with hkdef
  have hd2k : d = 2 * k := by omega
  have hkodd : Odd k := Nat.odd_iff.2 (by omega)
  have hd_dvd_d₆ : d ∣ d₆ := by
    apply orderOf_dvd_of_pow_eq_one
    have h1 : ((u₆ ^ d₆ : (ZMod (p ^ 6))ˣ) : ZMod (p ^ 6)) = 1 := by
      rw [hd₆def, pow_orderOf_eq_one, Units.val_one]
    rw [Units.val_pow_eq_pow_val, hu₆] at h1
    have h2 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 6 ≠ 0)) (ZMod p)) h1
    rw [map_pow, map_ofNat, map_one] at h2
    exact h2
  have hd₆_dvd_dp5 : d₆ ∣ d * p ^ 5 := by
    apply orderOf_dvd_of_pow_eq_one
    ext
    rw [Units.val_pow_eq_pow_val, hu₆, Units.val_one, pow_mul]
    apply pow_p_fifth_eq_one_mod_sixth hp hp7
    rw [map_pow, map_ofNat, hddef, pow_orderOf_eq_one]
  have hd₆_dvd_d : d₆ ∣ d := (hcop_d₆_p.pow_right 5).dvd_of_dvd_mul_right hd₆_dvd_dp5
  have hd₆_eq_d : d₆ = d := Nat.dvd_antisymm hd₆_dvd_d hd_dvd_d₆
  have hd₆_2u : d₆ ∣ 2 * (u - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₆_u, neg_one_sq]
  have hk_u : k ∣ u - 1 := by
    rw [hd₆_eq_d, hd2k] at hd₆_2u
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd₆_2u
  obtain ⟨w, hw⟩ := hk_u
  have hwodd : Odd w := by
    have hkw : (k * w) % 2 = 1 := by rw [← hw]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hkw
    exact Nat.odd_iff.2 hkw
  have hu₆_k : u₆ ^ k = -1 := by
    have hx2 : (u₆ ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hd2k, ← hd₆_eq_d, hd₆def, pow_orderOf_eq_one]
    obtain ⟨m, hm⟩ := hwodd
    have hcalc : u₆ ^ (u - 1) = u₆ ^ k := by
      rw [hw, pow_mul, hm, pow_add, pow_mul, hx2, one_pow, one_mul, pow_one]
    rw [← hcalc, hu₆_u]
  have hk_pm1 : k ∣ (p - 1) / 2 := by
    have h1 : 2 * k ∣ 2 * ((p - 1) / 2) := by
      rw [← hd2k, ← hd₆_eq_d, show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact hd₆_pm1
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
  obtain ⟨v, hv⟩ := hk_pm1
  have hvodd : Odd v := by
    have hkv : (k * v) % 2 = 1 := by rw [← hv]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hkv
    exact Nat.odd_iff.2 hkv
  have hu₆_half : u₆ ^ ((p - 1) / 2) = -1 := by
    rw [hv, pow_mul, hu₆_k, hvodd.neg_one_pow]
  have to_dvd : ∀ e : ℕ, u₆ ^ e = -1 → p ^ 6 ∣ 2 ^ e + 1 := by
    intro e he
    have h2e : (2 : ZMod (p ^ 6)) ^ e = -1 := by
      have := congrArg (fun z : (ZMod (p ^ 6))ˣ => (z : ZMod (p ^ 6))) he
      simpa [Units.val_pow_eq_pow_val, hu₆] using this
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h2e]
    ring
  exact ⟨to_dvd _ hu₆_half, to_dvd _ hu₆_k, to_dvd _ hu₆_u⟩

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

/-- No prime `p` divides `Q` to the `5`-th power when `Q` is prime. -/
private theorem not_fifth_dvd_prime {p Q : ℕ} (hp : p.Prime) (hQ : Q.Prime) : ¬ p ^ 5 ∣ Q := by
  intro hdvd
  have hpQ : p ∣ Q := (dvd_pow_self p (by norm_num : 5 ≠ 0)).trans hdvd
  have hpeq : p = Q := (Nat.prime_dvd_prime_iff_eq hp hQ).1 hpQ
  subst hpeq
  have hle : p ^ 5 ≤ p := Nat.le_of_dvd hp.pos hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hgt : p < p ^ 5 := by
    calc p = p * 1 := (mul_one p).symm
      _ < p * (p ^ 4) := Nat.mul_lt_mul_of_pos_left (by nlinarith [Nat.pow_le_pow_left hp2 4]) hp.pos
      _ = p ^ 5 := by ring
  omega

/-- Unconditional improvement of the quintic cofactor bound from `258 ≤ t` to `354 ≤ t`
once `1600000 ≤ p` and `105 ≤ orderOf (2 : ZMod p) / 2`. -/
private theorem quintic_cofactor_ge_354 {t p : ℕ} (hp : p.Prime) (hp16 : 1600000 ≤ p)
    (ht16 : t % 16 = 2 ∨ t % 16 = 6) (ht258 : 258 ≤ t)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hk105 : 105 ≤ orderOf (2 : ZMod p) / 2)
    (hk_t : orderOf (2 : ZMod p) / 2 ∣ t - 1)
    (hpk5 : p ^ 5 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hdvd : p ^ 5 * t ∣ 2 ^ (p ^ 5 * t) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 5 * t →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 5 * t) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 5 = (t : ZMod (orderOf (2 : ZMod q) / 2))) :
    354 ≤ t := by
  have hpos : 0 < p ^ 5 * t := by
    have : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
    nlinarith
  have hlo : 1600000 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp16 5
  have hcop_lt : ∀ q : ℕ, 1 ≤ q → q < 1600000 → Nat.Coprime p q := by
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
  have hnot13 : ¬ 13 ∣ t := fun h => by
    have h8 := (hfac 13 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot9 : ¬ 9 ∣ t := fun h => by
    have h3sq : 3 ^ 2 ∣ p ^ 5 * t := dvd_mul_of_dvd_right (by simpa using h) _
    have hw3 := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) h3sq
    norm_num at hw3
  have hnot137 : ¬ 137 ∣ t := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 137) (b := 17) (by decide +kernel) (by decide +kernel)
      (hfac 137 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne258 : t ≠ 258 := by
    intro h258; subst h258
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hk257 : k = 257 := by
      obtain ⟨c, hc⟩ := hk_t
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk257] at hpk5
    have hfac257 :
        2 ^ 257 + 1 =
          3 * ((37239639534523 * 518144156602508243009) *
            4000659204579114753312310878847043394855313) := by
      decide +kernel
    rw [hfac257] at hpk5
    have hcop3 : Nat.Coprime (p ^ 5) 3 := (hcop_lt 3 (by norm_num) (by norm_num)).pow_left 5
    have hdvd1 := hcop3.dvd_of_dvd_mul_left hpk5
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hAB | hQ
    · rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hAB with hA | hB
      · have hle := Nat.le_of_dvd (by norm_num) hA; norm_num at hlo; omega
      · have hle := Nat.le_of_dvd (by norm_num) hB; norm_num at hlo; omega
    · exact not_fifth_dvd_prime hp prime_Q43 hQ
  have hne262 : t ≠ 262 := by
    intro h262; subst h262
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk261 : k = 261 := by
      obtain ⟨c, hc⟩ := hk_t
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk261] at hpk5 hord_eq
    have hfac261 :
        2 ^ 261 + 1 =
          ((2 ^ 87 + 1) * (3 * 19 * 523)) *
          (6929826139 * (33563856450515702761 * 3453412901832690553)) := by
      decide +kernel
    rw [hfac261] at hpk5
    have hcop87 : Nat.Coprime p (2 ^ 87 + 1) :=
      coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (3 * 19 * 523) :=
      ((hcop_lt 3 (by norm_num) (by norm_num)).mul_right
        (hcop_lt 19 (by norm_num) (by norm_num))).mul_right
        (hcop_lt 523 (by norm_num) (by norm_num))
    have hcop_pre : Nat.Coprime (p ^ 5) ((2 ^ 87 + 1) * (3 * 19 * 523)) :=
      (hcop87.mul_right hcop_sm).pow_left 5
    have hdvd1 := hcop_pre.dvd_of_dvd_mul_left hpk5
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hA | hBC
    · have hle := Nat.le_of_dvd (by norm_num) hA; norm_num at hlo; omega
    · rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hBC with hB | hC
      · have hle := Nat.le_of_dvd (by norm_num) hB; norm_num at hlo; omega
      · have hle := Nat.le_of_dvd (by norm_num) hC; norm_num at hlo; omega
  have hne278 : t ≠ 278 := by
    intro h278; subst h278
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hk277 : k = 277 := by
      obtain ⟨c, hc⟩ := hk_t
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk277] at hpk5
    have hfac277 :
        2 ^ 277 + 1 =
          3 * (25792643401363 *
            3138280009399679017344631051542622769205877134953845128202334345822857) := by
      decide +kernel
    rw [hfac277] at hpk5
    have hcop3 : Nat.Coprime (p ^ 5) 3 := (hcop_lt 3 (by norm_num) (by norm_num)).pow_left 5
    have hdvd1 := hcop3.dvd_of_dvd_mul_left hpk5
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hA | hQ
    · have hle := Nat.le_of_dvd (by norm_num) hA; norm_num at hlo; omega
    · exact not_fifth_dvd_prime hp prime_Q70 hQ
  have hne326 : t ≠ 326 := by
    intro h326; subst h326
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk325 : k = 325 := by
      obtain ⟨c, hc⟩ := hk_t
      have hc_le : c ≤ 3 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk325] at hpk5 hord_eq
    have hfac325 :
        2 ^ 325 + 1 =
          ((2 ^ 65 + 1) * (251 * 4051 * 3251)) *
          ((5840251 * (7812610577851 * 9860942209386451)) *
            1245660907214169781926561543788801) := by
      decide +kernel
    rw [hfac325] at hpk5
    have hcop65 : Nat.Coprime p (2 ^ 65 + 1) :=
      coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (251 * 4051 * 3251) :=
      ((hcop_lt 251 (by norm_num) (by norm_num)).mul_right
        (hcop_lt 4051 (by norm_num) (by norm_num))).mul_right
        (hcop_lt 3251 (by norm_num) (by norm_num))
    have hcop_pre : Nat.Coprime (p ^ 5) ((2 ^ 65 + 1) * (251 * 4051 * 3251)) :=
      (hcop65.mul_right hcop_sm).pow_left 5
    have hdvd1 := hcop_pre.dvd_of_dvd_mul_left hpk5
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hABC | hQ
    · rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hABC with hA | hBC
      · have hle := Nat.le_of_dvd (by norm_num) hA; norm_num at hlo; omega
      · rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hBC with hB | hC
        · have hle := Nat.le_of_dvd (by norm_num) hB; norm_num at hlo; omega
        · have hle := Nat.le_of_dvd (by norm_num) hC; norm_num at hlo; omega
    · exact not_fifth_dvd_prime hp prime_Q34 hQ
  by_contra hlt
  have hcases :
      t = 258 ∨ t = 262 ∨ t = 274 ∨ t = 278 ∨ t = 290 ∨ t = 294 ∨
      t = 306 ∨ t = 310 ∨ t = 322 ∨ t = 326 ∨ t = 338 ∨ t = 342 := by
    clear hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot137 hne258 hne262 hne278 hne326
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/-- Unconditional improvement of the sextic cofactor bound from `126 ≤ u` to `354 ≤ u`
once `1600000 ≤ p` and `125 ≤ orderOf (2 : ZMod p) / 2`. -/
private theorem sextic_cofactor_ge_354 {u p : ℕ} (hp : p.Prime) (hp16 : 1600000 ≤ p)
    (hu16 : u % 16 = 2 ∨ u % 16 = 6) (hu126 : 126 ≤ u)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hk125 : 125 ≤ orderOf (2 : ZMod p) / 2)
    (hk_u : orderOf (2 : ZMod p) / 2 ∣ u - 1)
    (hpk6 : p ^ 6 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hdvd : p ^ 6 * u ∣ 2 ^ (p ^ 6 * u) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 6 * u →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 6 * u) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 6 = (u : ZMod (orderOf (2 : ZMod q) / 2))) :
    354 ≤ u := by
  have hpos : 0 < p ^ 6 * u := by
    have : 1 ≤ p ^ 6 := Nat.one_le_pow 6 p hp.pos
    nlinarith
  have hnot5 : ¬ 5 ∣ u := fun h => by
    have h8 := (hfac 5 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot7 : ¬ 7 ∣ u := fun h => by
    have h8 := (hfac 7 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot13 : ¬ 13 ∣ u := fun h => by
    have h8 := (hfac 13 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot9 : ¬ 9 ∣ u := fun h => by
    have h3sq : 3 ^ 2 ∣ p ^ 6 * u := dvd_mul_of_dvd_right (by simpa using h) _
    have hw3 := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) h3sq
    norm_num at hw3
  have hnot121 : ¬ 121 ∣ u := fun h => by
    have h11sq : 11 ^ 2 ∣ p ^ 6 * u := dvd_mul_of_dvd_right (by simpa using h) _
    have hw11 := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) h11sq
    norm_num at hw11
  have hnot41 : ¬ 41 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 41) (b := 5) (by decide +kernel) (by decide +kernel)
      (hfac 41 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot73 : ¬ 73 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 73) (a := 9) (by norm_num) (by decide +kernel)
      (hfac 73 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot89 : ¬ 89 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 89) (a := 11) (by norm_num) (by decide +kernel)
      (hfac 89 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot97 : ¬ 97 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 97) (b := 12) (by decide +kernel) (by decide +kernel)
      (hfac 97 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot113 : ¬ 113 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 113) (b := 7) (by decide +kernel) (by decide +kernel)
      (hfac 113 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot137 : ¬ 137 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 137) (b := 17) (by decide +kernel) (by decide +kernel)
      (hfac 137 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne134 : u ≠ 134 := by
    intro h134; subst h134
    have hinfo := hfac 67 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 67) / 2 :=
      prime_dvd_half_order (q := 67) (ℓ := 3) (a := 1) (b := 11)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne166 : u ≠ 166 := by
    intro h166; subst h166
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk165 : k = 165 := by
      obtain ⟨c, hc⟩ := hk_u
      have hc1 : c = 1 := by nlinarith
      rw [hc1, mul_one] at hc
      exact hc.symm
    rw [hk165] at hpk6 hord_eq
    have hfac165 : 2 ^ 165 + 1 = (2 ^ 55 + 1) * (2 ^ 110 - 2 ^ 55 + 1) := by norm_num
    rw [hfac165] at hpk6
    have hcop55 : Nat.Coprime (p ^ 6) (2 ^ 55 + 1) :=
      (coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)).pow_left 6
    have hdvd_rem : p ^ 6 ∣ 2 ^ 110 - 2 ^ 55 + 1 := hcop55.dvd_of_dvd_mul_left hpk6
    have hle := Nat.le_of_dvd (by norm_num) hdvd_rem
    have hlo : 1600000 ^ 6 ≤ p ^ 6 := Nat.pow_le_pow_left hp16 6
    norm_num at hlo hle
    omega
  have hne214 : u ≠ 214 := by
    intro h214; subst h214
    have hinfo := hfac 107 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h53 : 53 ∣ orderOf (2 : ZMod 107) / 2 :=
      prime_dvd_half_order (q := 107) (ℓ := 53) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h53 (by decide +kernel) hinfo.2.2.2
  have hne258 : u ≠ 258 := by
    intro h258; subst h258
    have hinfo := hfac 43 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h7 : 7 ∣ orderOf (2 : ZMod 43) / 2 :=
      prime_dvd_half_order (q := 43) (ℓ := 7) (a := 1) (b := 3)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h7 (by decide +kernel) hinfo.2.2.2
  have hne262 : u ≠ 262 := by
    intro h262; subst h262
    have hinfo := hfac 131 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 131) / 2 :=
      prime_dvd_half_order (q := 131) (ℓ := 5) (a := 1) (b := 13)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h5 (by decide +kernel) hinfo.2.2.2
  have hne278 : u ≠ 278 := by
    intro h278; subst h278
    have hinfo := hfac 139 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 139) / 2 :=
      prime_dvd_half_order (q := 139) (ℓ := 3) (a := 1) (b := 23)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne326 : u ≠ 326 := by
    intro h326; subst h326
    have hinfo := hfac 163 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 163) / 2 :=
      prime_dvd_half_order (q := 163) (ℓ := 3) (a := 4) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  by_contra hlt
  have hcases :
      u = 130 ∨ u = 134 ∨ u = 146 ∨ u = 150 ∨ u = 162 ∨ u = 166 ∨
      u = 178 ∨ u = 182 ∨ u = 194 ∨ u = 198 ∨ u = 210 ∨ u = 214 ∨
      u = 226 ∨ u = 230 ∨ u = 242 ∨ u = 246 ∨ u = 258 ∨ u = 262 ∨
      u = 274 ∨ u = 278 ∨ u = 290 ∨ u = 294 ∨ u = 306 ∨ u = 310 ∨
      u = 322 ∨ u = 326 ∨ u = 338 ∨ u = 342 := by
    clear hpos hnot5 hnot7 hnot13 hnot9 hnot121 hnot41 hnot73 hnot89 hnot97 hnot113 hnot137
      hne134 hne166 hne214 hne258 hne262 hne278 hne326
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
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

/-- No prime `p` with `1000000 ≤ p < 1600000` and `p % 8 = 3` satisfies
`p ^ 5 ∣ 2 ^ ((p - 1) / 2) + 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 1000000 ≤ p → p < 1600000 → p % 8 = 3 →
    ¬ p ^ 5 ∣ 2 ^ ((p - 1) / 2) + 1

/-- Sextic super-Wieferich branch (`p ^ 6 ∣ n`, writing `n = p ^ 6 * u`) with `1600000 ≤ p`,
`p % 8 = 3`, `p ^ 6 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 6 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`,
`p ^ 6 ∣ 2 ^ (u - 1) + 1`, `u % 16 ∈ {2, 6}`, `354 ≤ u`, `125 ≤ orderOf (2 : ZMod p) / 2`,
`orderOf (2 : ZMod p) / 2 ∣ u - 1`, and coprimality + sextic-residue constraints at every odd
prime divisor `q ∣ p ^ 6 * u`. -/
def H2 : Prop :=
  ∀ u p : ℕ, p.Prime → 1600000 ≤ p → p % 8 = 3 →
    p ^ 6 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 6 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 6 ∣ 2 ^ (u - 1) + 1 →
    (u % 16 = 2 ∨ u % 16 = 6) → 354 ≤ u →
    125 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ u - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 6 * u →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 6 * u) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 6 = (u : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 6 * u ∣ 2 ^ (p ^ 6 * u) + 2)

/-- Exact-quintic super-Wieferich branch (`p ^ 5 ∥ n`, writing `n = p ^ 5 * t` with
`Nat.Coprime p t`) with `1600000 ≤ p`, `p % 8 = 3`, `p ^ 5 ∣ 2 ^ ((p - 1) / 2) + 1`,
`p ^ 5 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`, `p ^ 5 ∣ 2 ^ (t - 1) + 1`, `t % 16 ∈ {2, 6}`,
`354 ≤ t`, `105 ≤ orderOf (2 : ZMod p) / 2`, `orderOf (2 : ZMod p) / 2 ∣ t - 1`, and coprimality +
quintic-residue constraints at every odd prime divisor `q ∣ p ^ 5 * t`. -/
def H3 : Prop :=
  ∀ t p : ℕ, p.Prime → 1600000 ≤ p → p % 8 = 3 → Nat.Coprime p t →
    p ^ 5 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 5 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 5 ∣ 2 ^ (t - 1) + 1 →
    (t % 16 = 2 ∨ t % 16 = 6) → 354 ≤ t →
    105 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ t - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 5 * t →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 5 * t) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 5 = (t : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 5 * t ∣ 2 ^ (p ^ 5 * t) + 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 t p hp hp1M hp8 hw5 hpk5 hpt5 ht16 ht258 hk101 hk_t hfac hdvd
  have hp16 : 1600000 ≤ p := by
    by_contra hlt
    exact h1 p hp hp1M (by omega) hp8 hw5
  have hp_dvd_n : p ∣ p ^ 5 * t :=
    (dvd_pow_self p (by norm_num : 5 ≠ 0)).trans (dvd_mul_right _ _)
  have hp_ord4 : orderOf (2 : ZMod p) % 4 = 2 := (hfac p hp (by omega) hp_dvd_n).2.1
  set k := orderOf (2 : ZMod p) / 2 with hkdef
  have hkodd : k % 2 = 1 := by omega
  have hk_pm1 : k ∣ p - 1 := by
    have h2p : (2 : ZMod p) ^ (p - 1) = 1 := two_pow_pred_eq_one hp (by omega)
    have hd : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one h2p
    have h2k : 2 * k = orderOf (2 : ZMod p) := by omega
    exact (dvd_mul_left k 2).trans (h2k ▸ hd)
  have hk105 : 105 ≤ k := by
    by_contra hlt
    have hk103 : k ≤ 103 := by omega
    have hle : p ^ 5 ≤ 2 ^ k + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpk5
    have hpow : 2 ^ k ≤ 2 ^ 103 := Nat.pow_le_pow_right (by norm_num) hk103
    have hlo : 1600000 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp16 5
    norm_num at hpow hlo
    omega
  by_cases hpt_dvd : p ∣ t
  · obtain ⟨u, rfl⟩ := hpt_dvd
    have hneq6 : p ^ 5 * (p * u) = p ^ 6 * u := by ring
    rw [hneq6] at hfac hdvd
    have hu16 : u % 16 = 2 ∨ u % 16 = 6 := cofactor_mod_sixteen_div hp8 ht16
    have hupos : 0 < u := by omega
    have hu4 : u % 4 = 2 := by omega
    obtain ⟨hw6, hpk6, hpu6⟩ := sextic_wieferich_of_dvd hp (by omega) hp8 hu4 hdvd hp_ord4
    have hk_u : k ∣ u - 1 := by
      have hpu : p * u - 1 = (p - 1) * u + (u - 1) := by
        have : 1 ≤ p * u := by nlinarith
        zify [this, show 1 ≤ p by omega, show 1 ≤ u by omega]
        ring
      rw [hpu] at hk_t
      exact (Nat.dvd_add_right (hk_pm1.mul_right u)).1 hk_t
    have hk125 : 125 ≤ k := by
      by_contra hlt
      have hk123 : k ≤ 123 := by omega
      have hle : p ^ 6 ≤ 2 ^ k + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpk6
      have hpow : 2 ^ k ≤ 2 ^ 123 := Nat.pow_le_pow_right (by norm_num) hk123
      have hlo : 1600000 ^ 6 ≤ p ^ 6 := Nat.pow_le_pow_left hp16 6
      norm_num at hpow hlo
      omega
    have hu126 : 126 ≤ u := by
      have hu1pos : 0 < u - 1 := by omega
      have hle : k ≤ u - 1 := Nat.le_of_dvd hu1pos hk_u
      omega
    have hfac_sext : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 6 * u →
        (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
        Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 6 * u) ∧
        ∃ x : ZMod (orderOf (2 : ZMod q) / 2),
          x ^ 6 = (u : ZMod (orderOf (2 : ZMod q) / 2)) := by
      intro q hq hq2 hqn
      obtain ⟨hq8, hqord, hqcop, _⟩ := hfac q hq hq2 hqn
      exact ⟨hq8, hqord, hqcop, pow_residue_of_dvd (by norm_num) hp hupos hdvd hq hq2 hqn hqord⟩
    have hu354 : 354 ≤ u :=
      sextic_cofactor_ge_354 hp hp16 hu16 hu126 hp_ord4 hk125 hk_u hpk6 hdvd hfac_sext
    exact h2 u p hp hp16 hp8 hw6 hpk6 hpu6 hu16 hu354 hk125 hk_u hfac_sext hdvd
  · have hcop_pt : Nat.Coprime p t := (Nat.Prime.coprime_iff_not_dvd hp).2 hpt_dvd
    have ht354 : 354 ≤ t :=
      quintic_cofactor_ge_354 hp hp16 ht16 ht258 hp_ord4 hk105 hk_t hpk5 hdvd hfac
    exact h3 t p hp hp16 hp8 hcop_pt hw5 hpk5 hpt5 ht16 ht354 hk105 hk_t hfac hdvd

end OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
