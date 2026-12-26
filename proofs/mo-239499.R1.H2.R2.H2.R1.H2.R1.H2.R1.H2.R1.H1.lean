import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Factor data from FactorDB. Lean checks each product, prime, and pair exclusion.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e == 0 then 1 % m
    else
      let half := powModFuel fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * (b % m)) % m else sq

private theorem powModFuel_eq (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel b e m = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    by_cases h0 : e = 0
    · subst h0
      simp
    · have hbeq : (e == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (e / 2) hlt]
      by_cases hodd : e % 2 = 1
      · have hmod1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hmod1, ↓reduceIte]
        have he : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [he, pow_add, pow_add, pow_one]
        simp only [Nat.mul_mod, Nat.mod_mod]
      · have hmod0 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hmod0, Bool.false_eq_true, ↓reduceIte]
        have he : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [he, pow_add]
        simp only [Nat.mul_mod, Nat.mod_mod]

private def powListProd (L : List (ℕ × ℕ)) : ℕ :=
  (L.map (fun x => x.1 ^ x.2)).prod

private theorem prime_mem_powList {q : ℕ} (hq : q.Prime) (L : List (ℕ × ℕ))
    (hL : ∀ x ∈ L, x.1.Prime) (hd : q ∣ powListProd L) : ∃ x ∈ L, q = x.1 := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h
      have hx : x.1.Prime := hL x (by simp)
      exact ⟨x, by simp, (Nat.prime_dvd_prime_iff_eq hq hx).mp hqx⟩
    · obtain ⟨y, hy, hqy⟩ := ih (fun z hz => hL z (by simp [hz])) h
      exact ⟨y, by simp [hy], hqy⟩

private theorem coprime_powList_of_forall {L : List (ℕ × ℕ)} {t : ℕ}
    (h : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t) :
    Nat.Coprime (powListProd L) t := by
  induction L with
  | nil => simp [powListProd]
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    exact ((hx.1.coprime_iff_not_dvd.mpr hx.2).pow_left x.2).mul_left hxs

private theorem zmod_cast_mod_of_dvd {p N x : ℕ} (hpN : p ∣ N) :
    ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  have hdiv : x = N * (x / N) + x % N := (Nat.div_add_mod x N).symm
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  conv_rhs => rw [hdiv]
  push_cast
  rw [hN0, zero_mul, zero_add]

private theorem pocklington_prime (fuel N a R : ℕ) (L : List (ℕ × ℕ))
    (hN2 : 2 ≤ N)
    (hfuel : N - 1 < 2 ^ fuel)
    (hF : powListProd L * R = N - 1)
    (hsq : N < powListProd L ^ 2)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hferm : powModFuel fuel a (N - 1) N = 1)
    (hgcd : L.all (fun x => Nat.gcd (powModFuel fuel a ((N - 1) / x.1) N - 1) N == 1) = true) :
    N.Prime := by
  set F := powListProd L
  by_contra hnotprime
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  let _ : Fact p.Prime := ⟨hp⟩
  have hferm' : a ^ (N - 1) % N = 1 := by
    rw [← powModFuel_eq fuel a (N - 1) N hfuel]; exact hferm
  have haN : (a : ZMod p) ^ (N - 1) = 1 := by
    have h1 := zmod_cast_mod_of_dvd (x := a ^ (N - 1)) hpN
    rw [hferm'] at h1
    push_cast at h1
    exact h1.symm
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : N - 1 ≠ 0)] at haN
    exact zero_ne_one haN
  let d := orderOf (a : ZMod p)
  have hdN : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one haN
  have hdp : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  obtain ⟨t, ht⟩ := hdN
  have hnotdvd : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t := by
    intro x hx
    refine ⟨hL x hx, ?_⟩
    intro hxt
    obtain ⟨t', ht'⟩ := hxt
    have hxpos : 0 < x.1 := (hL x hx).pos
    have hdiv_eq : (N - 1) / x.1 = d * t' := by
      have : N - 1 = x.1 * (d * t') := by rw [ht, ht']; ring
      rw [this, Nat.mul_div_cancel_left _ hxpos]
    have hpow1 : (a : ZMod p) ^ ((N - 1) / x.1) = 1 := by
      rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow]
    have hqlt : (N - 1) / x.1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rw [List.all_eq_true] at hgcd
    have hgcdx : Nat.gcd (a ^ ((N - 1) / x.1) % N - 1) N = 1 := by
      have h1 := beq_iff_eq.mp (hgcd x hx)
      rwa [powModFuel_eq fuel a ((N - 1) / x.1) N hqlt] at h1
    set v := a ^ ((N - 1) / x.1) % N
    have hvpos : 1 ≤ v := by
      by_contra hv0
      have hvz : v = 0 := by omega
      have h0 : ((v : ℕ) : ZMod p) = (1 : ZMod p) := by
        rw [zmod_cast_mod_of_dvd hpN]
        simpa using hpow1
      rw [hvz] at h0
      simp at h0
    have hvp : p ∣ v - 1 := by
      apply (ZMod.natCast_eq_zero_iff (v - 1) p).mp
      rw [Nat.cast_sub hvpos, zmod_cast_mod_of_dvd hpN]
      push_cast
      rw [hpow1, sub_self]
    have hp1 : p ∣ 1 := hgcdx ▸ Nat.dvd_gcd hvp hpN
    exact hp.not_dvd_one hp1
  have hcop : Nat.Coprime F t := coprime_powList_of_forall hnotdvd
  have hFd : F ∣ d := by
    have hF_dt : F ∣ d * t := ⟨R, by rw [← ht, ← hF]⟩
    exact hcop.dvd_of_dvd_mul_right hF_dt
  have hFp : F ∣ p - 1 := hFd.trans hdp
  have hp_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hFle : F ≤ p - 1 := Nat.le_of_dvd hp_pos hFp
  have hp_sq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnotprime
  have hFlt : F < p := by omega
  have hFsq : F ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hFlt (by decide)
  omega

private def checkPair (m p q : ℕ) : Bool :=
  !(p < q && p % 8 != q % 8 && (p - 1) % (4 * m) == 0 && (q - 1) % (4 * m) == 0) ||
  (p * q - 4).sqrt ^ 2 != p * q - 4

private theorem elim_branch {m B : ℕ} (L : List (ℕ × ℕ))
    (hprod : powListProd L = B)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hchk : ∀ x ∈ L, L.all (fun y => checkPair m x.1 y.1) = true) :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
      p * q ∣ B → p * q ≠ 4 + n ^ 2 := by
  intro p q n hp hq hlt hmod8 h4p h4q hpqdiv heq
  have hpdiv : p ∣ B := (dvd_mul_right p q).trans hpqdiv
  have hqdiv : q ∣ B := (dvd_mul_left q p).trans hpqdiv
  obtain ⟨x, hx, rfl⟩ := prime_mem_powList hp L hL (hprod ▸ hpdiv)
  obtain ⟨y, hy, rfl⟩ := prime_mem_powList hq L hL (hprod ▸ hqdiv)
  have hchk' := hchk x hx
  rw [List.all_eq_true] at hchk'
  have hpair := hchk' y hy
  unfold checkPair at hpair
  have hltb : decide (x.1 < y.1) = true := decide_eq_true hlt
  have hmod8b : (x.1 % 8 != y.1 % 8) = true := bne_iff_ne.mpr hmod8
  have h4pb : ((x.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4p)
  have h4qb : ((y.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4q)
  simp only [hltb, hmod8b, h4pb, h4qb, Bool.and_true, Bool.not_true, Bool.false_or,
    bne_iff_ne, ne_eq] at hpair
  have hsub : x.1 * y.1 - 4 = n ^ 2 := by omega
  rw [hsub, Nat.sqrt_eq'] at hpair
  exact hpair rfl


private def quadMul (N D : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + D * x.2 * y.2) % N, (x.1 * y.2 + x.2 * y.1) % N)

private def quadPow (N D : ℕ) (z : ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 0)
  | fuel + 1, e =>
    if e == 0 then (1, 0)
    else
      let w := quadPow N D z fuel (e / 2)
      let s := quadMul N D w w
      if e % 2 == 1 then quadMul N D s z else s

private def castPair (p D : ℕ) (z : ℕ × ℕ) : QuadraticAlgebra (ZMod p) (D : ZMod p) 0 :=
  ⟨(z.1 : ZMod p), (z.2 : ZMod p)⟩

private theorem castPair_mul {p N D : ℕ} (hpN : p ∣ N) (x y : ℕ × ℕ) :
    castPair p D (quadMul N D x y) = castPair p D x * castPair p D y := by
  ext <;> simp [quadMul, castPair, zmod_cast_mod_of_dvd hpN]

private theorem castPair_pow {p N D : ℕ} (hpN : p ∣ N) (x : ℕ × ℕ) (fuel e : ℕ)
    (he : e < 2 ^ fuel) : castPair p D (quadPow N D x fuel e) = castPair p D x ^ e := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by omega
    subst e
    ext <;> simp [quadPow, castPair, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | succ fuel ih =>
    unfold quadPow
    by_cases he0 : e = 0
    · subst e
      ext <;> simp [castPair, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      simp only [beq_false_of_ne he0, Bool.false_eq_true, ↓reduceIte]
      by_cases hodd : e % 2 = 1
      · simp only [beq_iff_eq.mpr hodd, ↓reduceIte, castPair_mul hpN, ih _ hlt]
        conv_rhs => rw [show e = e / 2 + e / 2 + 1 by omega, pow_succ, pow_add]
      · have hpar : e % 2 ≠ 1 := hodd
        simp only [beq_false_of_ne hpar, Bool.false_eq_true, ↓reduceIte, castPair_mul hpN, ih _ hlt]
        conv_rhs => rw [show e = e / 2 + e / 2 by omega, pow_add]

private theorem quad_pow_prime {p : ℕ} [Fact p.Prime] {D : ZMod p} (hD : D ≠ 0)
    (hp : p ≠ 2) (z : QuadraticAlgebra (ZMod p) D 0) :
    z ^ p = z ∨ z ^ p = star z := by
  let S := QuadraticAlgebra (ZMod p) D 0
  let C := algebraMap (ZMod p) S
  let root : S := ⟨0, 1⟩
  let _ : CharP S p := charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  have hpodd := Nat.odd_iff.mp ((Fact.out : Nat.Prime p).odd_of_ne_two hp)
  have hr : root ^ 2 = C D := by
    ext <;> simp [root, C, S, pow_two]
  have hroot : root ^ p = C (D ^ (p / 2)) * root := by
    calc
      root ^ p = root ^ (2 * (p / 2) + 1) :=
        congrArg (fun e : ℕ => root ^ e) (by omega)
      _ = C (D ^ (p / 2)) * root := by rw [pow_succ, pow_mul, hr, ← map_pow]
  have hz : z = C z.re + C z.im * root := by
    ext <;> simp [root, C, S]
  have hfrob : z ^ p = C z.re + C z.im * root ^ p := by
    conv_lhs => rw [hz, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]
  rw [hfrob, hroot]
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hD with h | h
  · left
    simpa [h, C] using hz.symm
  · right
    rw [h]
    ext <;> simp [root, C, S]

private theorem quad_order_bound {p : ℕ} [Fact p.Prime] {D : ZMod p} (hD : D ≠ 0)
    (hp : p ≠ 2) (z : QuadraticAlgebra (ZMod p) D 0) (hnorm : z.norm = 1) :
    orderOf z ∣ p - 1 ∨ orderOf z ∣ p + 1 := by
  have hconj : z * star z = 1 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hnorm, map_one]
  rcases quad_pow_prime hD hp z with h | h
  · left
    apply orderOf_dvd_of_pow_eq_one
    have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
    have hz : z ^ (p - 1) * z = z := by
      rw [← pow_succ, Nat.sub_add_cancel hp0, h]
    calc
      z ^ (p - 1) = (z ^ (p - 1) * z) * star z := by rw [mul_assoc, hconj, mul_one]
      _ = 1 := by rw [hz, hconj]
  · right
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, h, mul_comm, hconj]

private theorem pocklington_plus (fuel N D R : ℕ) (z : ℕ × ℕ) (L : List (ℕ × ℕ))
    (hN2 : 2 ≤ N)
    (hodd : N % 2 = 1)
    (hfuel : N + 1 < 2 ^ fuel)
    (hF : powListProd L * R = N + 1)
    (hsq : N < (powListProd L - 1) ^ 2)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hD : Nat.gcd D N = 1)
    (hnorm : (z.1 * z.1) % N = (1 + D * z.2 * z.2) % N)
    (hpow : quadPow N D z fuel (N + 1) = (1, 0))
    (hgcd : L.all (fun x =>
      let w := quadPow N D z fuel ((N + 1) / x.1)
      Nat.gcd (Nat.gcd (w.1 + N - 1) w.2) N == 1) = true) :
    N.Prime := by
  set F := powListProd L
  by_contra hnotprime
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro he
    rw [he] at hpN
    have := Nat.mod_eq_zero_of_dvd hpN
    omega
  have hD0 : (D : ZMod p) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff D p).mp h
    have : p ∣ 1 := hD ▸ Nat.dvd_gcd hdvd hpN
    exact hp.not_dvd_one this
  let Z := castPair p D z
  let d := orderOf Z
  have hZnorm : Z.norm = 1 := by
    have hc := congrArg (fun s : ℕ => (s : ZMod p)) hnorm
    rw [zmod_cast_mod_of_dvd hpN, zmod_cast_mod_of_dvd hpN] at hc
    push_cast at hc
    simp [Z, castPair, QuadraticAlgebra.norm_def]
    linear_combination hc
  have hdN : d ∣ N + 1 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← castPair_pow hpN z fuel (N + 1) hfuel, hpow]
    ext <;> simp [castPair, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  obtain ⟨t, ht⟩ := hdN
  have hnotdvd : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t := by
    intro x hx
    refine ⟨hL x hx, ?_⟩
    rintro ⟨u, hu⟩
    have hdiv : (N + 1) / x.1 = d * u := by
      have he : N + 1 = x.1 * (d * u) := by rw [ht, hu]; ring
      rw [he, Nat.mul_div_cancel_left _ (hL x hx).pos]
    have hlt : (N + 1) / x.1 < 2 ^ fuel := (Nat.div_le_self _ _).trans_lt hfuel
    let w := quadPow N D z fuel ((N + 1) / x.1)
    have hw : castPair p D w = 1 := by
      change castPair p D (quadPow N D z fuel ((N + 1) / x.1)) = 1
      rw [castPair_pow hpN _ _ _ hlt, hdiv, pow_mul]
      change (Z ^ orderOf Z) ^ u = 1
      rw [pow_orderOf_eq_one, one_pow]
    have hre : (w.1 : ZMod p) = 1 := congrArg QuadraticAlgebra.re hw
    have him : (w.2 : ZMod p) = 0 := congrArg QuadraticAlgebra.im hw
    have hN0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
    have hp1 : p ∣ w.1 + N - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega : 1 ≤ w.1 + N)]
      push_cast
      rw [hre, hN0]
      simp
    have hp0 : p ∣ w.2 := (ZMod.natCast_eq_zero_iff _ _).mp him
    rw [List.all_eq_true] at hgcd
    have hgc : Nat.gcd (Nat.gcd (w.1 + N - 1) w.2) N = 1 := beq_iff_eq.mp (hgcd x hx)
    exact hp.not_dvd_one (hgc ▸ Nat.dvd_gcd (Nat.dvd_gcd hp1 hp0) hpN)
  have hcop : Nat.Coprime F t := coprime_powList_of_forall hnotdvd
  have hFd : F ∣ d := by
    exact hcop.dvd_of_dvd_mul_right ⟨R, by rw [← ht, ← hF]⟩
  have hFle : F ≤ p + 1 := by
    rcases quad_order_bound hD0 hp2 Z hZnorm with h | h
    · have hp1 : 0 < p - 1 := by have := hp.two_le; omega
      exact (Nat.le_of_dvd hp1 (hFd.trans h)).trans (by omega)
    · exact Nat.le_of_dvd (by omega) (hFd.trans h)
  have hp_sq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnotprime
  have hF_sq : (F - 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

private theorem prime_2 : Nat.Prime 2 := by
  norm_num

private theorem prime_3 : Nat.Prime 3 := by
  norm_num

private theorem prime_5 : Nat.Prime 5 := by
  norm_num

private theorem prime_7 : Nat.Prime 7 := by
  norm_num

private theorem prime_11 : Nat.Prime 11 := by
  norm_num

private theorem prime_13 : Nat.Prime 13 := by
  norm_num

private theorem prime_17 : Nat.Prime 17 := by
  norm_num

private theorem prime_19 : Nat.Prime 19 := by
  norm_num

private theorem prime_23 : Nat.Prime 23 := by
  norm_num

private theorem prime_29 : Nat.Prime 29 := by
  norm_num

private theorem prime_31 : Nat.Prime 31 := by
  norm_num

private theorem prime_37 : Nat.Prime 37 := by
  norm_num

private theorem prime_41 : Nat.Prime 41 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_47 : Nat.Prime 47 := by
  norm_num

private theorem prime_53 : Nat.Prime 53 := by
  norm_num

private theorem prime_59 : Nat.Prime 59 := by
  norm_num

private theorem prime_61 : Nat.Prime 61 := by
  norm_num

private theorem prime_67 : Nat.Prime 67 := by
  norm_num

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_73 : Nat.Prime 73 := by
  norm_num

private theorem prime_79 : Nat.Prime 79 := by
  norm_num

private theorem prime_83 : Nat.Prime 83 := by
  norm_num

private theorem prime_89 : Nat.Prime 89 := by
  norm_num

private theorem prime_97 : Nat.Prime 97 := by
  norm_num

private theorem prime_101 : Nat.Prime 101 := by
  norm_num

private theorem prime_103 : Nat.Prime 103 := by
  norm_num

private theorem prime_107 : Nat.Prime 107 := by
  norm_num

private theorem prime_109 : Nat.Prime 109 := by
  norm_num

private theorem prime_113 : Nat.Prime 113 := by
  norm_num

private theorem prime_127 : Nat.Prime 127 := by
  norm_num

private theorem prime_131 : Nat.Prime 131 := by
  norm_num

private theorem prime_137 : Nat.Prime 137 := by
  norm_num

private theorem prime_139 : Nat.Prime 139 := by
  norm_num

private theorem prime_149 : Nat.Prime 149 := by
  norm_num

private theorem prime_151 : Nat.Prime 151 := by
  norm_num

private theorem prime_157 : Nat.Prime 157 := by
  norm_num

private theorem prime_163 : Nat.Prime 163 := by
  norm_num

private theorem prime_167 : Nat.Prime 167 := by
  norm_num

private theorem prime_173 : Nat.Prime 173 := by
  norm_num

private theorem prime_179 : Nat.Prime 179 := by
  norm_num

private theorem prime_181 : Nat.Prime 181 := by
  norm_num

private theorem prime_191 : Nat.Prime 191 := by
  norm_num

private theorem prime_197 : Nat.Prime 197 := by
  norm_num

private theorem prime_199 : Nat.Prime 199 := by
  norm_num

private theorem prime_223 : Nat.Prime 223 := by
  norm_num

private theorem prime_227 : Nat.Prime 227 := by
  norm_num

private theorem prime_229 : Nat.Prime 229 := by
  norm_num

private theorem prime_239 : Nat.Prime 239 := by
  norm_num

private theorem prime_251 : Nat.Prime 251 := by
  norm_num

private theorem prime_263 : Nat.Prime 263 := by
  norm_num

private theorem prime_269 : Nat.Prime 269 := by
  norm_num

private theorem prime_307 : Nat.Prime 307 := by
  norm_num

private theorem prime_311 : Nat.Prime 311 := by
  norm_num

private theorem prime_313 : Nat.Prime 313 := by
  norm_num

private theorem prime_349 : Nat.Prime 349 := by
  norm_num

private theorem prime_353 : Nat.Prime 353 := by
  norm_num

private theorem prime_367 : Nat.Prime 367 := by
  norm_num

private theorem prime_373 : Nat.Prime 373 := by
  norm_num

private theorem prime_379 : Nat.Prime 379 := by
  norm_num

private theorem prime_397 : Nat.Prime 397 := by
  norm_num

private theorem prime_409 : Nat.Prime 409 := by
  norm_num

private theorem prime_421 : Nat.Prime 421 := by
  norm_num

private theorem prime_431 : Nat.Prime 431 := by
  norm_num

private theorem prime_433 : Nat.Prime 433 := by
  norm_num

private theorem prime_439 : Nat.Prime 439 := by
  norm_num

private theorem prime_457 : Nat.Prime 457 := by
  norm_num

private theorem prime_463 : Nat.Prime 463 := by
  norm_num

private theorem prime_487 : Nat.Prime 487 := by
  norm_num

private theorem prime_491 : Nat.Prime 491 := by
  norm_num

private theorem prime_499 : Nat.Prime 499 := by
  norm_num

private theorem prime_509 : Nat.Prime 509 := by
  norm_num

private theorem prime_523 : Nat.Prime 523 := by
  norm_num

private theorem prime_547 : Nat.Prime 547 := by
  norm_num

private theorem prime_557 : Nat.Prime 557 := by
  norm_num

private theorem prime_569 : Nat.Prime 569 := by
  norm_num

private theorem prime_577 : Nat.Prime 577 := by
  norm_num

private theorem prime_587 : Nat.Prime 587 := by
  norm_num

private theorem prime_593 : Nat.Prime 593 := by
  norm_num

private theorem prime_599 : Nat.Prime 599 := by
  norm_num

private theorem prime_601 : Nat.Prime 601 := by
  norm_num

private theorem prime_607 : Nat.Prime 607 := by
  norm_num

private theorem prime_617 : Nat.Prime 617 := by
  norm_num

private theorem prime_631 : Nat.Prime 631 := by
  norm_num

private theorem prime_641 : Nat.Prime 641 := by
  norm_num

private theorem prime_643 : Nat.Prime 643 := by
  norm_num

private theorem prime_653 : Nat.Prime 653 := by
  norm_num

private theorem prime_691 : Nat.Prime 691 := by
  norm_num

private theorem prime_719 : Nat.Prime 719 := by
  norm_num

private theorem prime_733 : Nat.Prime 733 := by
  norm_num

private theorem prime_751 : Nat.Prime 751 := by
  norm_num

private theorem prime_757 : Nat.Prime 757 := by
  norm_num

private theorem prime_761 : Nat.Prime 761 := by
  norm_num

private theorem prime_769 : Nat.Prime 769 := by
  norm_num

private theorem prime_787 : Nat.Prime 787 := by
  norm_num

private theorem prime_809 : Nat.Prime 809 := by
  norm_num

private theorem prime_823 : Nat.Prime 823 := by
  norm_num

private theorem prime_827 : Nat.Prime 827 := by
  norm_num

private theorem prime_829 : Nat.Prime 829 := by
  norm_num

private theorem prime_839 : Nat.Prime 839 := by
  norm_num

private theorem prime_857 : Nat.Prime 857 := by
  norm_num

private theorem prime_881 : Nat.Prime 881 := by
  norm_num

private theorem prime_929 : Nat.Prime 929 := by
  norm_num

private theorem prime_967 : Nat.Prime 967 := by
  norm_num

private theorem prime_977 : Nat.Prime 977 := by
  norm_num

private theorem prime_991 : Nat.Prime 991 := by
  norm_num

private theorem prime_1019 : Nat.Prime 1019 := by
  norm_num

private theorem prime_1033 : Nat.Prime 1033 := by
  norm_num

private theorem prime_1049 : Nat.Prime 1049 := by
  norm_num

private theorem prime_1087 : Nat.Prime 1087 := by
  norm_num

private theorem prime_1091 : Nat.Prime 1091 := by
  norm_num

private theorem prime_1109 : Nat.Prime 1109 := by
  norm_num

private theorem prime_1123 : Nat.Prime 1123 := by
  norm_num

private theorem prime_1151 : Nat.Prime 1151 := by
  norm_num

private theorem prime_1181 : Nat.Prime 1181 := by
  norm_num

private theorem prime_1193 : Nat.Prime 1193 := by
  norm_num

private theorem prime_1249 : Nat.Prime 1249 := by
  norm_num

private theorem prime_1277 : Nat.Prime 1277 := by
  norm_num

private theorem prime_1283 : Nat.Prime 1283 := by
  norm_num

private theorem prime_1289 : Nat.Prime 1289 := by
  norm_num

private theorem prime_1307 : Nat.Prime 1307 := by
  norm_num

private theorem prime_1381 : Nat.Prime 1381 := by
  norm_num

private theorem prime_1399 : Nat.Prime 1399 := by
  norm_num

private theorem prime_1409 : Nat.Prime 1409 := by
  norm_num

private theorem prime_1423 : Nat.Prime 1423 := by
  norm_num

private theorem prime_1427 : Nat.Prime 1427 := by
  norm_num

private theorem prime_1429 : Nat.Prime 1429 := by
  norm_num

private theorem prime_1447 : Nat.Prime 1447 := by
  norm_num

private theorem prime_1459 : Nat.Prime 1459 := by
  norm_num

private theorem prime_1481 : Nat.Prime 1481 := by
  norm_num

private theorem prime_1493 : Nat.Prime 1493 := by
  norm_num

private theorem prime_1523 : Nat.Prime 1523 := by
  norm_num

private theorem prime_1553 : Nat.Prime 1553 := by
  norm_num

private theorem prime_1567 : Nat.Prime 1567 := by
  norm_num

private theorem prime_1597 : Nat.Prime 1597 := by
  norm_num

private theorem prime_1613 : Nat.Prime 1613 := by
  norm_num

private theorem prime_1637 : Nat.Prime 1637 := by
  norm_num

private theorem prime_1669 : Nat.Prime 1669 := by
  norm_num

private theorem prime_1693 : Nat.Prime 1693 := by
  norm_num

private theorem prime_1709 : Nat.Prime 1709 := by
  norm_num

private theorem prime_1733 : Nat.Prime 1733 := by
  norm_num

private theorem prime_1747 : Nat.Prime 1747 := by
  norm_num

private theorem prime_1783 : Nat.Prime 1783 := by
  norm_num

private theorem prime_1831 : Nat.Prime 1831 := by
  norm_num

private theorem prime_1861 : Nat.Prime 1861 := by
  norm_num

private theorem prime_1877 : Nat.Prime 1877 := by
  norm_num

private theorem prime_1907 : Nat.Prime 1907 := by
  norm_num

private theorem prime_1949 : Nat.Prime 1949 := by
  norm_num

private theorem prime_1951 : Nat.Prime 1951 := by
  norm_num

private theorem prime_1979 : Nat.Prime 1979 := by
  norm_num

private theorem prime_1987 : Nat.Prime 1987 := by
  norm_num

private theorem prime_2129 : Nat.Prime 2129 := by
  norm_num

private theorem prime_2137 : Nat.Prime 2137 := by
  norm_num

private theorem prime_2153 : Nat.Prime 2153 := by
  norm_num

private theorem prime_2243 : Nat.Prime 2243 := by
  norm_num

private theorem prime_2281 : Nat.Prime 2281 := by
  norm_num

private theorem prime_2309 : Nat.Prime 2309 := by
  norm_num

private theorem prime_2311 : Nat.Prime 2311 := by
  norm_num

private theorem prime_2333 : Nat.Prime 2333 := by
  norm_num

private theorem prime_2339 : Nat.Prime 2339 := by
  norm_num

private theorem prime_2341 : Nat.Prime 2341 := by
  norm_num

private theorem prime_2371 : Nat.Prime 2371 := by
  norm_num

private theorem prime_2447 : Nat.Prime 2447 := by
  norm_num

private theorem prime_2503 : Nat.Prime 2503 := by
  norm_num

private theorem prime_2609 : Nat.Prime 2609 := by
  norm_num

private theorem prime_2621 : Nat.Prime 2621 := by
  norm_num

private theorem prime_2663 : Nat.Prime 2663 := by
  norm_num

private theorem prime_2677 : Nat.Prime 2677 := by
  norm_num

private theorem prime_2683 : Nat.Prime 2683 := by
  norm_num

private theorem prime_2689 : Nat.Prime 2689 := by
  norm_num

private theorem prime_2707 : Nat.Prime 2707 := by
  norm_num

private theorem prime_2711 : Nat.Prime 2711 := by
  norm_num

private theorem prime_2719 : Nat.Prime 2719 := by
  norm_num

private theorem prime_2731 : Nat.Prime 2731 := by
  norm_num

private theorem prime_2749 : Nat.Prime 2749 := by
  norm_num

private theorem prime_2767 : Nat.Prime 2767 := by
  norm_num

private theorem prime_2791 : Nat.Prime 2791 := by
  norm_num

private theorem prime_2833 : Nat.Prime 2833 := by
  norm_num

private theorem prime_2843 : Nat.Prime 2843 := by
  norm_num

private theorem prime_2927 : Nat.Prime 2927 := by
  norm_num

private theorem prime_3041 : Nat.Prime 3041 := by
  norm_num

private theorem prime_3067 : Nat.Prime 3067 := by
  norm_num

private theorem prime_3221 : Nat.Prime 3221 := by
  norm_num

private theorem prime_3299 : Nat.Prime 3299 := by
  norm_num

private theorem prime_3461 : Nat.Prime 3461 := by
  norm_num

private theorem prime_3499 : Nat.Prime 3499 := by
  norm_num

private theorem prime_3571 : Nat.Prime 3571 := by
  norm_num

private theorem prime_3617 : Nat.Prime 3617 := by
  norm_num

private theorem prime_3643 : Nat.Prime 3643 := by
  norm_num

private theorem prime_3677 : Nat.Prime 3677 := by
  norm_num

private theorem prime_3701 : Nat.Prime 3701 := by
  norm_num

private theorem prime_3769 : Nat.Prime 3769 := by
  norm_num

private theorem prime_3853 : Nat.Prime 3853 := by
  norm_num

private theorem prime_4001 : Nat.Prime 4001 := by
  norm_num

private theorem prime_4019 : Nat.Prime 4019 := by
  norm_num

private theorem prime_4217 : Nat.Prime 4217 := by
  norm_num

private theorem prime_4481 : Nat.Prime 4481 := by
  norm_num

private theorem prime_4507 : Nat.Prime 4507 := by
  norm_num

private theorem prime_4547 : Nat.Prime 4547 := by
  norm_num

private theorem prime_4549 : Nat.Prime 4549 := by
  norm_num

private theorem prime_4621 : Nat.Prime 4621 := by
  norm_num

private theorem prime_4861 : Nat.Prime 4861 := by
  norm_num

private theorem prime_4909 : Nat.Prime 4909 := by
  norm_num

private theorem prime_4937 : Nat.Prime 4937 := by
  norm_num

private theorem prime_4999 : Nat.Prime 4999 := by
  norm_num

private theorem prime_5021 : Nat.Prime 5021 := by
  norm_num

private theorem prime_5077 : Nat.Prime 5077 := by
  norm_num

private theorem prime_5167 : Nat.Prime 5167 := by
  norm_num

private theorem prime_5197 : Nat.Prime 5197 := by
  norm_num

private theorem prime_5297 : Nat.Prime 5297 := by
  norm_num

private theorem prime_5303 : Nat.Prime 5303 := by
  norm_num

private theorem prime_5399 : Nat.Prime 5399 := by
  norm_num

private theorem prime_5437 : Nat.Prime 5437 := by
  norm_num

private theorem prime_5581 : Nat.Prime 5581 := by
  norm_num

private theorem prime_5653 : Nat.Prime 5653 := by
  norm_num

private theorem prime_5657 : Nat.Prime 5657 := by
  norm_num

private theorem prime_5743 : Nat.Prime 5743 := by
  norm_num

private theorem prime_5981 : Nat.Prime 5981 := by
  norm_num

private theorem prime_5987 : Nat.Prime 5987 := by
  norm_num

private theorem prime_6451 : Nat.Prime 6451 := by
  norm_num

private theorem prime_6491 : Nat.Prime 6491 := by
  norm_num

private theorem prime_6607 : Nat.Prime 6607 := by
  norm_num

private theorem prime_6947 : Nat.Prime 6947 := by
  norm_num

private theorem prime_7039 : Nat.Prime 7039 := by
  norm_num

private theorem prime_7349 : Nat.Prime 7349 := by
  norm_num

private theorem prime_7673 : Nat.Prime 7673 := by
  norm_num

private theorem prime_7793 : Nat.Prime 7793 := by
  norm_num

private theorem prime_8419 : Nat.Prime 8419 := by
  norm_num

private theorem prime_8429 : Nat.Prime 8429 := by
  norm_num

private theorem prime_8681 : Nat.Prime 8681 := by
  norm_num

private theorem prime_8807 : Nat.Prime 8807 := by
  norm_num

private theorem prime_9043 : Nat.Prime 9043 := by
  norm_num

private theorem prime_9109 : Nat.Prime 9109 := by
  norm_num

private theorem prime_9391 : Nat.Prime 9391 := by
  norm_num

private theorem prime_9631 : Nat.Prime 9631 := by
  norm_num

private theorem prime_9781 : Nat.Prime 9781 := by
  norm_num

private theorem prime_9817 : Nat.Prime 9817 := by
  norm_num

private theorem prime_9829 : Nat.Prime 9829 := by
  norm_num

private theorem prime_9859 : Nat.Prime 9859 := by
  norm_num

private theorem prime_9871 : Nat.Prime 9871 := by
  norm_num

private theorem prime_10009 : Nat.Prime 10009 := by
  apply pocklington_prime 14 10009 2 72 [(139, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_139
  · decide +kernel
  · decide +kernel

private theorem prime_10069 : Nat.Prime 10069 := by
  apply pocklington_prime 14 10069 2 12 [(839, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_839
  · decide +kernel
  · decide +kernel

private theorem prime_10457 : Nat.Prime 10457 := by
  apply pocklington_prime 14 10457 2 8 [(1307, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1307
  · decide +kernel
  · decide +kernel

private theorem prime_10477 : Nat.Prime 10477 := by
  apply pocklington_prime 14 10477 2 4 [(3, 3), (97, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_97
  · decide +kernel
  · decide +kernel

private theorem prime_10501 : Nat.Prime 10501 := by
  apply pocklington_prime 14 10501 2 84 [(5, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_10531 : Nat.Prime 10531 := by
  apply pocklington_prime 14 10531 3 10 [(3, 4), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_10607 : Nat.Prime 10607 := by
  apply pocklington_prime 14 10607 2 2 [(5303, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_5303
  · decide +kernel
  · decide +kernel

private theorem prime_10733 : Nat.Prime 10733 := by
  apply pocklington_prime 14 10733 2 4 [(2683, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2683
  · decide +kernel
  · decide +kernel

private theorem prime_10799 : Nat.Prime 10799 := by
  apply pocklington_prime 14 10799 2 2 [(5399, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_5399
  · decide +kernel
  · decide +kernel

private theorem prime_11093 : Nat.Prime 11093 := by
  apply pocklington_prime 14 11093 2 4 [(47, 1), (59, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_47
    · exact prime_59
  · decide +kernel
  · decide +kernel

private theorem prime_11117 : Nat.Prime 11117 := by
  apply pocklington_prime 14 11117 2 28 [(397, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_397
  · decide +kernel
  · decide +kernel

private theorem prime_11161 : Nat.Prime 11161 := by
  apply pocklington_prime 14 11161 3 40 [(3, 2), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_11197 : Nat.Prime 11197 := by
  apply pocklington_prime 14 11197 2 36 [(311, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_311
  · decide +kernel
  · decide +kernel

private theorem prime_11503 : Nat.Prime 11503 := by
  apply pocklington_prime 14 11503 2 2 [(3, 4), (71, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_71
  · decide +kernel
  · decide +kernel

private theorem prime_11939 : Nat.Prime 11939 := by
  apply pocklington_prime 14 11939 2 94 [(127, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_127
  · decide +kernel
  · decide +kernel

private theorem prime_12281 : Nat.Prime 12281 := by
  apply pocklington_prime 14 12281 2 40 [(307, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_307
  · decide +kernel
  · decide +kernel

private theorem prime_12697 : Nat.Prime 12697 := by
  apply pocklington_prime 14 12697 2 24 [(23, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_12973 : Nat.Prime 12973 := by
  apply pocklington_prime 14 12973 2 12 [(23, 1), (47, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_23
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_13367 : Nat.Prime 13367 := by
  apply pocklington_prime 14 13367 3 82 [(163, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_163
  · decide +kernel
  · decide +kernel

private theorem prime_13681 : Nat.Prime 13681 := by
  apply pocklington_prime 14 13681 7 45 [(2, 4), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_13757 : Nat.Prime 13757 := by
  apply pocklington_prime 14 13757 2 76 [(181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_181
  · decide +kernel
  · decide +kernel

private theorem prime_13997 : Nat.Prime 13997 := by
  apply pocklington_prime 14 13997 2 4 [(3499, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3499
  · decide +kernel
  · decide +kernel

private theorem prime_14293 : Nat.Prime 14293 := by
  apply pocklington_prime 14 14293 2 36 [(397, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_397
  · decide +kernel
  · decide +kernel

private theorem prime_14449 : Nat.Prime 14449 := by
  apply pocklington_prime 14 14449 11 21 [(2, 4), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_14699 : Nat.Prime 14699 := by
  apply pocklington_prime 14 14699 2 2 [(7349, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_7349
  · decide +kernel
  · decide +kernel

private theorem prime_15077 : Nat.Prime 15077 := by
  apply pocklington_prime 14 15077 2 4 [(3769, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3769
  · decide +kernel
  · decide +kernel

private theorem prime_15473 : Nat.Prime 15473 := by
  apply pocklington_prime 14 15473 2 16 [(967, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_967
  · decide +kernel
  · decide +kernel

private theorem prime_16301 : Nat.Prime 16301 := by
  apply pocklington_prime 14 16301 2 100 [(163, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_163
  · decide +kernel
  · decide +kernel

private theorem prime_16703 : Nat.Prime 16703 := by
  apply pocklington_prime 15 16703 2 14 [(1193, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1193
  · decide +kernel
  · decide +kernel

private theorem prime_17509 : Nat.Prime 17509 := by
  apply pocklington_prime 15 17509 2 12 [(1459, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1459
  · decide +kernel
  · decide +kernel

private theorem prime_17539 : Nat.Prime 17539 := by
  apply pocklington_prime 15 17539 3 6 [(37, 1), (79, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_37
    · exact prime_79
  · decide +kernel
  · decide +kernel

private theorem prime_17971 : Nat.Prime 17971 := by
  apply pocklington_prime 15 17971 2 30 [(599, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_599
  · decide +kernel
  · decide +kernel

private theorem prime_18169 : Nat.Prime 18169 := by
  apply pocklington_prime 15 18169 2 24 [(757, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_757
  · decide +kernel
  · decide +kernel

private theorem prime_18439 : Nat.Prime 18439 := by
  apply pocklington_prime 15 18439 2 42 [(439, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_439
  · decide +kernel
  · decide +kernel

private theorem prime_18493 : Nat.Prime 18493 := by
  apply pocklington_prime 15 18493 2 12 [(23, 1), (67, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_23
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_18797 : Nat.Prime 18797 := by
  apply pocklington_prime 15 18797 3 4 [(37, 1), (127, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_37
    · exact prime_127
  · decide +kernel
  · decide +kernel

private theorem prime_19141 : Nat.Prime 19141 := by
  apply pocklington_prime 15 19141 2 60 [(11, 1), (29, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_11
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_19469 : Nat.Prime 19469 := by
  apply pocklington_prime 15 19469 2 124 [(157, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_157
  · decide +kernel
  · decide +kernel

private theorem prime_19891 : Nat.Prime 19891 := by
  apply pocklington_prime 15 19891 2 90 [(13, 1), (17, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_13
    · exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_20021 : Nat.Prime 20021 := by
  apply pocklington_prime 15 20021 2 140 [(11, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_11
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_20143 : Nat.Prime 20143 := by
  apply pocklington_prime 15 20143 2 54 [(373, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_373
  · decide +kernel
  · decide +kernel

private theorem prime_21863 : Nat.Prime 21863 := by
  apply pocklington_prime 15 21863 2 34 [(643, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_643
  · decide +kernel
  · decide +kernel

private theorem prime_22541 : Nat.Prime 22541 := by
  apply pocklington_prime 15 22541 2 20 [(7, 2), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_23473 : Nat.Prime 23473 := by
  apply pocklington_prime 15 23473 2 144 [(163, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_163
  · decide +kernel
  · decide +kernel

private theorem prime_23557 : Nat.Prime 23557 := by
  apply pocklington_prime 15 23557 3 12 [(13, 1), (151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_13
    · exact prime_151
  · decide +kernel
  · decide +kernel

private theorem prime_24281 : Nat.Prime 24281 := by
  apply pocklington_prime 15 24281 2 40 [(607, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_607
  · decide +kernel
  · decide +kernel

private theorem prime_24571 : Nat.Prime 24571 := by
  apply pocklington_prime 15 24571 7 70 [(3, 3), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_24793 : Nat.Prime 24793 := by
  apply pocklington_prime 15 24793 2 24 [(1033, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1033
  · decide +kernel
  · decide +kernel

private theorem prime_25163 : Nat.Prime 25163 := by
  apply pocklington_prime 15 25163 2 46 [(547, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_547
  · decide +kernel
  · decide +kernel

private theorem prime_25409 : Nat.Prime 25409 := by
  apply pocklington_prime 15 25409 2 64 [(397, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_397
  · decide +kernel
  · decide +kernel

private theorem prime_25537 : Nat.Prime 25537 := by
  apply pocklington_prime 15 25537 5 21 [(2, 6), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_25633 : Nat.Prime 25633 := by
  apply pocklington_prime 15 25633 5 9 [(2, 5), (89, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_89
  · decide +kernel
  · decide +kernel

private theorem prime_25793 : Nat.Prime 25793 := by
  apply pocklington_prime 15 25793 3 13 [(2, 6), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_26417 : Nat.Prime 26417 := by
  apply pocklington_prime 15 26417 3 13 [(2, 4), (127, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_127
  · decide +kernel
  · decide +kernel

private theorem prime_27043 : Nat.Prime 27043 := by
  apply pocklington_prime 15 27043 2 6 [(4507, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4507
  · decide +kernel
  · decide +kernel

private theorem prime_28909 : Nat.Prime 28909 := by
  apply pocklington_prime 15 28909 2 36 [(11, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_11
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_30133 : Nat.Prime 30133 := by
  apply pocklington_prime 15 30133 3 124 [(3, 5)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_30341 : Nat.Prime 30341 := by
  apply pocklington_prime 15 30341 2 20 [(37, 1), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_37
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_31177 : Nat.Prime 31177 := by
  apply pocklington_prime 15 31177 2 72 [(433, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_433
  · decide +kernel
  · decide +kernel

private theorem prime_31393 : Nat.Prime 31393 := by
  apply pocklington_prime 15 31393 5 9 [(2, 5), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_32603 : Nat.Prime 32603 := by
  apply pocklington_prime 15 32603 2 2 [(16301, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_16301
  · decide +kernel
  · decide +kernel

private theorem prime_33493 : Nat.Prime 33493 := by
  apply pocklington_prime 16 33493 2 12 [(2791, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2791
  · decide +kernel
  · decide +kernel

private theorem prime_34297 : Nat.Prime 34297 := by
  apply pocklington_prime 16 34297 2 24 [(1429, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1429
  · decide +kernel
  · decide +kernel

private theorem prime_36061 : Nat.Prime 36061 := by
  apply pocklington_prime 16 36061 2 60 [(601, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_601
  · decide +kernel
  · decide +kernel

private theorem prime_38653 : Nat.Prime 38653 := by
  apply pocklington_prime 16 38653 2 12 [(3221, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3221
  · decide +kernel
  · decide +kernel

private theorem prime_38767 : Nat.Prime 38767 := by
  apply pocklington_prime 16 38767 2 42 [(13, 1), (71, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_13
    · exact prime_71
  · decide +kernel
  · decide +kernel

private theorem prime_39019 : Nat.Prime 39019 := by
  apply pocklington_prime 16 39019 2 42 [(929, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_929
  · decide +kernel
  · decide +kernel

private theorem prime_41549 : Nat.Prime 41549 := by
  apply pocklington_prime 16 41549 2 52 [(17, 1), (47, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_17
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_48179 : Nat.Prime 48179 := by
  apply pocklington_prime 16 48179 2 26 [(17, 1), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_17
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_49477 : Nat.Prime 49477 := by
  apply pocklington_prime 16 49477 3 84 [(19, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_49991 : Nat.Prime 49991 := by
  apply pocklington_prime 16 49991 2 10 [(4999, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4999
  · decide +kernel
  · decide +kernel

private theorem prime_50789 : Nat.Prime 50789 := by
  apply pocklington_prime 16 50789 2 4 [(12697, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_12697
  · decide +kernel
  · decide +kernel

private theorem prime_52517 : Nat.Prime 52517 := by
  apply pocklington_prime 16 52517 2 76 [(691, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_691
  · decide +kernel
  · decide +kernel

private theorem prime_52837 : Nat.Prime 52837 := by
  apply pocklington_prime 16 52837 2 84 [(17, 1), (37, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_17
    · exact prime_37
  · decide +kernel
  · decide +kernel

private theorem prime_55511 : Nat.Prime 55511 := by
  apply pocklington_prime 16 55511 2 70 [(13, 1), (61, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_13
    · exact prime_61
  · decide +kernel
  · decide +kernel

private theorem prime_62743 : Nat.Prime 62743 := by
  apply pocklington_prime 16 62743 2 6 [(10457, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_10457
  · decide +kernel
  · decide +kernel

private theorem prime_64189 : Nat.Prime 64189 := by
  apply pocklington_prime 16 64189 2 36 [(1783, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1783
  · decide +kernel
  · decide +kernel

private theorem prime_65699 : Nat.Prime 65699 := by
  apply pocklington_prime 17 65699 2 214 [(307, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_307
  · decide +kernel
  · decide +kernel

private theorem prime_66701 : Nat.Prime 66701 := by
  apply pocklington_prime 17 66701 3 92 [(5, 2), (29, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_67433 : Nat.Prime 67433 := by
  apply pocklington_prime 17 67433 2 8 [(8429, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_8429
  · decide +kernel
  · decide +kernel

private theorem prime_68881 : Nat.Prime 68881 := by
  apply pocklington_prime 17 68881 13 105 [(2, 4), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_70451 : Nat.Prime 70451 := by
  apply pocklington_prime 17 70451 2 50 [(1409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1409
  · decide +kernel
  · decide +kernel

private theorem prime_71293 : Nat.Prime 71293 := by
  apply pocklington_prime 17 71293 2 156 [(457, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_457
  · decide +kernel
  · decide +kernel

private theorem prime_75109 : Nat.Prime 75109 := by
  apply pocklington_prime 17 75109 2 132 [(569, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_569
  · decide +kernel
  · decide +kernel

private theorem prime_76943 : Nat.Prime 76943 := by
  apply pocklington_prime 17 76943 2 34 [(31, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_31
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_78163 : Nat.Prime 78163 := by
  apply pocklington_prime 17 78163 2 42 [(1861, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1861
  · decide +kernel
  · decide +kernel

private theorem prime_80701 : Nat.Prime 80701 := by
  apply pocklington_prime 17 80701 2 12 [(5, 2), (269, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_269
  · decide +kernel
  · decide +kernel

private theorem prime_83423 : Nat.Prime 83423 := by
  apply pocklington_prime 17 83423 2 106 [(787, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_787
  · decide +kernel
  · decide +kernel

private theorem prime_83761 : Nat.Prime 83761 := by
  apply pocklington_prime 17 83761 2 240 [(349, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_349
  · decide +kernel
  · decide +kernel

private theorem prime_84559 : Nat.Prime 84559 := by
  apply pocklington_prime 17 84559 2 102 [(829, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_829
  · decide +kernel
  · decide +kernel

private theorem prime_87281 : Nat.Prime 87281 := by
  apply pocklington_prime 17 87281 2 80 [(1091, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1091
  · decide +kernel
  · decide +kernel

private theorem prime_88093 : Nat.Prime 88093 := by
  apply pocklington_prime 17 88093 2 36 [(2447, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2447
  · decide +kernel
  · decide +kernel

private theorem prime_92077 : Nat.Prime 92077 := by
  apply pocklington_prime 17 92077 2 12 [(7673, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_7673
  · decide +kernel
  · decide +kernel

private theorem prime_92383 : Nat.Prime 92383 := by
  apply pocklington_prime 17 92383 2 6 [(89, 1), (173, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_89
    · exact prime_173
  · decide +kernel
  · decide +kernel

private theorem prime_102533 : Nat.Prime 102533 := by
  apply pocklington_prime 17 102533 2 4 [(25633, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_25633
  · decide +kernel
  · decide +kernel

private theorem prime_106307 : Nat.Prime 106307 := by
  apply pocklington_prime 17 106307 2 46 [(2311, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2311
  · decide +kernel
  · decide +kernel

private theorem prime_117709 : Nat.Prime 117709 := by
  apply pocklington_prime 17 117709 2 204 [(577, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_577
  · decide +kernel
  · decide +kernel

private theorem prime_122323 : Nat.Prime 122323 := by
  apply pocklington_prime 17 122323 2 114 [(29, 1), (37, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_29
    · exact prime_37
  · decide +kernel
  · decide +kernel

private theorem prime_126013 : Nat.Prime 126013 := by
  apply pocklington_prime 17 126013 2 12 [(10501, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_10501
  · decide +kernel
  · decide +kernel

private theorem prime_131101 : Nat.Prime 131101 := by
  apply pocklington_prime 18 131101 3 228 [(5, 2), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_133403 : Nat.Prime 133403 := by
  apply pocklington_prime 18 133403 2 2 [(66701, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_66701
  · decide +kernel
  · decide +kernel

private theorem prime_136277 : Nat.Prime 136277 := by
  apply pocklington_prime 18 136277 2 28 [(31, 1), (157, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_31
    · exact prime_157
  · decide +kernel
  · decide +kernel

private theorem prime_153887 : Nat.Prime 153887 := by
  apply pocklington_prime 18 153887 2 2 [(76943, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_76943
  · decide +kernel
  · decide +kernel

private theorem prime_154613 : Nat.Prime 154613 := by
  apply pocklington_prime 18 154613 2 4 [(38653, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_38653
  · decide +kernel
  · decide +kernel

private theorem prime_160969 : Nat.Prime 160969 := by
  apply pocklington_prime 18 160969 3 24 [(19, 1), (353, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19
    · exact prime_353
  · decide +kernel
  · decide +kernel

private theorem prime_161873 : Nat.Prime 161873 := by
  apply pocklington_prime 18 161873 2 16 [(67, 1), (151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_67
    · exact prime_151
  · decide +kernel
  · decide +kernel

private theorem prime_162677 : Nat.Prime 162677 := by
  apply pocklington_prime 18 162677 2 268 [(607, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_607
  · decide +kernel
  · decide +kernel

private theorem prime_165833 : Nat.Prime 165833 := by
  apply pocklington_prime 18 165833 2 152 [(1091, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1091
  · decide +kernel
  · decide +kernel

private theorem prime_167677 : Nat.Prime 167677 := by
  apply pocklington_prime 18 167677 3 12 [(89, 1), (157, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_89
    · exact prime_157
  · decide +kernel
  · decide +kernel

private theorem prime_173249 : Nat.Prime 173249 := by
  apply pocklington_prime 18 173249 2 64 [(2707, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2707
  · decide +kernel
  · decide +kernel

private theorem prime_174763 : Nat.Prime 174763 := by
  apply pocklington_prime 18 174763 3 126 [(19, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_177043 : Nat.Prime 177043 := by
  apply pocklington_prime 18 177043 2 114 [(1553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1553
  · decide +kernel
  · decide +kernel

private theorem prime_180799 : Nat.Prime 180799 := by
  apply pocklington_prime 18 180799 2 6 [(30133, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_30133
  · decide +kernel
  · decide +kernel

private theorem prime_186733 : Nat.Prime 186733 := by
  apply pocklington_prime 18 186733 5 364 [(3, 3), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_194309 : Nat.Prime 194309 := by
  apply pocklington_prime 18 194309 2 124 [(1567, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1567
  · decide +kernel
  · decide +kernel

private theorem prime_195781 : Nat.Prime 195781 := by
  apply pocklington_prime 18 195781 2 60 [(13, 1), (251, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_13
    · exact prime_251
  · decide +kernel
  · decide +kernel

private theorem prime_204163 : Nat.Prime 204163 := by
  apply pocklington_prime 18 204163 2 42 [(4861, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4861
  · decide +kernel
  · decide +kernel

private theorem prime_205783 : Nat.Prime 205783 := by
  apply pocklington_prime 18 205783 2 6 [(34297, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_34297
  · decide +kernel
  · decide +kernel

private theorem prime_205913 : Nat.Prime 205913 := by
  apply pocklington_prime 18 205913 2 56 [(3677, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3677
  · decide +kernel
  · decide +kernel

private theorem prime_206299 : Nat.Prime 206299 := by
  apply pocklington_prime 18 206299 2 18 [(73, 1), (157, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_73
    · exact prime_157
  · decide +kernel
  · decide +kernel

private theorem prime_213641 : Nat.Prime 213641 := by
  apply pocklington_prime 18 213641 3 40 [(7, 2), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_214967 : Nat.Prime 214967 := by
  apply pocklington_prime 18 214967 2 38 [(5657, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_5657
  · decide +kernel
  · decide +kernel

private theorem prime_237011 : Nat.Prime 237011 := by
  apply pocklington_prime 18 237011 2 10 [(137, 1), (173, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_137
    · exact prime_173
  · decide +kernel
  · decide +kernel

private theorem prime_239017 : Nat.Prime 239017 := by
  apply pocklington_prime 18 239017 5 24 [(23, 1), (433, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_23
    · exact prime_433
  · decide +kernel
  · decide +kernel

private theorem prime_256757 : Nat.Prime 256757 := by
  apply pocklington_prime 18 256757 2 4 [(64189, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_64189
  · decide +kernel
  · decide +kernel

private theorem prime_281933 : Nat.Prime 281933 := by
  apply pocklington_prime 19 281933 2 28 [(10069, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_10069
  · decide +kernel
  · decide +kernel

private theorem prime_318287 : Nat.Prime 318287 := by
  apply pocklington_prime 19 318287 2 86 [(3701, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3701
  · decide +kernel
  · decide +kernel

private theorem prime_319919 : Nat.Prime 319919 := by
  apply pocklington_prime 19 319919 2 206 [(1553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1553
  · decide +kernel
  · decide +kernel

private theorem prime_327023 : Nat.Prime 327023 := by
  apply pocklington_prime 19 327023 2 226 [(1447, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1447
  · decide +kernel
  · decide +kernel

private theorem prime_334931 : Nat.Prime 334931 := by
  apply pocklington_prime 19 334931 2 10 [(33493, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_33493
  · decide +kernel
  · decide +kernel

private theorem prime_338237 : Nat.Prime 338237 := by
  apply pocklington_prime 19 338237 2 4 [(84559, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_84559
  · decide +kernel
  · decide +kernel

private theorem prime_346559 : Nat.Prime 346559 := by
  apply pocklington_prime 19 346559 2 482 [(719, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_719
  · decide +kernel
  · decide +kernel

private theorem prime_366019 : Nat.Prime 366019 := by
  apply pocklington_prime 19 366019 2 318 [(1151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1151
  · decide +kernel
  · decide +kernel

private theorem prime_366103 : Nat.Prime 366103 := by
  apply pocklington_prime 19 366103 2 198 [(43, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_384773 : Nat.Prime 384773 := by
  apply pocklington_prime 19 384773 3 116 [(31, 1), (107, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_31
    · exact prime_107
  · decide +kernel
  · decide +kernel

private theorem prime_385859 : Nat.Prime 385859 := by
  apply pocklington_prime 19 385859 2 22 [(17539, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_17539
  · decide +kernel
  · decide +kernel

private theorem prime_390191 : Nat.Prime 390191 := by
  apply pocklington_prime 19 390191 2 10 [(39019, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_39019
  · decide +kernel
  · decide +kernel

private theorem prime_403717 : Nat.Prime 403717 := by
  apply pocklington_prime 19 403717 2 204 [(1979, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1979
  · decide +kernel
  · decide +kernel

private theorem prime_405659 : Nat.Prime 405659 := by
  apply pocklington_prime 19 405659 2 22 [(18439, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_18439
  · decide +kernel
  · decide +kernel

private theorem prime_411823 : Nat.Prime 411823 := by
  apply pocklington_prime 19 411823 2 18 [(137, 1), (167, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_137
    · exact prime_167
  · decide +kernel
  · decide +kernel

private theorem prime_413267 : Nat.Prime 413267 := by
  apply pocklington_prime 19 413267 2 98 [(4217, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4217
  · decide +kernel
  · decide +kernel

private theorem prime_427877 : Nat.Prime 427877 := by
  apply pocklington_prime 19 427877 2 164 [(2609, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2609
  · decide +kernel
  · decide +kernel

private theorem prime_442243 : Nat.Prime 442243 := by
  apply pocklington_prime 19 442243 2 18 [(79, 1), (311, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_79
    · exact prime_311
  · decide +kernel
  · decide +kernel

private theorem prime_444793 : Nat.Prime 444793 := by
  apply pocklington_prime 19 444793 2 24 [(43, 1), (431, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_43
    · exact prime_431
  · decide +kernel
  · decide +kernel

private theorem prime_450727 : Nat.Prime 450727 := by
  apply pocklington_prime 19 450727 2 258 [(1747, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1747
  · decide +kernel
  · decide +kernel

private theorem prime_481001 : Nat.Prime 481001 := by
  apply pocklington_prime 19 481001 3 104 [(5, 3), (37, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_37
  · decide +kernel
  · decide +kernel

private theorem prime_483127 : Nat.Prime 483127 := by
  apply pocklington_prime 19 483127 2 42 [(11503, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_11503
  · decide +kernel
  · decide +kernel

private theorem prime_491537 : Nat.Prime 491537 := by
  apply pocklington_prime 19 491537 2 496 [(991, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_991
  · decide +kernel
  · decide +kernel

private theorem prime_510683 : Nat.Prime 510683 := by
  apply pocklington_prime 19 510683 2 38 [(89, 1), (151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_89
    · exact prime_151
  · decide +kernel
  · decide +kernel

private theorem prime_511087 : Nat.Prime 511087 := by
  apply pocklington_prime 19 511087 2 618 [(827, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_827
  · decide +kernel
  · decide +kernel

private theorem prime_520363 : Nat.Prime 520363 := by
  apply pocklington_prime 19 520363 2 18 [(28909, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_28909
  · decide +kernel
  · decide +kernel

private theorem prime_525313 : Nat.Prime 525313 := by
  apply pocklington_prime 20 525313 5 513 [(2, 10)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_528559 : Nat.Prime 528559 := by
  apply pocklington_prime 20 528559 2 6 [(88093, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_88093
  · decide +kernel
  · decide +kernel

private theorem prime_568177 : Nat.Prime 568177 := by
  apply pocklington_prime 20 568177 3 336 [(19, 1), (89, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19
    · exact prime_89
  · decide +kernel
  · decide +kernel

private theorem prime_589439 : Nat.Prime 589439 := by
  apply pocklington_prime 20 589439 2 398 [(1481, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1481
  · decide +kernel
  · decide +kernel

private theorem prime_614051 : Nat.Prime 614051 := by
  apply pocklington_prime 20 614051 2 50 [(12281, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_12281
  · decide +kernel
  · decide +kernel

private theorem prime_653651 : Nat.Prime 653651 := by
  apply pocklington_prime 20 653651 2 34 [(5, 2), (769, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_769
  · decide +kernel
  · decide +kernel

private theorem prime_654047 : Nat.Prime 654047 := by
  apply pocklington_prime 20 654047 2 2 [(327023, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_327023
  · decide +kernel
  · decide +kernel

private theorem prime_669863 : Nat.Prime 669863 := by
  apply pocklington_prime 20 669863 2 2 [(334931, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_334931
  · decide +kernel
  · decide +kernel

private theorem prime_674273 : Nat.Prime 674273 := by
  apply pocklington_prime 20 674273 2 608 [(1109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1109
  · decide +kernel
  · decide +kernel

private theorem prime_695377 : Nat.Prime 695377 := by
  apply pocklington_prime 20 695377 5 99 [(2, 4), (439, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_439
  · decide +kernel
  · decide +kernel

private theorem prime_735043 : Nat.Prime 735043 := by
  apply pocklington_prime 20 735043 2 462 [(37, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_37
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_738977 : Nat.Prime 738977 := by
  apply pocklington_prime 20 738977 2 224 [(3299, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3299
  · decide +kernel
  · decide +kernel

private theorem prime_780383 : Nat.Prime 780383 := by
  apply pocklington_prime 20 780383 2 2 [(390191, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_390191
  · decide +kernel
  · decide +kernel

private theorem prime_793187 : Nat.Prime 793187 := by
  apply pocklington_prime 20 793187 2 34 [(41, 1), (569, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_41
    · exact prime_569
  · decide +kernel
  · decide +kernel

private theorem prime_793343 : Nat.Prime 793343 := by
  apply pocklington_prime 20 793343 2 22 [(36061, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_36061
  · decide +kernel
  · decide +kernel

private theorem prime_835759 : Nat.Prime 835759 := by
  apply pocklington_prime 20 835759 2 154 [(3, 4), (67, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_841873 : Nat.Prime 841873 := by
  apply pocklington_prime 20 841873 2 48 [(17539, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_17539
  · decide +kernel
  · decide +kernel

private theorem prime_850457 : Nat.Prime 850457 := by
  apply pocklington_prime 20 850457 2 8 [(106307, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_106307
  · decide +kernel
  · decide +kernel

private theorem prime_858433 : Nat.Prime 858433 := by
  apply pocklington_prime 20 858433 5 51 [(2, 6), (263, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_263
  · decide +kernel
  · decide +kernel

private theorem prime_890237 : Nat.Prime 890237 := by
  apply pocklington_prime 20 890237 3 4 [(457, 1), (487, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_457
    · exact prime_487
  · decide +kernel
  · decide +kernel

private theorem prime_959183 : Nat.Prime 959183 := by
  apply pocklington_prime 20 959183 2 14 [(131, 1), (523, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_131
    · exact prime_523
  · decide +kernel
  · decide +kernel

private theorem prime_980831 : Nat.Prime 980831 := by
  apply pocklington_prime 20 980831 2 430 [(2281, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2281
  · decide +kernel
  · decide +kernel

private theorem prime_1016621 : Nat.Prime 1016621 := by
  apply pocklington_prime 20 1016621 2 220 [(4621, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4621
  · decide +kernel
  · decide +kernel

private theorem prime_1017193 : Nat.Prime 1017193 := by
  apply pocklington_prime 20 1017193 2 264 [(3853, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3853
  · decide +kernel
  · decide +kernel

private theorem prime_1053421 : Nat.Prime 1053421 := by
  apply pocklington_prime 21 1053421 2 60 [(97, 1), (181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_97
    · exact prime_181
  · decide +kernel
  · decide +kernel

private theorem prime_1090217 : Nat.Prime 1090217 := by
  apply pocklington_prime 21 1090217 2 8 [(136277, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_136277
  · decide +kernel
  · decide +kernel

private theorem prime_1348547 : Nat.Prime 1348547 := by
  apply pocklington_prime 21 1348547 2 2 [(674273, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_674273
  · decide +kernel
  · decide +kernel

private theorem prime_1408349 : Nat.Prime 1408349 := by
  apply pocklington_prime 21 1408349 3 68 [(139, 1), (149, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_139
    · exact prime_149
  · decide +kernel
  · decide +kernel

private theorem prime_1449601 : Nat.Prime 1449601 := by
  apply pocklington_prime 21 1449601 7 75 [(2, 7), (151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_151
  · decide +kernel
  · decide +kernel

private theorem prime_1531297 : Nat.Prime 1531297 := by
  apply pocklington_prime 21 1531297 5 117 [(2, 5), (409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_409
  · decide +kernel
  · decide +kernel

private theorem prime_1684409 : Nat.Prime 1684409 := by
  apply pocklington_prime 21 1684409 2 88 [(19141, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_19141
  · decide +kernel
  · decide +kernel

private theorem prime_1802909 : Nat.Prime 1802909 := by
  apply pocklington_prime 21 1802909 2 4 [(450727, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_450727
  · decide +kernel
  · decide +kernel

private theorem prime_1856861 : Nat.Prime 1856861 := by
  apply pocklington_prime 21 1856861 3 20 [(227, 1), (409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_227
    · exact prime_409
  · decide +kernel
  · decide +kernel

private theorem prime_2010971 : Nat.Prime 2010971 := by
  apply pocklington_prime 21 2010971 2 130 [(31, 1), (499, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_31
    · exact prime_499
  · decide +kernel
  · decide +kernel

private theorem prime_2129279 : Nat.Prime 2129279 := by
  apply pocklington_prime 22 2129279 2 2 [(761, 1), (1399, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_761
    · exact prime_1399
  · decide +kernel
  · decide +kernel

private theorem prime_2138657 : Nat.Prime 2138657 := by
  apply pocklington_prime 22 2138657 2 416 [(53, 1), (97, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_53
    · exact prime_97
  · decide +kernel
  · decide +kernel

private theorem prime_2519131 : Nat.Prime 2519131 := by
  apply pocklington_prime 22 2519131 2 30 [(131, 1), (641, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_131
    · exact prime_641
  · decide +kernel
  · decide +kernel

private theorem prime_2582009 : Nat.Prime 2582009 := by
  apply pocklington_prime 22 2582009 3 1144 [(37, 1), (61, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_37
    · exact prime_61
  · decide +kernel
  · decide +kernel

private theorem prime_2606873 : Nat.Prime 2606873 := by
  apply pocklington_prime 22 2606873 2 296 [(8807, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_8807
  · decide +kernel
  · decide +kernel

private theorem prime_2622349 : Nat.Prime 2622349 := by
  apply pocklington_prime 22 2622349 2 108 [(24281, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_24281
  · decide +kernel
  · decide +kernel

private theorem prime_2626753 : Nat.Prime 2626753 := by
  apply pocklington_prime 22 2626753 2 192 [(13681, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_13681
  · decide +kernel
  · decide +kernel

private theorem prime_2820977 : Nat.Prime 2820977 := by
  apply pocklington_prime 22 2820977 2 16 [(157, 1), (1123, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_157
    · exact prime_1123
  · decide +kernel
  · decide +kernel

private theorem prime_2940173 : Nat.Prime 2940173 := by
  apply pocklington_prime 22 2940173 2 4 [(735043, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_735043
  · decide +kernel
  · decide +kernel

private theorem prime_3343037 : Nat.Prime 3343037 := by
  apply pocklington_prime 22 3343037 2 4 [(835759, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_835759
  · decide +kernel
  · decide +kernel

private theorem prime_3456749 : Nat.Prime 3456749 := by
  apply pocklington_prime 22 3456749 3 124 [(61, 1), (457, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_61
    · exact prime_457
  · decide +kernel
  · decide +kernel

private theorem prime_3494467 : Nat.Prime 3494467 := by
  apply pocklington_prime 22 3494467 2 1494 [(2339, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2339
  · decide +kernel
  · decide +kernel

private theorem prime_3618809 : Nat.Prime 3618809 := by
  apply pocklington_prime 22 3618809 2 8 [(463, 1), (977, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_463
    · exact prime_977
  · decide +kernel
  · decide +kernel

private theorem prime_3904249 : Nat.Prime 3904249 := by
  apply pocklington_prime 22 3904249 2 24 [(162677, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_162677
  · decide +kernel
  · decide +kernel

private theorem prime_4037171 : Nat.Prime 4037171 := by
  apply pocklington_prime 22 4037171 2 10 [(403717, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_403717
  · decide +kernel
  · decide +kernel

private theorem prime_4380403 : Nat.Prime 4380403 := by
  apply pocklington_prime 23 4380403 2 78 [(89, 1), (631, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_89
    · exact prime_631
  · decide +kernel
  · decide +kernel

private theorem prime_4703681 : Nat.Prime 4703681 := by
  apply pocklington_prime 23 4703681 2 320 [(14699, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_14699
  · decide +kernel
  · decide +kernel

private theorem prime_5124001 : Nat.Prime 5124001 := by
  apply pocklington_prime 23 5124001 5 672 [(5, 3), (61, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_61
  · decide +kernel
  · decide +kernel

private theorem prime_6030677 : Nat.Prime 6030677 := by
  apply pocklington_prime 23 6030677 2 76 [(73, 1), (1087, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_73
    · exact prime_1087
  · decide +kernel
  · decide +kernel

private theorem prime_6131641 : Nat.Prime 6131641 := by
  apply pocklington_prime 23 6131641 2 120 [(37, 1), (1381, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_37
    · exact prime_1381
  · decide +kernel
  · decide +kernel

private theorem prime_6312301 : Nat.Prime 6312301 := by
  apply pocklington_prime 23 6312301 3 300 [(53, 1), (397, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_53
    · exact prime_397
  · decide +kernel
  · decide +kernel

private theorem prime_6603299 : Nat.Prime 6603299 := by
  apply pocklington_prime 23 6603299 2 494 [(13367, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_13367
  · decide +kernel
  · decide +kernel

private theorem prime_7435807 : Nat.Prime 7435807 := by
  apply pocklington_prime 23 7435807 2 42 [(177043, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_177043
  · decide +kernel
  · decide +kernel

private theorem prime_7807049 : Nat.Prime 7807049 := by
  apply pocklington_prime 23 7807049 3 1304 [(5987, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_5987
  · decide +kernel
  · decide +kernel

private theorem prime_8358421 : Nat.Prime 8358421 := by
  apply pocklington_prime 23 8358421 2 60 [(7, 2), (2843, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7
    · exact prime_2843
  · decide +kernel
  · decide +kernel

private theorem prime_8465183 : Nat.Prime 8465183 := by
  apply pocklington_prime 24 8465183 2 1474 [(5743, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_5743
  · decide +kernel
  · decide +kernel

private theorem prime_8468437 : Nat.Prime 8468437 := by
  apply pocklington_prime 24 8468437 3 1668 [(5077, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_5077
  · decide +kernel
  · decide +kernel

private theorem prime_8627447 : Nat.Prime 8627447 := by
  apply pocklington_prime 24 8627447 2 106 [(199, 1), (409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_199
    · exact prime_409
  · decide +kernel
  · decide +kernel

private theorem prime_9050563 : Nat.Prime 9050563 := by
  apply pocklington_prime 24 9050563 2 918 [(9859, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_9859
  · decide +kernel
  · decide +kernel

private theorem prime_9283801 : Nat.Prime 9283801 := by
  apply pocklington_prime 24 9283801 2 600 [(15473, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_15473
  · decide +kernel
  · decide +kernel

private theorem prime_9702247 : Nat.Prime 9702247 := by
  apply pocklington_prime 24 9702247 2 534 [(18169, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_18169
  · decide +kernel
  · decide +kernel

private theorem prime_10219357 : Nat.Prime 10219357 := by
  apply pocklington_prime 24 10219357 3 252 [(107, 1), (379, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_107
    · exact prime_379
  · decide +kernel
  · decide +kernel

private theorem prime_12308579 : Nat.Prime 12308579 := by
  apply pocklington_prime 24 12308579 2 1462 [(8419, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_8419
  · decide +kernel
  · decide +kernel

private theorem prime_12828649 : Nat.Prime 12828649 := by
  apply pocklington_prime 24 12828649 3 3192 [(4019, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4019
  · decide +kernel
  · decide +kernel

private theorem prime_15152453 : Nat.Prime 15152453 := by
  apply pocklington_prime 24 15152453 3 1148 [(67, 1), (197, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_67
    · exact prime_197
  · decide +kernel
  · decide +kernel

private theorem prime_15642727 : Nat.Prime 15642727 := by
  apply pocklington_prime 24 15642727 2 66 [(237011, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_237011
  · decide +kernel
  · decide +kernel

private theorem prime_15767761 : Nat.Prime 15767761 := by
  apply pocklington_prime 24 15767761 2 240 [(65699, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_65699
  · decide +kernel
  · decide +kernel

private theorem prime_17852677 : Nat.Prime 17852677 := by
  apply pocklington_prime 25 17852677 2 12 [(691, 1), (2153, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_691
    · exact prime_2153
  · decide +kernel
  · decide +kernel

private theorem prime_18017897 : Nat.Prime 18017897 := by
  apply pocklington_prime 25 18017897 2 104 [(173249, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_173249
  · decide +kernel
  · decide +kernel

private theorem prime_18384589 : Nat.Prime 18384589 := by
  apply pocklington_prime 25 18384589 2 36 [(510683, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_510683
  · decide +kernel
  · decide +kernel

private theorem prime_22107427 : Nat.Prime 22107427 := by
  apply pocklington_prime 25 22107427 2 222 [(11, 2), (823, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_11
    · exact prime_823
  · decide +kernel
  · decide +kernel

private theorem prime_26970941 : Nat.Prime 26970941 := by
  apply pocklington_prime 25 26970941 2 20 [(1348547, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1348547
  · decide +kernel
  · decide +kernel

private theorem prime_29293597 : Nat.Prime 29293597 := by
  apply pocklington_prime 25 29293597 2 3132 [(47, 1), (199, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_47
    · exact prime_199
  · decide +kernel
  · decide +kernel

private theorem prime_30492997 : Nat.Prime 30492997 := by
  apply pocklington_prime 25 30492997 2 3372 [(9043, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_9043
  · decide +kernel
  · decide +kernel

private theorem prime_31142213 : Nat.Prime 31142213 := by
  apply pocklington_prime 25 31142213 3 1684 [(18493, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_18493
  · decide +kernel
  · decide +kernel

private theorem prime_31146449 : Nat.Prime 31146449 := by
  apply pocklington_prime 25 31146449 2 272 [(43, 1), (2663, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_43
    · exact prime_2663
  · decide +kernel
  · decide +kernel

private theorem prime_36493619 : Nat.Prime 36493619 := by
  apply pocklington_prime 26 36493619 2 518 [(70451, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_70451
  · decide +kernel
  · decide +kernel

private theorem prime_42773141 : Nat.Prime 42773141 := by
  apply pocklington_prime 26 42773141 2 20 [(2138657, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2138657
  · decide +kernel
  · decide +kernel

private theorem prime_42875177 : Nat.Prime 42875177 := by
  apply pocklington_prime 26 42875177 3 328 [(67, 1), (1951, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_67
    · exact prime_1951
  · decide +kernel
  · decide +kernel

private theorem prime_44691071 : Nat.Prime 44691071 := by
  apply pocklington_prime 26 44691071 2 230 [(194309, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_194309
  · decide +kernel
  · decide +kernel

private theorem prime_46475941 : Nat.Prime 46475941 := by
  apply pocklington_prime 26 46475941 3 420 [(239, 1), (463, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_239
    · exact prime_463
  · decide +kernel
  · decide +kernel

private theorem prime_50512381 : Nat.Prime 50512381 := by
  apply pocklington_prime 26 50512381 2 60 [(841873, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_841873
  · decide +kernel
  · decide +kernel

private theorem prime_53090113 : Nat.Prime 53090113 := by
  apply pocklington_prime 26 53090113 2 192 [(113, 1), (2447, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_113
    · exact prime_2447
  · decide +kernel
  · decide +kernel

private theorem prime_53557417 : Nat.Prime 53557417 := by
  apply pocklington_prime 26 53557417 2 2376 [(22541, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_22541
  · decide +kernel
  · decide +kernel

private theorem prime_56930777 : Nat.Prime 56930777 := by
  apply pocklington_prime 26 56930777 2 56 [(1016621, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1016621
  · decide +kernel
  · decide +kernel

private theorem prime_57046553 : Nat.Prime 57046553 := by
  apply pocklington_prime 26 57046553 2 344 [(165833, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_165833
  · decide +kernel
  · decide +kernel

private theorem prime_57461741 : Nat.Prime 57461741 := by
  apply pocklington_prime 26 57461741 2 5180 [(11093, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_11093
  · decide +kernel
  · decide +kernel

private theorem prime_65187151 : Nat.Prime 65187151 := by
  apply pocklington_prime 26 65187151 2 150 [(7, 4), (181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7
    · exact prime_181
  · decide +kernel
  · decide +kernel

private theorem prime_66471901 : Nat.Prime 66471901 := by
  apply pocklington_prime 26 66471901 2 3300 [(20143, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_20143
  · decide +kernel
  · decide +kernel

private theorem prime_72118729 : Nat.Prime 72118729 := by
  apply pocklington_prime 27 72118729 3 2376 [(127, 1), (239, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_127
    · exact prime_239
  · decide +kernel
  · decide +kernel

private theorem prime_85748461 : Nat.Prime 85748461 := by
  apply pocklington_prime 27 85748461 2 420 [(204163, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_204163
  · decide +kernel
  · decide +kernel

private theorem prime_88429709 : Nat.Prime 88429709 := by
  apply pocklington_prime 27 88429709 2 4 [(22107427, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_22107427
  · decide +kernel
  · decide +kernel

private theorem prime_94073621 : Nat.Prime 94073621 := by
  apply pocklington_prime 27 94073621 2 20 [(4703681, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4703681
  · decide +kernel
  · decide +kernel

private theorem prime_101017249 : Nat.Prime 101017249 := by
  apply pocklington_prime 27 101017249 2 96 [(263, 1), (4001, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_263
    · exact prime_4001
  · decide +kernel
  · decide +kernel

private theorem prime_114389497 : Nat.Prime 114389497 := by
  apply pocklington_prime 27 114389497 3 3848 [(3, 4), (367, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_367
  · decide +kernel
  · decide +kernel

private theorem prime_114923483 : Nat.Prime 114923483 := by
  apply pocklington_prime 27 114923483 2 2 [(57461741, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_57461741
  · decide +kernel
  · decide +kernel

private theorem prime_114981067 : Nat.Prime 114981067 := by
  apply pocklington_prime 27 114981067 2 54 [(2129279, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2129279
  · decide +kernel
  · decide +kernel

private theorem prime_121971989 : Nat.Prime 121971989 := by
  apply pocklington_prime 27 121971989 2 4 [(30492997, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_30492997
  · decide +kernel
  · decide +kernel

private theorem prime_124347733 : Nat.Prime 124347733 := by
  apply pocklington_prime 27 124347733 3 1524 [(139, 1), (587, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_139
    · exact prime_587
  · decide +kernel
  · decide +kernel

private theorem prime_132724087 : Nat.Prime 132724087 := by
  apply pocklington_prime 27 132724087 2 66 [(2010971, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2010971
  · decide +kernel
  · decide +kernel

private theorem prime_133257673 : Nat.Prime 133257673 := by
  apply pocklington_prime 27 133257673 2 4392 [(30341, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_30341
  · decide +kernel
  · decide +kernel

private theorem prime_136319461 : Nat.Prime 136319461 := by
  apply pocklington_prime 28 136319461 2 2580 [(52837, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_52837
  · decide +kernel
  · decide +kernel

private theorem prime_140385293 : Nat.Prime 140385293 := by
  apply pocklington_prime 28 140385293 3 412 [(127, 1), (2683, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_127
    · exact prime_2683
  · decide +kernel
  · decide +kernel

private theorem prime_155235953 : Nat.Prime 155235953 := by
  apply pocklington_prime 28 155235953 2 16 [(9702247, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_9702247
  · decide +kernel
  · decide +kernel

private theorem prime_160850603 : Nat.Prime 160850603 := by
  apply pocklington_prime 28 160850603 2 22 [(2689, 1), (2719, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2689
    · exact prime_2719
  · decide +kernel
  · decide +kernel

private theorem prime_178526771 : Nat.Prime 178526771 := by
  apply pocklington_prime 28 178526771 2 10 [(17852677, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_17852677
  · decide +kernel
  · decide +kernel

private theorem prime_184481113 : Nat.Prime 184481113 := by
  apply pocklington_prime 28 184481113 3 888 [(83, 1), (2503, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_83
    · exact prime_2503
  · decide +kernel
  · decide +kernel

private theorem prime_186945139 : Nat.Prime 186945139 := by
  apply pocklington_prime 28 186945139 2 54 [(1277, 1), (2711, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1277
    · exact prime_2711
  · decide +kernel
  · decide +kernel

private theorem prime_197429461 : Nat.Prime 197429461 := by
  apply pocklington_prime 28 197429461 2 11820 [(16703, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_16703
  · decide +kernel
  · decide +kernel

private theorem prime_198385093 : Nat.Prime 198385093 := by
  apply pocklington_prime 28 198385093 2 7884 [(25163, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_25163
  · decide +kernel
  · decide +kernel

private theorem prime_231351193 : Nat.Prime 231351193 := by
  apply pocklington_prime 28 231351193 2 2952 [(109, 1), (719, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_109
    · exact prime_719
  · decide +kernel
  · decide +kernel

private theorem prime_231769777 : Nat.Prime 231769777 := by
  apply pocklington_prime 28 231769777 3 12432 [(103, 1), (181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_103
    · exact prime_181
  · decide +kernel
  · decide +kernel

private theorem prime_243246089 : Nat.Prime 243246089 := by
  apply pocklington_prime 28 243246089 2 248 [(980831, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_980831
  · decide +kernel
  · decide +kernel

private theorem prime_250283633 : Nat.Prime 250283633 := by
  apply pocklington_prime 28 250283633 2 16 [(15642727, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_15642727
  · decide +kernel
  · decide +kernel

private theorem prime_254977871 : Nat.Prime 254977871 := by
  apply pocklington_prime 28 254977871 2 490 [(520363, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_520363
  · decide +kernel
  · decide +kernel

private theorem prime_394936781 : Nat.Prime 394936781 := by
  apply pocklington_prime 29 394936781 2 140 [(2820977, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2820977
  · decide +kernel
  · decide +kernel

private theorem prime_400699669 : Nat.Prime 400699669 := by
  apply pocklington_prime 29 400699669 2 12 [(2311, 1), (14449, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2311
    · exact prime_14449
  · decide +kernel
  · decide +kernel

private theorem prime_404068997 : Nat.Prime 404068997 := by
  apply pocklington_prime 29 404068997 2 4 [(101017249, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_101017249
  · decide +kernel
  · decide +kernel

private theorem prime_417110017 : Nat.Prime 417110017 := by
  apply pocklington_prime 29 417110017 5 87 [(2, 11), (2341, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_2341
  · decide +kernel
  · decide +kernel

private theorem prime_480391601 : Nat.Prime 480391601 := by
  apply pocklington_prime 29 480391601 2 5200 [(92383, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_92383
  · decide +kernel
  · decide +kernel

private theorem prime_528316097 : Nat.Prime 528316097 := by
  apply pocklington_prime 29 528316097 3 3619 [(2, 6), (2281, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_2281
  · decide +kernel
  · decide +kernel

private theorem prime_530020063 : Nat.Prime 530020063 := by
  apply pocklington_prime 29 530020063 2 2574 [(205913, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_205913
  · decide +kernel
  · decide +kernel

private theorem prime_530901131 : Nat.Prime 530901131 := by
  apply pocklington_prime 29 530901131 2 10 [(53090113, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_53090113
  · decide +kernel
  · decide +kernel

private theorem prime_548186629 : Nat.Prime 548186629 := by
  apply pocklington_prime 30 548186629 2 1452 [(223, 1), (1693, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_223
    · exact prime_1693
  · decide +kernel
  · decide +kernel

private theorem prime_579675583 : Nat.Prime 579675583 := by
  apply pocklington_prime 30 579675583 2 54 [(491, 1), (21863, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_491
    · exact prime_21863
  · decide +kernel
  · decide +kernel

private theorem prime_580300709 : Nat.Prime 580300709 := by
  apply pocklington_prime 30 580300709 2 676 [(858433, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_858433
  · decide +kernel
  · decide +kernel

private theorem prime_596304479 : Nat.Prime 596304479 := by
  apply pocklington_prime 30 596304479 2 2618 [(43, 1), (5297, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_43
    · exact prime_5297
  · decide +kernel
  · decide +kernel

private theorem prime_611876101 : Nat.Prime 611876101 := by
  apply pocklington_prime 30 611876101 2 3300 [(157, 1), (1181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_157
    · exact prime_1181
  · decide +kernel
  · decide +kernel

private theorem prime_707437673 : Nat.Prime 707437673 := by
  apply pocklington_prime 30 707437673 2 8 [(88429709, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_88429709
  · decide +kernel
  · decide +kernel

private theorem prime_852558943 : Nat.Prime 852558943 := by
  apply pocklington_prime 30 852558943 2 102 [(8358421, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_8358421
  · decide +kernel
  · decide +kernel

private theorem prime_923473501 : Nat.Prime 923473501 := by
  apply pocklington_prime 30 923473501 2 1500 [(761, 1), (809, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_761
    · exact prime_809
  · decide +kernel
  · decide +kernel

private theorem prime_984686321 : Nat.Prime 984686321 := by
  apply pocklington_prime 30 984686321 2 80 [(12308579, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_12308579
  · decide +kernel
  · decide +kernel

private theorem prime_1045000991 : Nat.Prime 1045000991 := by
  apply pocklington_prime 30 1045000991 2 4070 [(256757, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_256757
  · decide +kernel
  · decide +kernel

private theorem prime_1049454611 : Nat.Prime 1049454611 := by
  apply pocklington_prime 30 1049454611 2 290 [(3618809, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3618809
  · decide +kernel
  · decide +kernel

private theorem prime_1061802263 : Nat.Prime 1061802263 := by
  apply pocklington_prime 30 1061802263 2 2 [(530901131, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_530901131
  · decide +kernel
  · decide +kernel

private theorem prime_1071160627 : Nat.Prime 1071160627 := by
  apply pocklington_prime 30 1071160627 2 6 [(178526771, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_178526771
  · decide +kernel
  · decide +kernel

private theorem prime_1128074111 : Nat.Prime 1128074111 := by
  apply pocklington_prime 31 1128074111 2 730 [(89, 1), (97, 1), (179, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_89
    · exact prime_97
    · exact prime_179
  · decide +kernel
  · decide +kernel

private theorem prime_1265955751 : Nat.Prime 1265955751 := by
  apply pocklington_prime 31 1265955751 7 1026 [(5, 3), (9871, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_9871
  · decide +kernel
  · decide +kernel

private theorem prime_1348559743 : Nat.Prime 1348559743 := by
  apply pocklington_prime 31 1348559743 2 14646 [(92077, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_92077
  · decide +kernel
  · decide +kernel

private theorem prime_1396227421 : Nat.Prime 1396227421 := by
  apply pocklington_prime 31 1396227421 2 28980 [(48179, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_48179
  · decide +kernel
  · decide +kernel

private theorem prime_1398353017 : Nat.Prime 1398353017 := by
  apply pocklington_prime 31 1398353017 3 3624 [(385859, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_385859
  · decide +kernel
  · decide +kernel

private theorem prime_1414875347 : Nat.Prime 1414875347 := by
  apply pocklington_prime 31 1414875347 2 2 [(707437673, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_707437673
  · decide +kernel
  · decide +kernel

private theorem prime_1440955739 : Nat.Prime 1440955739 := by
  apply pocklington_prime 31 1440955739 2 22966 [(62743, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_62743
  · decide +kernel
  · decide +kernel

private theorem prime_1445711081 : Nat.Prime 1445711081 := by
  apply pocklington_prime 31 1445711081 2 440 [(1423, 1), (2309, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1423
    · exact prime_2309
  · decide +kernel
  · decide +kernel

private theorem prime_1463663869 : Nat.Prime 1463663869 := by
  apply pocklington_prime 31 1463663869 2 12 [(121971989, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_121971989
  · decide +kernel
  · decide +kernel

private theorem prime_1672198343 : Nat.Prime 1672198343 := by
  apply pocklington_prime 31 1672198343 2 62 [(26970941, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_26970941
  · decide +kernel
  · decide +kernel

private theorem prime_1715373901 : Nat.Prime 1715373901 := by
  apply pocklington_prime 31 1715373901 2 900 [(101, 1), (113, 1), (167, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_101
    · exact prime_113
    · exact prime_167
  · decide +kernel
  · decide +kernel

private theorem prime_1798593521 : Nat.Prime 1798593521 := by
  apply pocklington_prime 31 1798593521 2 15280 [(117709, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_117709
  · decide +kernel
  · decide +kernel

private theorem prime_1833137003 : Nat.Prime 1833137003 := by
  apply pocklington_prime 31 1833137003 2 21974 [(83423, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_83423
  · decide +kernel
  · decide +kernel

private theorem prime_2076029377 : Nat.Prime 2076029377 := by
  apply pocklington_prime 31 2076029377 2 3648 [(127, 1), (4481, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_127
    · exact prime_4481
  · decide +kernel
  · decide +kernel

private theorem prime_2106655907 : Nat.Prime 2106655907 := by
  apply pocklington_prime 31 2106655907 2 802 [(2626753, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2626753
  · decide +kernel
  · decide +kernel

private theorem prime_2120080253 : Nat.Prime 2120080253 := by
  apply pocklington_prime 31 2120080253 2 4 [(530020063, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_530020063
  · decide +kernel
  · decide +kernel

private theorem prime_2141896927 : Nat.Prime 2141896927 := by
  apply pocklington_prime 31 2141896927 2 78 [(2621, 1), (10477, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2621
    · exact prime_10477
  · decide +kernel
  · decide +kernel

private theorem prime_2559066073 : Nat.Prime 2559066073 := by
  apply pocklington_prime 32 2559066073 3 30552 [(83761, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_83761
  · decide +kernel
  · decide +kernel

private theorem prime_2776700501 : Nat.Prime 2776700501 := by
  apply pocklington_prime 32 2776700501 2 3500 [(793343, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_793343
  · decide +kernel
  · decide +kernel

private theorem prime_2790467761 : Nat.Prime 2790467761 := by
  apply pocklington_prime 32 2790467761 3 24720 [(157, 1), (719, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_157
    · exact prime_719
  · decide +kernel
  · decide +kernel

private theorem prime_2920693541 : Nat.Prime 2920693541 := by
  apply pocklington_prime 32 2920693541 3 5540 [(409, 1), (1289, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_409
    · exact prime_1289
  · decide +kernel
  · decide +kernel

private theorem prime_2976244409 : Nat.Prime 2976244409 := by
  apply pocklington_prime 32 2976244409 2 8 [(13757, 1), (27043, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_13757
    · exact prime_27043
  · decide +kernel
  · decide +kernel

private theorem prime_3457679737 : Nat.Prime 3457679737 := by
  apply pocklington_prime 32 3457679737 3 3192 [(31, 1), (83, 1), (421, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_31
    · exact prime_83
    · exact prime_421
  · decide +kernel
  · decide +kernel

private theorem prime_3482715191 : Nat.Prime 3482715191 := by
  apply pocklington_prime 32 3482715191 2 10 [(17509, 1), (19891, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_17509
    · exact prime_19891
  · decide +kernel
  · decide +kernel

private theorem prime_3596696359 : Nat.Prime 3596696359 := by
  apply pocklington_prime 32 3596696359 2 8058 [(157, 1), (2843, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_157
    · exact prime_2843
  · decide +kernel
  · decide +kernel

private theorem prime_3604799537 : Nat.Prime 3604799537 := by
  apply pocklington_prime 32 3604799537 3 6448 [(191, 1), (2927, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_191
    · exact prime_2927
  · decide +kernel
  · decide +kernel

private theorem prime_3639296327 : Nat.Prime 3639296327 := by
  apply pocklington_prime 32 3639296327 2 8182 [(444793, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_444793
  · decide +kernel
  · decide +kernel

private theorem prime_4178216477 : Nat.Prime 4178216477 := by
  apply pocklington_prime 32 4178216477 2 196 [(1523, 1), (13997, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1523
    · exact prime_13997
  · decide +kernel
  · decide +kernel

private theorem prime_4826612561 : Nat.Prime 4826612561 := by
  apply pocklington_prime 33 4826612561 3 10640 [(11, 2), (23, 1), (163, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_11
    · exact prime_23
    · exact prime_163
  · decide +kernel
  · decide +kernel

private theorem prime_5234036659 : Nat.Prime 5234036659 := by
  apply pocklington_prime 33 5234036659 2 1182 [(857, 1), (5167, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_857
    · exact prime_5167
  · decide +kernel
  · decide +kernel

private theorem prime_5442059869 : Nat.Prime 5442059869 := by
  apply pocklington_prime 33 5442059869 3 35364 [(153887, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_153887
  · decide +kernel
  · decide +kernel

private theorem prime_6303162421 : Nat.Prime 6303162421 := by
  apply pocklington_prime 33 6303162421 2 7820 [(3, 5), (31, 1), (107, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_3
    · exact prime_31
    · exact prime_107
  · decide +kernel
  · decide +kernel

private theorem prime_7508508991 : Nat.Prime 7508508991 := by
  apply pocklington_prime 33 7508508991 2 30 [(250283633, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_250283633
  · decide +kernel
  · decide +kernel

private theorem prime_8158354429 : Nat.Prime 8158354429 := by
  apply pocklington_prime 33 8158354429 3 5628 [(1449601, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1449601
  · decide +kernel
  · decide +kernel

private theorem prime_10156418549 : Nat.Prime 10156418549 := by
  apply pocklington_prime 34 10156418549 2 628 [(3221, 1), (5021, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3221
    · exact prime_5021
  · decide +kernel
  · decide +kernel

private theorem prime_10733480623 : Nat.Prime 10733480623 := by
  apply pocklington_prime 34 10733480623 2 18 [(596304479, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_596304479
  · decide +kernel
  · decide +kernel

private theorem prime_10766305061 : Nat.Prime 10766305061 := by
  apply pocklington_prime 34 10766305061 2 3220 [(1249, 1), (2677, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1249
    · exact prime_2677
  · decide +kernel
  · decide +kernel

private theorem prime_10804306087 : Nat.Prime 10804306087 := by
  apply pocklington_prime 34 10804306087 2 126 [(85748461, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_85748461
  · decide +kernel
  · decide +kernel

private theorem prime_10856405213 : Nat.Prime 10856405213 := by
  apply pocklington_prime 34 10856405213 3 4484 [(373, 1), (6491, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_373
    · exact prime_6491
  · decide +kernel
  · decide +kernel

private theorem prime_11319002777 : Nat.Prime 11319002777 := by
  apply pocklington_prime 34 11319002777 2 8 [(1414875347, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1414875347
  · decide +kernel
  · decide +kernel

private theorem prime_12602882023 : Nat.Prime 12602882023 := by
  apply pocklington_prime 34 12602882023 2 282 [(44691071, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_44691071
  · decide +kernel
  · decide +kernel

private theorem prime_12606615239 : Nat.Prime 12606615239 := by
  apply pocklington_prime 34 12606615239 2 2254 [(107, 1), (167, 1), (313, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_107
    · exact prime_167
    · exact prime_313
  · decide +kernel
  · decide +kernel

private theorem prime_15081155197 : Nat.Prime 15081155197 := by
  apply pocklington_prime 34 15081155197 2 29508 [(511087, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_511087
  · decide +kernel
  · decide +kernel

private theorem prime_15736774913 : Nat.Prime 15736774913 := by
  apply pocklington_prime 34 15736774913 3 35584 [(442243, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_442243
  · decide +kernel
  · decide +kernel

private theorem prime_16694937341 : Nat.Prime 16694937341 := by
  apply pocklington_prime 34 16694937341 3 9260 [(1802909, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1802909
  · decide +kernel
  · decide +kernel

private theorem prime_16972160017 : Nat.Prime 16972160017 := by
  apply pocklington_prime 34 16972160017 2 336 [(50512381, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_50512381
  · decide +kernel
  · decide +kernel

private theorem prime_17142571871 : Nat.Prime 17142571871 := by
  apply pocklington_prime 34 17142571871 2 26210 [(654047, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_654047
  · decide +kernel
  · decide +kernel

private theorem prime_18171481333 : Nat.Prime 18171481333 := by
  apply pocklington_prime 35 18171481333 2 23412 [(881, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_881
  · decide +kernel
  · decide +kernel

private theorem prime_19693726421 : Nat.Prime 19693726421 := by
  apply pocklington_prime 35 19693726421 2 20 [(984686321, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_984686321
  · decide +kernel
  · decide +kernel

private theorem prime_21532610123 : Nat.Prime 21532610123 := by
  apply pocklington_prime 35 21532610123 2 2 [(10766305061, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_10766305061
  · decide +kernel
  · decide +kernel

private theorem prime_21540339941 : Nat.Prime 21540339941 := by
  apply pocklington_prime 35 21540339941 2 2380 [(9050563, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_9050563
  · decide +kernel
  · decide +kernel

private theorem prime_22161747493 : Nat.Prime 22161747493 := by
  apply pocklington_prime 35 22161747493 2 33084 [(669863, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_669863
  · decide +kernel
  · decide +kernel

private theorem prime_22850839129 : Nat.Prime 22850839129 := by
  apply pocklington_prime 35 22850839129 2 312 [(2333, 1), (31393, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2333
    · exact prime_31393
  · decide +kernel
  · decide +kernel

private theorem prime_26947078831 : Nat.Prime 26947078831 := by
  apply pocklington_prime 35 26947078831 2 630 [(42773141, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_42773141
  · decide +kernel
  · decide +kernel

private theorem prime_35488813859 : Nat.Prime 35488813859 := by
  apply pocklington_prime 36 35488813859 2 58 [(611876101, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_611876101
  · decide +kernel
  · decide +kernel

private theorem prime_36162348491 : Nat.Prime 36162348491 := by
  apply pocklington_prime 36 36162348491 2 6290 [(47, 1), (122323, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_47
    · exact prime_122323
  · decide +kernel
  · decide +kernel

private theorem prime_51496945757 : Nat.Prime 51496945757 := by
  apply pocklington_prime 36 51496945757 2 388 [(132724087, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_132724087
  · decide +kernel
  · decide +kernel

private theorem prime_54994615633 : Nat.Prime 54994615633 := by
  apply pocklington_prime 36 54994615633 3 14256 [(157, 1), (24571, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_157
    · exact prime_24571
  · decide +kernel
  · decide +kernel

private theorem prime_60324620789 : Nat.Prime 60324620789 := by
  apply pocklington_prime 36 60324620789 2 4 [(15081155197, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_15081155197
  · decide +kernel
  · decide +kernel

private theorem prime_61941520273 : Nat.Prime 61941520273 := by
  apply pocklington_prime 36 61941520273 3 6672 [(9283801, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_9283801
  · decide +kernel
  · decide +kernel

private theorem prime_70290725429 : Nat.Prime 70290725429 := by
  apply pocklington_prime 37 70290725429 3 82852 [(397, 1), (2137, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_397
    · exact prime_2137
  · decide +kernel
  · decide +kernel

private theorem prime_75207896587 : Nat.Prime 75207896587 := by
  apply pocklington_prime 37 75207896587 2 18 [(4178216477, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4178216477
  · decide +kernel
  · decide +kernel

private theorem prime_75983172799 : Nat.Prime 75983172799 := by
  apply pocklington_prime 37 75983172799 2 78 [(11161, 1), (87281, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_11161
    · exact prime_87281
  · decide +kernel
  · decide +kernel

private theorem prime_90552022217 : Nat.Prime 90552022217 := by
  apply pocklington_prime 37 90552022217 2 8 [(11319002777, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_11319002777
  · decide +kernel
  · decide +kernel

private theorem prime_104038692997 : Nat.Prime 104038692997 := by
  apply pocklington_prime 37 104038692997 3 1596 [(65187151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_65187151
  · decide +kernel
  · decide +kernel

private theorem prime_117955793453 : Nat.Prime 117955793453 := by
  apply pocklington_prime 37 117955793453 3 70028 [(1684409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1684409
  · decide +kernel
  · decide +kernel

private theorem prime_120683192093 : Nat.Prime 120683192093 := by
  apply pocklington_prime 37 120683192093 2 249796 [(483127, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_483127
  · decide +kernel
  · decide +kernel

private theorem prime_149123563093 : Nat.Prime 149123563093 := by
  apply pocklington_prime 38 149123563093 2 57204 [(2606873, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2606873
  · decide +kernel
  · decide +kernel

private theorem prime_150554282629 : Nat.Prime 150554282629 := by
  apply pocklington_prime 38 150554282629 3 100092 [(757, 1), (1987, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_757
    · exact prime_1987
  · decide +kernel
  · decide +kernel

private theorem prime_168007642969 : Nat.Prime 168007642969 := by
  apply pocklington_prime 38 168007642969 3 43032 [(3904249, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3904249
  · decide +kernel
  · decide +kernel

private theorem prime_171735689969 : Nat.Prime 171735689969 := by
  apply pocklington_prime 38 171735689969 2 16 [(10733480623, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_10733480623
  · decide +kernel
  · decide +kernel

private theorem prime_206430494819 : Nat.Prime 206430494819 := by
  apply pocklington_prime 38 206430494819 2 12638 [(2731, 1), (5981, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2731
    · exact prime_5981
  · decide +kernel
  · decide +kernel

private theorem prime_275415303169 : Nat.Prime 275415303169 := by
  apply pocklington_prime 39 275415303169 7 1539 [(2, 10), (174763, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_174763
  · decide +kernel
  · decide +kernel

private theorem prime_309754302659 : Nat.Prime 309754302659 := by
  apply pocklington_prime 39 309754302659 2 396926 [(780383, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_780383
  · decide +kernel
  · decide +kernel

private theorem prime_329778040451 : Nat.Prime 329778040451 := by
  apply pocklington_prime 39 329778040451 2 44350 [(7435807, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_7435807
  · decide +kernel
  · decide +kernel

private theorem prime_342817862449 : Nat.Prime 342817862449 := by
  apply pocklington_prime 39 342817862449 2 7536 [(19, 2), (126013, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19
    · exact prime_126013
  · decide +kernel
  · decide +kernel

private theorem prime_343471379939 : Nat.Prime 343471379939 := by
  apply pocklington_prime 39 343471379939 2 2 [(171735689969, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_171735689969
  · decide +kernel
  · decide +kernel

private theorem prime_366610091359 : Nat.Prime 366610091359 := by
  apply pocklington_prime 39 366610091359 2 180894 [(181, 1), (11197, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_181
    · exact prime_11197
  · decide +kernel
  · decide +kernel

private theorem prime_368140581013 : Nat.Prime 368140581013 := by
  apply pocklington_prime 39 368140581013 3 732 [(12973, 1), (38767, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_12973
    · exact prime_38767
  · decide +kernel
  · decide +kernel

private theorem prime_421345840459 : Nat.Prime 421345840459 := by
  apply pocklington_prime 39 421345840459 2 7386 [(57046553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_57046553
  · decide +kernel
  · decide +kernel

private theorem prime_426491518463 : Nat.Prime 426491518463 := by
  apply pocklington_prime 39 426491518463 2 206 [(9631, 1), (214967, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_9631
    · exact prime_214967
  · decide +kernel
  · decide +kernel

private theorem prime_480213946879 : Nat.Prime 480213946879 := by
  apply pocklington_prime 39 480213946879 2 564654 [(850457, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_850457
  · decide +kernel
  · decide +kernel

private theorem prime_492717674609 : Nat.Prime 492717674609 := by
  apply pocklington_prime 39 492717674609 3 16592 [(139, 1), (213641, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_139
    · exact prime_213641
  · decide +kernel
  · decide +kernel

private theorem prime_514579878479 : Nat.Prime 514579878479 := by
  apply pocklington_prime 39 514579878479 2 974 [(528316097, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_528316097
  · decide +kernel
  · decide +kernel

private theorem prime_549110904253 : Nat.Prime 549110904253 := by
  apply pocklington_prime 39 549110904253 2 29868 [(18384589, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_18384589
  · decide +kernel
  · decide +kernel

private theorem prime_664852424791 : Nat.Prime 664852424791 := by
  apply pocklington_prime 40 664852424791 2 30 [(22161747493, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_22161747493
  · decide +kernel
  · decide +kernel

private theorem prime_667055378149 : Nat.Prime 667055378149 := by
  apply pocklington_prime 40 667055378149 3 183732 [(1049, 1), (3461, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1049
    · exact prime_3461
  · decide +kernel
  · decide +kernel

private theorem prime_810918971029 : Nat.Prime 810918971029 := by
  apply pocklington_prime 40 810918971029 2 108 [(7508508991, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_7508508991
  · decide +kernel
  · decide +kernel

private theorem prime_1260132285751 : Nat.Prime 1260132285751 := by
  apply pocklington_prime 41 1260132285751 2 191958 [(5, 3), (52517, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_52517
  · decide +kernel
  · decide +kernel

private theorem prime_1461900225967 : Nat.Prime 1461900225967 := by
  apply pocklington_prime 41 1461900225967 2 222 [(19469, 1), (338237, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19469
    · exact prime_338237
  · decide +kernel
  · decide +kernel

private theorem prime_1542530589829 : Nat.Prime 1542530589829 := by
  apply pocklington_prime 41 1542530589829 3 1884 [(751, 1), (1090217, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_751
    · exact prime_1090217
  · decide +kernel
  · decide +kernel

private theorem prime_1689680011717 : Nat.Prime 1689680011717 := by
  apply pocklington_prime 41 1689680011717 2 8604 [(617, 1), (318287, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_617
    · exact prime_318287
  · decide +kernel
  · decide +kernel

private theorem prime_1811040444341 : Nat.Prime 1811040444341 := by
  apply pocklington_prime 41 1811040444341 2 20 [(90552022217, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_90552022217
  · decide +kernel
  · decide +kernel

private theorem prime_1844739406897 : Nat.Prime 1844739406897 := by
  apply pocklington_prime 41 1844739406897 2 278832 [(1249, 1), (5297, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1249
    · exact prime_5297
  · decide +kernel
  · decide +kernel

private theorem prime_2025091515497 : Nat.Prime 2025091515497 := by
  apply pocklington_prime 41 2025091515497 2 56 [(36162348491, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_36162348491
  · decide +kernel
  · decide +kernel

private theorem prime_2047414159157 : Nat.Prime 2047414159157 := by
  apply pocklington_prime 41 2047414159157 2 3532 [(579675583, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_579675583
  · decide +kernel
  · decide +kernel

private theorem prime_2110953314219 : Nat.Prime 2110953314219 := by
  apply pocklington_prime 41 2110953314219 2 98 [(21540339941, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_21540339941
  · decide +kernel
  · decide +kernel

private theorem prime_2635018202833 : Nat.Prime 2635018202833 := by
  apply pocklington_prime 42 2635018202833 3 6672 [(394936781, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_394936781
  · decide +kernel
  · decide +kernel

private theorem prime_2792688414613 : Nat.Prime 2792688414613 := by
  apply pocklington_prime 42 2792688414613 3 24924 [(127, 2), (6947, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_127
    · exact prime_6947
  · decide +kernel
  · decide +kernel

private theorem prime_3474831699359 : Nat.Prime 3474831699359 := by
  apply pocklington_prime 42 3474831699359 2 1181846 [(2940173, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2940173
  · decide +kernel
  · decide +kernel

private theorem prime_3768143933833 : Nat.Prime 3768143933833 := by
  apply pocklington_prime 42 3768143933833 3 312744 [(1283, 1), (9391, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1283
    · exact prime_9391
  · decide +kernel
  · decide +kernel

private theorem prime_4499006741617 : Nat.Prime 4499006741617 := by
  apply pocklington_prime 43 4499006741617 2 1785936 [(2519131, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2519131
  · decide +kernel
  · decide +kernel

private theorem prime_5872367365883 : Nat.Prime 5872367365883 := by
  apply pocklington_prime 43 5872367365883 2 346 [(16972160017, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_16972160017
  · decide +kernel
  · decide +kernel

private theorem prime_7378957627589 : Nat.Prime 7378957627589 := by
  apply pocklington_prime 43 7378957627589 2 4 [(1844739406897, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1844739406897
  · decide +kernel
  · decide +kernel

private theorem prime_8878514532229 : Nat.Prime 8878514532229 := by
  apply pocklington_prime 44 8878514532229 3 36828 [(409, 1), (589439, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_409
    · exact prime_589439
  · decide +kernel
  · decide +kernel

private theorem prime_8988357880501 : Nat.Prime 8988357880501 := by
  apply pocklington_prime 44 8988357880501 3 190500 [(929, 1), (50789, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_929
    · exact prime_50789
  · decide +kernel
  · decide +kernel

private theorem prime_9739278030221 : Nat.Prime 9739278030221 := by
  apply pocklington_prime 44 9739278030221 3 387260 [(2371, 1), (10607, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2371
    · exact prime_10607
  · decide +kernel
  · decide +kernel

private theorem prime_10547461581281 : Nat.Prime 10547461581281 := by
  apply pocklington_prime 44 10547461581281 3 963040 [(3067, 1), (3571, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3067
    · exact prime_3571
  · decide +kernel
  · decide +kernel

private theorem prime_12763660054721 : Nat.Prime 12763660054721 := by
  apply pocklington_prime 44 12763660054721 3 44480 [(439, 1), (653651, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_439
    · exact prime_653651
  · decide +kernel
  · decide +kernel

private theorem prime_14502570731911 : Nat.Prime 14502570731911 := by
  apply pocklington_prime 44 14502570731911 2 102870 [(1877, 1), (75109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1877
    · exact prime_75109
  · decide +kernel
  · decide +kernel

private theorem prime_14925819918487 : Nat.Prime 14925819918487 := by
  apply pocklington_prime 44 14925819918487 2 2573778 [(1907, 1), (3041, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1907
    · exact prime_3041
  · decide +kernel
  · decide +kernel

private theorem prime_16184975348609 : Nat.Prime 16184975348609 := by
  apply pocklington_prime 44 16184975348609 2 15488 [(1045000991, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1045000991
  · decide +kernel
  · decide +kernel

private theorem prime_16441275231629 : Nat.Prime 16441275231629 := by
  apply pocklington_prime 44 16441275231629 3 113516 [(151, 1), (959183, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_151
    · exact prime_959183
  · decide +kernel
  · decide +kernel

private theorem prime_20328123935071 : Nat.Prime 20328123935071 := by
  apply pocklington_prime 45 20328123935071 2 864990 [(3643, 1), (6451, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3643
    · exact prime_6451
  · decide +kernel
  · decide +kernel

private theorem prime_20445817002139 : Nat.Prime 20445817002139 := by
  apply pocklington_prime 45 20445817002139 2 88902 [(2243, 1), (102533, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2243
    · exact prime_102533
  · decide +kernel
  · decide +kernel

private theorem prime_22705731188813 : Nat.Prime 22705731188813 := by
  apply pocklington_prime 45 22705731188813 2 28 [(810918971029, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_810918971029
  · decide +kernel
  · decide +kernel

private theorem prime_27059992801861 : Nat.Prime 27059992801861 := by
  apply pocklington_prime 45 27059992801861 2 4020 [(9109, 1), (738977, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_9109
    · exact prime_738977
  · decide +kernel
  · decide +kernel

private theorem prime_32369950697219 : Nat.Prime 32369950697219 := by
  apply pocklington_prime 45 32369950697219 2 2 [(16184975348609, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_16184975348609
  · decide +kernel
  · decide +kernel

private theorem prime_37430263948003 : Nat.Prime 37430263948003 := by
  apply pocklington_prime 46 37430263948003 2 906 [(78163, 1), (528559, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_78163
    · exact prime_528559
  · decide +kernel
  · decide +kernel

private theorem prime_44210591644829 : Nat.Prime 44210591644829 := by
  apply pocklington_prime 46 44210591644829 3 12292 [(3596696359, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3596696359
  · decide +kernel
  · decide +kernel

private theorem prime_45821391502379 : Nat.Prime 45821391502379 := by
  apply pocklington_prime 46 45821391502379 2 32818 [(1396227421, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1396227421
  · decide +kernel
  · decide +kernel

private theorem prime_47087051552867 : Nat.Prime 47087051552867 := by
  apply pocklington_prime 46 47087051552867 2 26 [(1811040444341, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1811040444341
  · decide +kernel
  · decide +kernel

private theorem prime_61789794351617 : Nat.Prime 61789794351617 := by
  apply pocklington_prime 46 61789794351617 2 512 [(120683192093, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_120683192093
  · decide +kernel
  · decide +kernel

private theorem prime_67121889890101 : Nat.Prime 67121889890101 := by
  apply pocklington_prime 46 67121889890101 2 503700 [(133257673, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_133257673
  · decide +kernel
  · decide +kernel

private theorem prime_92273133899101 : Nat.Prime 92273133899101 := by
  apply pocklington_prime 47 92273133899101 3 23100 [(463, 1), (8627447, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_463
    · exact prime_8627447
  · decide +kernel
  · decide +kernel

private theorem prime_118996959723157 : Nat.Prime 118996959723157 := by
  apply pocklington_prime 47 118996959723157 3 489204 [(243246089, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_243246089
  · decide +kernel
  · decide +kernel

private theorem prime_126848469231149 : Nat.Prime 126848469231149 := by
  apply pocklington_prime 47 126848469231149 3 73948 [(1715373901, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1715373901
  · decide +kernel
  · decide +kernel

private theorem prime_194207704908149 : Nat.Prime 194207704908149 := by
  apply pocklington_prime 48 194207704908149 2 92 [(2110953314219, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2110953314219
  · decide +kernel
  · decide +kernel

private theorem prime_198168459411337 : Nat.Prime 198168459411337 := by
  apply pocklington_prime 48 198168459411337 3 3048 [(24793, 1), (2622349, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_24793
    · exact prime_2622349
  · decide +kernel
  · decide +kernel

private theorem prime_198984198405049 : Nat.Prime 198984198405049 := by
  apply pocklington_prime 48 198984198405049 2 3864 [(51496945757, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_51496945757
  · decide +kernel
  · decide +kernel

private theorem prime_257599472328827 : Nat.Prime 257599472328827 := by
  apply pocklington_prime 48 257599472328827 2 1298482 [(198385093, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_198385093
  · decide +kernel
  · decide +kernel

private theorem prime_273417303839929 : Nat.Prime 273417303839929 := by
  apply pocklington_prime 48 273417303839929 3 263784 [(1019, 1), (1017193, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1019
    · exact prime_1017193
  · decide +kernel
  · decide +kernel

private theorem prime_349411383010507 : Nat.Prime 349411383010507 := by
  apply pocklington_prime 49 349411383010507 2 276006 [(1265955751, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1265955751
  · decide +kernel
  · decide +kernel

private theorem prime_410598520605907 : Nat.Prime 410598520605907 := by
  apply pocklington_prime 49 410598520605907 2 96114 [(10531, 1), (405659, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_10531
    · exact prime_405659
  · decide +kernel
  · decide +kernel

private theorem prime_618468313110367 : Nat.Prime 618468313110367 := by
  apply pocklington_prime 50 618468313110367 2 371526 [(4547, 1), (366103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_4547
    · exact prime_366103
  · decide +kernel
  · decide +kernel

private theorem prime_673034924287751 : Nat.Prime 673034924287751 := by
  apply pocklington_prime 50 673034924287751 2 349750 [(9829, 1), (195781, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_9829
    · exact prime_195781
  · decide +kernel
  · decide +kernel

private theorem prime_679253585011429 : Nat.Prime 679253585011429 := by
  apply pocklington_prime 50 679253585011429 3 17496948 [(3617, 1), (10733, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3617
    · exact prime_10733
  · decide +kernel
  · decide +kernel

private theorem prime_890455629445247 : Nat.Prime 890455629445247 := by
  apply pocklington_prime 50 890455629445247 2 964246 [(923473501, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_923473501
  · decide +kernel
  · decide +kernel

private theorem prime_949348518725809 : Nat.Prime 949348518725809 := by
  apply pocklington_prime 50 949348518725809 2 16106256 [(4937, 1), (11939, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_4937
    · exact prime_11939
  · decide +kernel
  · decide +kernel

private theorem prime_1049450347964387 : Nat.Prime 1049450347964387 := by
  apply pocklington_prime 50 1049450347964387 2 725906 [(1445711081, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1445711081
  · decide +kernel
  · decide +kernel

private theorem prime_1352846785083187 : Nat.Prime 1352846785083187 := by
  apply pocklington_prime 51 1352846785083187 2 388446 [(3482715191, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3482715191
  · decide +kernel
  · decide +kernel

private theorem prime_1614746761926499 : Nat.Prime 1614746761926499 := by
  apply pocklington_prime 51 1614746761926499 2 149454 [(10804306087, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_10804306087
  · decide +kernel
  · decide +kernel

private theorem prime_1953447638616853 : Nat.Prime 1953447638616853 := by
  apply pocklington_prime 51 1953447638616853 2 72492 [(26947078831, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_26947078831
  · decide +kernel
  · decide +kernel

private theorem prime_3263089108439141 : Nat.Prime 3263089108439141 := by
  apply pocklington_prime 52 3263089108439141 2 28393580 [(114923483, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_114923483
  · decide +kernel
  · decide +kernel

private theorem prime_3817886922696307 : Nat.Prime 3817886922696307 := by
  apply pocklington_prime 52 3817886922696307 2 102 [(37430263948003, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_37430263948003
  · decide +kernel
  · decide +kernel

private theorem prime_4173903223212719 : Nat.Prime 4173903223212719 := by
  apply pocklington_prime 52 4173903223212719 2 21141238 [(197429461, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_197429461
  · decide +kernel
  · decide +kernel

private theorem prime_5758939642616597 : Nat.Prime 5758939642616597 := by
  apply pocklington_prime 53 5758939642616597 2 267452 [(21532610123, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_21532610123
  · decide +kernel
  · decide +kernel

private theorem prime_5941035366826969 : Nat.Prime 5941035366826969 := by
  apply pocklington_prime 53 5941035366826969 3 259992 [(22850839129, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_22850839129
  · decide +kernel
  · decide +kernel

private theorem prime_6996402304983061 : Nat.Prime 6996402304983061 := by
  apply pocklington_prime 53 6996402304983061 3 3066060 [(653, 1), (3494467, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_653
    · exact prime_3494467
  · decide +kernel
  · decide +kernel

private theorem prime_10639149254165239 : Nat.Prime 10639149254165239 := by
  apply pocklington_prime 54 10639149254165239 2 6 [(31146449, 1), (56930777, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_31146449
    · exact prime_56930777
  · decide +kernel
  · decide +kernel

private theorem prime_10940483934783097 : Nat.Prime 10940483934783097 := by
  apply pocklington_prime 54 10940483934783097 2 5107848 [(2141896927, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2141896927
  · decide +kernel
  · decide +kernel

private theorem prime_11770500140328647 : Nat.Prime 11770500140328647 := by
  apply pocklington_prime 54 11770500140328647 2 22874 [(514579878479, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_514579878479
  · decide +kernel
  · decide +kernel

private theorem prime_13119786661853243 : Nat.Prime 13119786661853243 := by
  apply pocklington_prime 54 13119786661853243 2 1778 [(7378957627589, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_7378957627589
  · decide +kernel
  · decide +kernel

private theorem prime_15064591396749221 : Nat.Prime 15064591396749221 := by
  apply pocklington_prime 54 15064591396749221 3 360380 [(1427, 1), (29293597, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1427
    · exact prime_29293597
  · decide +kernel
  · decide +kernel

private theorem prime_16486263798226393 : Nat.Prime 16486263798226393 := by
  apply pocklington_prime 54 16486263798226393 2 49992 [(329778040451, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_329778040451
  · decide +kernel
  · decide +kernel

private theorem prime_17376061466847241 : Nat.Prime 17376061466847241 := by
  apply pocklington_prime 54 17376061466847241 2 11891160 [(71, 1), (73, 1), (281933, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_71
    · exact prime_73
    · exact prime_281933
  · decide +kernel
  · decide +kernel

private theorem prime_23593534985817491 : Nat.Prime 23593534985817491 := by
  apply pocklington_prime 55 23593534985817491 2 310510 [(75983172799, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_75983172799
  · decide +kernel
  · decide +kernel

private theorem prime_24829930066167773 : Nat.Prime 24829930066167773 := by
  apply pocklington_prime 55 24829930066167773 3 29124004 [(852558943, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_852558943
  · decide +kernel
  · decide +kernel

private theorem prime_34206265007285669 : Nat.Prime 34206265007285669 := by
  apply pocklington_prime 55 34206265007285669 2 50504828 [(5077, 1), (133403, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5077
    · exact prime_133403
  · decide +kernel
  · decide +kernel

private theorem prime_44364687860410459 : Nat.Prime 44364687860410459 := by
  apply pocklington_prime 56 44364687860410459 2 49254 [(49991, 1), (18017897, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_49991
    · exact prime_18017897
  · decide +kernel
  · decide +kernel

private theorem prime_51029482788016543 : Nat.Prime 51029482788016543 := by
  apply pocklington_prime 56 51029482788016543 2 5024358 [(10156418549, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_10156418549
  · decide +kernel
  · decide +kernel

private theorem prime_84350684843543413 : Nat.Prime 84350684843543413 := by
  apply pocklington_prime 57 84350684843543413 3 14364 [(5872367365883, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_5872367365883
  · decide +kernel
  · decide +kernel

private theorem prime_85596630163086389 : Nat.Prime 85596630163086389 := by
  apply pocklington_prime 57 85596630163086389 2 33172 [(427877, 1), (6030677, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_427877
    · exact prime_6030677
  · decide +kernel
  · decide +kernel

private theorem prime_103660913567098747 : Nat.Prime 103660913567098747 := by
  apply pocklington_prime 57 103660913567098747 2 18 [(5758939642616597, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_5758939642616597
  · decide +kernel
  · decide +kernel

private theorem prime_122811592945248887 : Nat.Prime 122811592945248887 := by
  apply pocklington_prime 57 122811592945248887 2 3794 [(32369950697219, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_32369950697219
  · decide +kernel
  · decide +kernel

private theorem prime_142369283693215237 : Nat.Prime 142369283693215237 := by
  apply pocklington_prime 57 142369283693215237 2 633444 [(366019, 1), (614051, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_366019
    · exact prime_614051
  · decide +kernel
  · decide +kernel

private theorem prime_169571626806830167 : Nat.Prime 169571626806830167 := by
  apply pocklington_prime 58 169571626806830167 2 125742762 [(1348559743, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1348559743
  · decide +kernel
  · decide +kernel

private theorem prime_181490584637284519 : Nat.Prime 181490584637284519 := by
  apply pocklington_prime 58 181490584637284519 2 160885338 [(1128074111, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1128074111
  · decide +kernel
  · decide +kernel

private theorem prime_211183720451069147 : Nat.Prime 211183720451069147 := by
  apply pocklington_prime 58 211183720451069147 2 116687362 [(32603, 1), (55511, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_32603
    · exact prime_55511
  · decide +kernel
  · decide +kernel

private theorem prime_226890771544854929 : Nat.Prime 226890771544854929 := by
  apply pocklington_prime 58 226890771544854929 2 13628272 [(80701, 1), (206299, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_80701
    · exact prime_206299
  · decide +kernel
  · decide +kernel

private theorem prime_227485804409259839 : Nat.Prime 227485804409259839 := by
  apply pocklington_prime 58 227485804409259839 2 338 [(673034924287751, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_673034924287751
  · decide +kernel
  · decide +kernel

private theorem prime_262063468403105021 : Nat.Prime 262063468403105021 := by
  apply pocklington_prime 58 262063468403105021 3 8660 [(161873, 1), (186945139, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_161873
    · exact prime_186945139
  · decide +kernel
  · decide +kernel

private theorem prime_348355901370793093 : Nat.Prime 348355901370793093 := by
  apply pocklington_prime 59 348355901370793093 3 1467732 [(409, 1), (580300709, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_409
    · exact prime_580300709
  · decide +kernel
  · decide +kernel

private theorem prime_591933423144466301 : Nat.Prime 591933423144466301 := by
  apply pocklington_prime 60 591933423144466301 2 46968100 [(12602882023, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_12602882023
  · decide +kernel
  · decide +kernel

private theorem prime_611095419792177937 : Nat.Prime 611095419792177937 := by
  apply pocklington_prime 60 611095419792177937 3 35197008 [(151, 1), (114981067, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_151
    · exact prime_114981067
  · decide +kernel
  · decide +kernel

private theorem prime_803810662170276379 : Nat.Prime 803810662170276379 := by
  apply pocklington_prime 60 803810662170276379 2 637878 [(1260132285751, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1260132285751
  · decide +kernel
  · decide +kernel

private theorem prime_893491554811898017 : Nat.Prime 893491554811898017 := by
  apply pocklington_prime 60 893491554811898017 2 138528 [(41549, 1), (155235953, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_41549
    · exact prime_155235953
  · decide +kernel
  · decide +kernel

private theorem prime_1077235754297628301 : Nat.Prime 1077235754297628301 := by
  apply pocklington_prime 60 1077235754297628301 2 598932300 [(1798593521, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1798593521
  · decide +kernel
  · decide +kernel

private theorem prime_1269246323560063439 : Nat.Prime 1269246323560063439 := by
  apply pocklington_prime 61 1269246323560063439 2 17799238 [(10799, 1), (6603299, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_10799
    · exact prime_6603299
  · decide +kernel
  · decide +kernel

private theorem prime_1315072915369045031 : Nat.Prime 1315072915369045031 := by
  apply pocklington_prime 61 1315072915369045031 2 3828770 [(343471379939, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_343471379939
  · decide +kernel
  · decide +kernel

private theorem prime_2620429215089282353 : Nat.Prime 2620429215089282353 := by
  apply pocklington_prime 62 2620429215089282353 2 7147728 [(366610091359, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_366610091359
  · decide +kernel
  · decide +kernel

private theorem prime_2956572086314968059 : Nat.Prime 2956572086314968059 := by
  apply pocklington_prime 62 2956572086314968059 2 14 [(211183720451069147, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_211183720451069147
  · decide +kernel
  · decide +kernel

private theorem prime_3373984616864040953 : Nat.Prime 3373984616864040953 := by
  apply pocklington_prime 62 3373984616864040953 2 46184 [(180799, 1), (404068997, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_180799
    · exact prime_404068997
  · decide +kernel
  · decide +kernel

private theorem prime_4616153863503390041 : Nat.Prime 4616153863503390041 := by
  apply pocklington_prime 63 4616153863503390041 2 280 [(16486263798226393, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_16486263798226393
  · decide +kernel
  · decide +kernel

private theorem prime_9801770031640524017 : Nat.Prime 9801770031640524017 := by
  apply pocklington_prime 64 9801770031640524017 2 951376 [(7039, 1), (1463663869, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7039
    · exact prime_1463663869
  · decide +kernel
  · decide +kernel

private theorem prime_13009023869226815161 : Nat.Prime 13009023869226815161 := by
  apply pocklington_prime 64 13009023869226815161 3 151560 [(205783, 1), (417110017, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_205783
    · exact prime_417110017
  · decide +kernel
  · decide +kernel

private theorem prime_15042163575955772647 : Nat.Prime 15042163575955772647 := by
  apply pocklington_prime 64 15042163575955772647 2 77454 [(194207704908149, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_194207704908149
  · decide +kernel
  · decide +kernel

private theorem prime_25865547956113461907 : Nat.Prime 25865547956113461907 := by
  apply pocklington_prime 65 25865547956113461907 2 114 [(226890771544854929, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_226890771544854929
  · decide +kernel
  · decide +kernel

private theorem prime_29571380222412571427 : Nat.Prime 29571380222412571427 := by
  apply pocklington_prime 65 29571380222412571427 2 26 [(1061802263, 1), (1071160627, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1061802263
    · exact prime_1071160627
  · decide +kernel
  · decide +kernel

private theorem prime_86681431496124435953 : Nat.Prime 86681431496124435953 := by
  apply pocklington_prime 67 86681431496124435953 2 4239568 [(20445817002139, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_20445817002139
  · decide +kernel
  · decide +kernel

private theorem prime_105857925181796387581 : Nat.Prime 105857925181796387581 := by
  apply pocklington_prime 67 105857925181796387581 2 825780 [(319919, 1), (400699669, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_319919
    · exact prime_400699669
  · decide +kernel
  · decide +kernel

private theorem prime_122500682429540578441 : Nat.Prime 122500682429540578441 := by
  apply pocklington_prime 67 122500682429540578441 2 6220289640 [(19693726421, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_19693726421
  · decide +kernel
  · decide +kernel

private theorem prime_147350640513623971909 : Nat.Prime 147350640513623971909 := by
  apply pocklington_prime 67 147350640513623971909 3 3129324 [(47087051552867, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_47087051552867
  · decide +kernel
  · decide +kernel

private theorem prime_163341526173556067101 : Nat.Prime 163341526173556067101 := by
  apply pocklington_prime 68 163341526173556067101 2 900 [(181490584637284519, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_181490584637284519
  · decide +kernel
  · decide +kernel

private theorem prime_180994500674494909151 : Nat.Prime 180994500674494909151 := by
  apply pocklington_prime 68 180994500674494909151 2 8903650 [(20328123935071, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_20328123935071
  · decide +kernel
  · decide +kernel

private theorem prime_184819450638039675781 : Nat.Prime 184819450638039675781 := by
  apply pocklington_prime 68 184819450638039675781 2 91264740 [(2025091515497, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2025091515497
  · decide +kernel
  · decide +kernel

private theorem prime_185155691294150619421 : Nat.Prime 185155691294150619421 := by
  apply pocklington_prime 68 185155691294150619421 3 135660 [(491537, 1), (2776700501, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_491537
    · exact prime_2776700501
  · decide +kernel
  · decide +kernel

private theorem prime_187995956531839247917 : Nat.Prime 187995956531839247917 := by
  apply pocklington_prime 68 187995956531839247917 2 6006204 [(15077, 1), (2076029377, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_15077
    · exact prime_2076029377
  · decide +kernel
  · decide +kernel

private theorem prime_207728898616807400249 : Nat.Prime 207728898616807400249 := by
  apply pocklington_prime 68 207728898616807400249 3 119084888 [(1831, 1), (2749, 1), (346559, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_1831
    · exact prime_2749
    · exact prime_346559
  · decide +kernel
  · decide +kernel

private theorem prime_210088918066318165169 : Nat.Prime 210088918066318165169 := by
  apply pocklington_prime 68 210088918066318165169 2 2128 [(94073621, 1), (1049454611, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_94073621
    · exact prime_1049454611
  · decide +kernel
  · decide +kernel

private theorem prime_297829119706021674037 : Nat.Prime 297829119706021674037 := by
  apply pocklington_prime 69 297829119706021674037 3 12715154676 [(2767, 1), (8465183, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2767
    · exact prime_8465183
  · decide +kernel
  · decide +kernel

private theorem prime_298092192941655663743 : Nat.Prime 298092192941655663743 := by
  apply pocklington_prime 69 298092192941655663743 2 95078 [(1053421, 1), (2976244409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1053421
    · exact prime_2976244409
  · decide +kernel
  · decide +kernel

private theorem prime_381822633837908972431 : Nat.Prime 381822633837908972431 := by
  apply pocklington_prime 69 381822633837908972431 2 44610 [(4037171, 1), (2120080253, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_4037171
    · exact prime_2120080253
  · decide +kernel
  · decide +kernel

private theorem prime_1170977863441656056113 : Nat.Prime 1170977863441656056113 := by
  apply pocklington_prime 70 1170977863441656056113 2 336988368 [(3474831699359, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3474831699359
  · decide +kernel
  · decide +kernel

private theorem prime_1568971170249692917853 : Nat.Prime 1568971170249692917853 := by
  apply pocklington_prime 71 1568971170249692917853 3 1756 [(893491554811898017, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_893491554811898017
  · decide +kernel
  · decide +kernel

private theorem prime_1768159966788716818367 : Nat.Prime 1768159966788716818367 := by
  apply pocklington_prime 71 1768159966788716818367 2 3220041622 [(549110904253, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_549110904253
  · decide +kernel
  · decide +kernel

private theorem prime_2203942033439148343973 : Nat.Prime 2203942033439148343973 := by
  apply pocklington_prime 71 2203942033439148343973 3 25748 [(85596630163086389, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_85596630163086389
  · decide +kernel
  · decide +kernel

private theorem prime_4373689270176379261201 : Nat.Prime 4373689270176379261201 := by
  apply pocklington_prime 72 4373689270176379261201 3 4167600 [(1049450347964387, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1049450347964387
  · decide +kernel
  · decide +kernel

private theorem prime_5693409450837091392553 : Nat.Prime 5693409450837091392553 := by
  apply pocklington_prime 73 5693409450837091392553 2 6393816 [(890455629445247, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_890455629445247
  · decide +kernel
  · decide +kernel

private theorem prime_7083216645267849385001 : Nat.Prime 7083216645267849385001 := by
  apply pocklington_prime 73 7083216645267849385001 3 1186835000 [(2833, 1), (2106655907, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2833
    · exact prime_2106655907
  · decide +kernel
  · decide +kernel

private theorem prime_10168502577346102309373 : Nat.Prime 10168502577346102309373 := by
  apply pocklington_prime 74 10168502577346102309373 2 676 [(15042163575955772647, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_15042163575955772647
  · decide +kernel
  · decide +kernel

private theorem prime_13101615524050880551199 : Nat.Prime 13101615524050880551199 := by
  apply pocklington_prime 74 13101615524050880551199 2 195191398 [(67121889890101, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_67121889890101
  · decide +kernel
  · decide +kernel

private theorem prime_22787175520361074014293 : Nat.Prime 22787175520361074014293 := by
  apply pocklington_prime 75 22787175520361074014293 2 1311412 [(17376061466847241, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_17376061466847241
  · decide +kernel
  · decide +kernel

private theorem prime_27610708023890651203183 : Nat.Prime 27610708023890651203183 := by
  apply pocklington_prime 75 27610708023890651203183 2 7494282 [(67433, 1), (68881, 1), (793187, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_67433
    · exact prime_68881
    · exact prime_793187
  · decide +kernel
  · decide +kernel

private theorem prime_32056843864181470320541 : Nat.Prime 32056843864181470320541 := by
  apply pocklington_prime 75 32056843864181470320541 2 161102460 [(198984198405049, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_198984198405049
  · decide +kernel
  · decide +kernel

private theorem prime_56689656198465381113263 : Nat.Prime 56689656198465381113263 := by
  apply pocklington_prime 76 56689656198465381113263 2 654 [(86681431496124435953, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_86681431496124435953
  · decide +kernel
  · decide +kernel

private theorem prime_64502434019215168363033 : Nat.Prime 64502434019215168363033 := by
  apply pocklington_prime 76 64502434019215168363033 3 4916424 [(13119786661853243, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_13119786661853243
  · decide +kernel
  · decide +kernel

private theorem prime_67997127342004776734921 : Nat.Prime 67997127342004776734921 := by
  apply pocklington_prime 76 67997127342004776734921 2 4555671160 [(14925819918487, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_14925819918487
  · decide +kernel
  · decide +kernel

private theorem prime_90133566917913517709497 : Nat.Prime 90133566917913517709497 := by
  apply pocklington_prime 77 90133566917913517709497 3 3048 [(29571380222412571427, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_29571380222412571427
  · decide +kernel
  · decide +kernel

private theorem prime_130530323901899210670077 : Nat.Prime 130530323901899210670077 := by
  apply pocklington_prime 77 130530323901899210670077 3 604 [(12606615239, 1), (17142571871, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_12606615239
    · exact prime_17142571871
  · decide +kernel
  · decide +kernel

private theorem prime_204962740230135290131909 : Nat.Prime 204962740230135290131909 := by
  apply pocklington_prime 78 204962740230135290131909 2 36 [(5693409450837091392553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_5693409450837091392553
  · decide +kernel
  · decide +kernel

private theorem prime_218068526413090515605059 : Nat.Prime 218068526413090515605059 := by
  apply pocklington_prime 78 218068526413090515605059 2 6619509666 [(17971, 1), (1833137003, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_17971
    · exact prime_1833137003
  · decide +kernel
  · decide +kernel

private theorem prime_286434392889194071146181 : Nat.Prime 286434392889194071146181 := by
  apply pocklington_prime 78 286434392889194071146181 2 10463487660 [(411823, 1), (66471901, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_411823
    · exact prime_66471901
  · decide +kernel
  · decide +kernel

private theorem prime_406927938325767068295577 : Nat.Prime 406927938325767068295577 := by
  apply pocklington_prime 79 406927938325767068295577 2 29798568 [(53557417, 1), (254977871, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_53557417
    · exact prime_254977871
  · decide +kernel
  · decide +kernel

private theorem prime_694786550303622241850993 : Nat.Prime 694786550303622241850993 := by
  apply pocklington_prime 80 694786550303622241850993 3 150512 [(4616153863503390041, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4616153863503390041
  · decide +kernel
  · decide +kernel

private theorem prime_783926796385791729920059 : Nat.Prime 783926796385791729920059 := by
  apply pocklington_prime 80 783926796385791729920059 2 73683222 [(10639149254165239, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_10639149254165239
  · decide +kernel
  · decide +kernel

private theorem prime_979820955482707363449737 : Nat.Prime 979820955482707363449737 := by
  apply pocklington_prime 80 979820955482707363449737 2 9256 [(105857925181796387581, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_105857925181796387581
  · decide +kernel
  · decide +kernel

private theorem prime_1090341383052250560462389 : Nat.Prime 1090341383052250560462389 := by
  apply pocklington_prime 80 1090341383052250560462389 2 11404073948 [(413267, 1), (231351193, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_413267
    · exact prime_231351193
  · decide +kernel
  · decide +kernel

private theorem prime_1279966048012066420189837 : Nat.Prime 1279966048012066420189837 := by
  apply pocklington_prime 81 1279966048012066420189837 3 27933810084 [(45821391502379, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_45821391502379
  · decide +kernel
  · decide +kernel

private theorem prime_2014452405251650875436021 : Nat.Prime 2014452405251650875436021 := by
  apply pocklington_prime 81 2014452405251650875436021 2 1870020 [(1077235754297628301, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1077235754297628301
  · decide +kernel
  · decide +kernel

private theorem prime_2800982466459634538334247 : Nat.Prime 2800982466459634538334247 := by
  apply pocklington_prime 82 2800982466459634538334247 2 1368058560078 [(2047414159157, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2047414159157
  · decide +kernel
  · decide +kernel

private theorem prime_3619626540444848854813583 : Nat.Prime 3619626540444848854813583 := by
  apply pocklington_prime 82 3619626540444848854813583 2 159414665414 [(22705731188813, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_22705731188813
  · decide +kernel
  · decide +kernel

private theorem prime_3713714829105113122459933 : Nat.Prime 3713714829105113122459933 := by
  apply pocklington_prime 82 3713714829105113122459933 3 825452159196 [(4499006741617, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4499006741617
  · decide +kernel
  · decide +kernel

private theorem prime_9716134201585679932947173 : Nat.Prime 9716134201585679932947173 := by
  apply pocklington_prime 84 9716134201585679932947173 3 23663344396 [(410598520605907, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_410598520605907
  · decide +kernel
  · decide +kernel

private theorem prime_9758097142855842526436021 : Nat.Prime 9758097142855842526436021 := by
  apply pocklington_prime 84 9758097142855842526436021 2 26821869140 [(20021, 1), (18171481333, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_20021
    · exact prime_18171481333
  · decide +kernel
  · decide +kernel

private theorem prime_24206977333753700517631877 : Nat.Prime 24206977333753700517631877 := by
  apply pocklington_prime 85 24206977333753700517631877 2 356 [(67997127342004776734921, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_67997127342004776734921
  · decide +kernel
  · decide +kernel

private theorem prime_78572879035003693344205781 : Nat.Prime 78572879035003693344205781 := by
  apply pocklington_prime 87 78572879035003693344205781 3 3330271580 [(23593534985817491, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_23593534985817491
  · decide +kernel
  · decide +kernel

private theorem prime_153572881555945367801472511 : Nat.Prime 153572881555945367801472511 := by
  apply pocklington_prime 87 153572881555945367801472511 2 402210 [(381822633837908972431, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_381822633837908972431
  · decide +kernel
  · decide +kernel

private theorem prime_527139582257152360326147113 : Nat.Prime 527139582257152360326147113 := by
  apply pocklington_prime 89 527139582257152360326147113 2 15410615048 [(34206265007285669, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_34206265007285669
  · decide +kernel
  · decide +kernel

private theorem prime_717643575578408485673447777 : Nat.Prime 717643575578408485673447777 := by
  apply pocklington_prime 90 717643575578408485673447777 2 3415904 [(210088918066318165169, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_210088918066318165169
  · decide +kernel
  · decide +kernel

private theorem prime_1286107462301499088611236017 : Nat.Prime 1286107462301499088611236017 := by
  apply pocklington_prime 91 1286107462301499088611236017 2 3226846827792 [(6607, 1), (60324620789, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_6607
    · exact prime_60324620789
  · decide +kernel
  · decide +kernel

private theorem prime_1868508036789289973358839419 : Nat.Prime 1868508036789289973358839419 := by
  apply pocklington_prime 91 1868508036789289973358839419 2 8213734662 [(227485804409259839, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_227485804409259839
  · decide +kernel
  · decide +kernel

private theorem prime_3629778570814574724017301853 : Nat.Prime 3629778570814574724017301853 := by
  apply pocklington_prime 92 3629778570814574724017301853 3 3823441548828 [(949348518725809, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_949348518725809
  · decide +kernel
  · decide +kernel

private theorem prime_10613759311016587390535542417 : Nat.Prime 10613759311016587390535542417 := by
  apply pocklington_prime 94 10613759311016587390535542417 2 8070852336 [(1315072915369045031, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1315072915369045031
  · decide +kernel
  · decide +kernel

private theorem prime_24981600608433818934196097063 : Nat.Prime 24981600608433818934196097063 := by
  apply pocklington_plus 95 24981600608433818934196097063 5 1032 (12490800304216909467098048530, 12490800304216909467098048531) [(24206977333753700517631877, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_24206977333753700517631877
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_35219468381230647874180972343 : Nat.Prime 35219468381230647874180972343 := by
  apply pocklington_prime 95 35219468381230647874180972343 2 18029389518814 [(1953447638616853, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1953447638616853
  · decide +kernel
  · decide +kernel

private theorem prime_64900244165820193740088053703 : Nat.Prime 64900244165820193740088053703 := by
  apply pocklington_prime 96 64900244165820193740088053703 2 26934436926 [(1440955739, 1), (1672198343, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1440955739
    · exact prime_1672198343
  · decide +kernel
  · decide +kernel

private theorem prime_88964755137216727128185684819 : Nat.Prime 88964755137216727128185684819 := by
  apply pocklington_prime 97 88964755137216727128185684819 2 70092584462 [(1269246323560063439, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1269246323560063439
  · decide +kernel
  · decide +kernel

private theorem prime_166925854773039627622349743759 : Nat.Prime 166925854773039627622349743759 := by
  apply pocklington_prime 98 166925854773039627622349743759 2 17030174574 [(9801770031640524017, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_9801770031640524017
  · decide +kernel
  · decide +kernel

private theorem prime_169820148976265398248568678673 : Nat.Prime 169820148976265398248568678673 := by
  apply pocklington_prime 98 169820148976265398248568678673 2 16 [(10613759311016587390535542417, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_10613759311016587390535542417
  · decide +kernel
  · decide +kernel

private theorem prime_237423674885491538621076502007 : Nat.Prime 237423674885491538621076502007 := by
  apply pocklington_prime 98 237423674885491538621076502007 2 1546 [(153572881555945367801472511, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_153572881555945367801472511
  · decide +kernel
  · decide +kernel

private theorem prime_242119958550901823461310734391 : Nat.Prime 242119958550901823461310734391 := by
  apply pocklington_prime 98 242119958550901823461310734391 2 3529372510 [(160850603, 1), (426491518463, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_160850603
    · exact prime_426491518463
  · decide +kernel
  · decide +kernel

private theorem prime_449329386292232535250647435097 : Nat.Prime 449329386292232535250647435097 := by
  apply pocklington_prime 99 449329386292232535250647435097 3 209043627862776 [(15767761, 1), (136319461, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_15767761
    · exact prime_136319461
  · decide +kernel
  · decide +kernel

private theorem prime_497442758627359008183994483801 : Nat.Prime 497442758627359008183994483801 := by
  apply pocklington_prime 99 497442758627359008183994483801 3 2929525800 [(548186629, 1), (309754302659, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_548186629
    · exact prime_309754302659
  · decide +kernel
  · decide +kernel

private theorem prime_526919266374579772487192716159 : Nat.Prime 526919266374579772487192716159 := by
  apply pocklington_prime 99 526919266374579772487192716159 2 282 [(1868508036789289973358839419, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1868508036789289973358839419
  · decide +kernel
  · decide +kernel

private theorem prime_765127390408075650743952748313 : Nat.Prime 765127390408075650743952748313 := by
  apply pocklington_prime 100 765127390408075650743952748313 3 291985521304 [(2620429215089282353, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2620429215089282353
  · decide +kernel
  · decide +kernel

private theorem prime_844772633693772615371978758153 : Nat.Prime 844772633693772615371978758153 := by
  apply pocklington_prime 100 844772633693772615371978758153 2 2075976 [(406927938325767068295577, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_406927938325767068295577
  · decide +kernel
  · decide +kernel

private theorem prime_1141504562110594365761526141437 : Nat.Prime 1141504562110594365761526141437 := by
  apply pocklington_prime 100 1141504562110594365761526141437 2 1046924 [(1090341383052250560462389, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1090341383052250560462389
  · decide +kernel
  · decide +kernel

private theorem prime_2050706655742110008392345075817 : Nat.Prime 2050706655742110008392345075817 := by
  apply pocklington_prime 101 2050706655742110008392345075817 3 566552 [(3619626540444848854813583, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3619626540444848854813583
  · decide +kernel
  · decide +kernel

private theorem prime_2333058913172380761753692385973 : Nat.Prime 2333058913172380761753692385973 := by
  apply pocklington_prime 101 2333058913172380761753692385973 3 2902498091868 [(803810662170276379, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_803810662170276379
  · decide +kernel
  · decide +kernel

private theorem prime_4440229063165570528694341031719 : Nat.Prime 4440229063165570528694341031719 := by
  apply pocklington_prime 102 4440229063165570528694341031719 2 1501816608402 [(2956572086314968059, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2956572086314968059
  · decide +kernel
  · decide +kernel

private theorem prime_4455455585818145628899366680973 : Nat.Prime 4455455585818145628899366680973 := by
  apply pocklington_prime 102 4455455585818145628899366680973 2 1590676 [(2800982466459634538334247, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2800982466459634538334247
  · decide +kernel
  · decide +kernel

private theorem prime_33343791891038659689049690719331 : Nat.Prime 33343791891038659689049690719331 := by
  apply pocklington_prime 105 33343791891038659689049690719331 2 4709010 [(5234036659, 1), (1352846785083187, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5234036659
    · exact prime_1352846785083187
  · decide +kernel
  · decide +kernel

private theorem prime_62098793561156554877994088386569 : Nat.Prime 62098793561156554877994088386569 := by
  apply pocklington_prime 106 62098793561156554877994088386569 2 21089761782712 [(6131641, 1), (480213946879, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_6131641
    · exact prime_480213946879
  · decide +kernel
  · decide +kernel

private theorem prime_121053471248241914255771452074053 : Nat.Prime 121053471248241914255771452074053 := by
  apply pocklington_prime 107 121053471248241914255771452074053 2 9239583548 [(13101615524050880551199, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_13101615524050880551199
  · decide +kernel
  · decide +kernel

private theorem prime_143529222133682043846207484116227 : Nat.Prime 143529222133682043846207484116227 := by
  apply pocklington_prime 107 143529222133682043846207484116227 2 8974 [(1461900225967, 1), (10940483934783097, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1461900225967
    · exact prime_10940483934783097
  · decide +kernel
  · decide +kernel

private theorem prime_165647507579206439029113385183729 : Nat.Prime 165647507579206439029113385183729 := by
  apply pocklington_prime 108 165647507579206439029113385183729 2 93683552784 [(1768159966788716818367, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1768159966788716818367
  · decide +kernel
  · decide +kernel

private theorem prime_269713294669918387873542906279953 : Nat.Prime 269713294669918387873542906279953 := by
  apply pocklington_prime 108 269713294669918387873542906279953 2 1136 [(237423674885491538621076502007, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_237423674885491538621076502007
  · decide +kernel
  · decide +kernel

private theorem prime_296904314911204768361866863639017 : Nat.Prime 296904314911204768361866863639017 := by
  apply pocklington_prime 108 296904314911204768361866863639017 3 2417559350798168 [(122811592945248887, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_122811592945248887
  · decide +kernel
  · decide +kernel

private theorem prime_575563253225402647909054046710513 : Nat.Prime 575563253225402647909054046710513 := by
  apply pocklington_prime 109 575563253225402647909054046710513 3 4042748816982576 [(142369283693215237, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_142369283693215237
  · decide +kernel
  · decide +kernel

private theorem prime_793075498893923446306659551766893 : Nat.Prime 793075498893923446306659551766893 := by
  apply pocklington_prime 110 793075498893923446306659551766893 2 235056050620364 [(3373984616864040953, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3373984616864040953
  · decide +kernel
  · decide +kernel

private theorem prime_919114473188091363000818664369911 : Nat.Prime 919114473188091363000818664369911 := by
  apply pocklington_prime 110 919114473188091363000818664369911 2 344361569270 [(35488813859, 1), (75207896587, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_35488813859
    · exact prime_75207896587
  · decide +kernel
  · decide +kernel

private theorem prime_1010145082205879109459017954438383 : Nat.Prime 1010145082205879109459017954438383 := by
  apply pocklington_prime 110 1010145082205879109459017954438383 2 39053689638426 [(25865547956113461907, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_25865547956113461907
  · decide +kernel
  · decide +kernel

private theorem prime_6196333979234679466021864314534473 : Nat.Prime 6196333979234679466021864314534473 := by
  apply pocklington_prime 113 6196333979234679466021864314534473 3 25592 [(242119958550901823461310734391, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_242119958550901823461310734391
  · decide +kernel
  · decide +kernel

private theorem prime_42965845405183475755389522097684729 : Nat.Prime 42965845405183475755389522097684729 := by
  apply pocklington_prime 116 42965845405183475755389522097684729 3 15859585773528 [(4380403, 1), (618468313110367, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_4380403
    · exact prime_618468313110367
  · decide +kernel
  · decide +kernel

private theorem prime_258190389365279446113985999067417377 : Nat.Prime 258190389365279446113985999067417377 := by
  apply pocklington_prime 118 258190389365279446113985999067417377 3 4554453257952 [(56689656198465381113263, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_56689656198465381113263
  · decide +kernel
  · decide +kernel

private theorem prime_458830307187721731781832219556946069 : Nat.Prime 458830307187721731781832219556946069 := by
  apply pocklington_prime 119 458830307187721731781832219556946069 3 14313021866148 [(32056843864181470320541, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_32056843864181470320541
  · decide +kernel
  · decide +kernel

private theorem prime_829668758965227674886213854084617667 : Nat.Prime 829668758965227674886213854084617667 := by
  apply pocklington_prime 120 829668758965227674886213854084617667 2 9325814 [(88964755137216727128185684819, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_88964755137216727128185684819
  · decide +kernel
  · decide +kernel

private theorem prime_1103959148965448509169614606248578773 : Nat.Prime 1103959148965448509169614606248578773 := by
  apply pocklington_prime 120 1103959148965448509169614606248578773 2 3703415168546604 [(298092192941655663743, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_298092192941655663743
  · decide +kernel
  · decide +kernel

private theorem prime_1695956236008952420180894674164854417 : Nat.Prime 1695956236008952420180894674164854417 := by
  apply pocklington_prime 121 1695956236008952420180894674164854417 2 618672 [(61789794351617, 1), (44364687860410459, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_61789794351617
    · exact prime_44364687860410459
  · decide +kernel
  · decide +kernel

private theorem prime_2993894450911519023373739552695478797 : Nat.Prime 2993894450911519023373739552695478797 := by
  apply pocklington_prime 122 2993894450911519023373739552695478797 2 24732 [(121053471248241914255771452074053, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_121053471248241914255771452074053
  · decide +kernel
  · decide +kernel

private theorem prime_21078494270349144640203795405271495583 : Nat.Prime 21078494270349144640203795405271495583 := by
  apply pocklington_prime 124 21078494270349144640203795405271495583 2 61337650527442 [(154613, 1), (3343037, 1), (664852424791, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_154613
    · exact prime_3343037
    · exact prime_664852424791
  · decide +kernel
  · decide +kernel

private theorem prime_30874719044533281067873937972473185763 : Nat.Prime 30874719044533281067873937972473185763 := by
  apply pocklington_prime 125 30874719044533281067873937972473185763 2 43022358306 [(717643575578408485673447777, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_717643575578408485673447777
  · decide +kernel
  · decide +kernel

private theorem prime_42619519799305844430755146753293262943 : Nat.Prime 42619519799305844430755146753293262943 := by
  apply pocklington_prime 126 42619519799305844430755146753293262943 2 686318 [(62098793561156554877994088386569, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_62098793561156554877994088386569
  · decide +kernel
  · decide +kernel

private theorem prime_85239039598611688861510293506586525887 : Nat.Prime 85239039598611688861510293506586525887 := by
  apply pocklington_prime 127 85239039598611688861510293506586525887 2 2 [(42619519799305844430755146753293262943, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_42619519799305844430755146753293262943
  · decide +kernel
  · decide +kernel

private theorem prime_667939420704366317264748218998817585191 : Nat.Prime 667939420704366317264748218998817585191 := by
  apply pocklington_prime 129 667939420704366317264748218998817585191 2 27247113654330 [(480391601, 1), (51029482788016543, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_480391601
    · exact prime_51029482788016543
  · decide +kernel
  · decide +kernel

private theorem prime_1251163891299967635860272509229764287909 : Nat.Prime 1251163891299967635860272509229764287909 := by
  apply pocklington_prime 130 1251163891299967635860272509229764287909 3 281779132 [(4440229063165570528694341031719, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4440229063165570528694341031719
  · decide +kernel
  · decide +kernel

private theorem prime_8778333171415791489415008872975671482469 : Nat.Prime 8778333171415791489415008872975671482469 := by
  apply pocklington_prime 133 8778333171415791489415008872975671482469 3 1423916676 [(1614746761926499, 1), (3817886922696307, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1614746761926499
    · exact prime_3817886922696307
  · decide +kernel
  · decide +kernel

private theorem prime_43606879892485863631197356078278763527729 : Nat.Prime 43606879892485863631197356078278763527729 := by
  apply pocklington_prime 136 43606879892485863631197356078278763527729 3 37239713280590615856 [(1170977863441656056113, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1170977863441656056113
  · decide +kernel
  · decide +kernel

private theorem prime_58173423339751902869230813472914416283229 : Nat.Prime 58173423339751902869230813472914416283229 := by
  apply pocklington_prime 136 58173423339751902869230813472914416283229 3 2106915305808758116 [(27610708023890651203183, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_27610708023890651203183
  · decide +kernel
  · decide +kernel

private theorem prime_83293616585659291522031653667513694677459 : Nat.Prime 83293616585659291522031653667513694677459 := by
  apply pocklington_prime 136 83293616585659291522031653667513694677459 2 3655284811899296906 [(22787175520361074014293, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_22787175520361074014293
  · decide +kernel
  · decide +kernel

private theorem prime_280913306284209512537014865939323350314063 : Nat.Prime 280913306284209512537014865939323350314063 := by
  apply pocklington_prime 138 280913306284209512537014865939323350314063 2 1682862769618 [(166925854773039627622349743759, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_166925854773039627622349743759
  · decide +kernel
  · decide +kernel

private theorem prime_949690707206591257658731804641172954333459 : Nat.Prime 949690707206591257658731804641172954333459 := by
  apply pocklington_prime 140 949690707206591257658731804641172954333459 2 101023005689016488466 [(36493619, 1), (257599472328827, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_36493619
    · exact prime_257599472328827
  · decide +kernel
  · decide +kernel

private theorem prime_54346923783128822033385022689299652510789697 : Nat.Prime 54346923783128822033385022689299652510789697 := by
  apply pocklington_prime 146 54346923783128822033385022689299652510789697 3 189736027279910826816 [(286434392889194071146181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_286434392889194071146181
  · decide +kernel
  · decide +kernel

private theorem prime_1180255262340644967040377300225886867377878491 : Nat.Prime 1180255262340644967040377300225886867377878491 := by
  apply pocklington_prime 150 1180255262340644967040377300225886867377878491 2 292494420427627830 [(342817862449, 1), (11770500140328647, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_342817862449
    · exact prime_11770500140328647
  · decide +kernel
  · decide +kernel

private theorem prime_2854495385411919762116496381035264358442074113 : Nat.Prime 2854495385411919762116496381035264358442074113 := by
  apply pocklington_prime 151 2854495385411919762116496381035264358442074113 3 37778931862957161709567 [(2, 76)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_3844815826238691055385197298596714515071097181 : Nat.Prime 3844815826238691055385197298596714515071097181 := by
  apply pocklington_prime 152 3844815826238691055385197298596714515071097181 3 629204526004649615820 [(421345840459, 1), (14502570731911, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_421345840459
    · exact prime_14502570731911
  · decide +kernel
  · decide +kernel

private theorem prime_6360813211983957007218787070803966254645071419 : Nat.Prime 6360813211983957007218787070803966254645071419 := by
  apply pocklington_prime 153 6360813211983957007218787070803966254645071419 2 12440325942 [(4173903223212719, 1), (122500682429540578441, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_4173903223212719
    · exact prime_122500682429540578441
  · decide +kernel
  · decide +kernel

private theorem prime_7008531058606134366351354208075730417605687061 : Nat.Prime 7008531058606134366351354208075730417605687061 := by
  apply pocklington_prime 153 7008531058606134366351354208075730417605687061 3 7152869123066868651380 [(979820955482707363449737, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_979820955482707363449737
  · decide +kernel
  · decide +kernel

private theorem prime_12125649124004480225520284637217137450334954727 : Nat.Prime 12125649124004480225520284637217137450334954727 := by
  apply pocklington_prime 154 12125649124004480225520284637217137450334954727 2 55604764811565146542114 [(218068526413090515605059, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_218068526413090515605059
  · decide +kernel
  · decide +kernel

private theorem prime_37893029927807262180467058770445642408510705803 : Nat.Prime 37893029927807262180467058770445642408510705803 := by
  apply pocklington_prime 155 37893029927807262180467058770445642408510705803 2 33195688554888146 [(1141504562110594365761526141437, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1141504562110594365761526141437
  · decide +kernel
  · decide +kernel

private theorem prime_82603632330422656489804747146588072976635680269 : Nat.Prime 82603632330422656489804747146588072976635680269 := by
  apply pocklington_prime 156 82603632330422656489804747146588072976635680269 2 2675445636 [(30874719044533281067873937972473185763, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_30874719044533281067873937972473185763
  · decide +kernel
  · decide +kernel

private theorem prime_164309144186724605822604107161663474799516846681 : Nat.Prime 164309144186724605822604107161663474799516846681 := by
  apply pocklington_prime 157 164309144186724605822604107161663474799516846681 3 54881408440 [(2993894450911519023373739552695478797, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2993894450911519023373739552695478797
  · decide +kernel
  · decide +kernel

private theorem prime_182687704666362864775461208552445184771578920961 : Nat.Prime 182687704666362864775461208552445184771578920961 := by
  apply pocklington_prime 158 182687704666362864775461208552445184771578920961 3 302231454903657293676545 [(2, 79)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_216369969683172731782792581732918506525243702069 : Nat.Prime 216369969683172731782792581732918506525243702069 := by
  apply pocklington_prime 158 216369969683172731782792581732918506525243702069 2 235411339930988 [(919114473188091363000818664369911, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_919114473188091363000818664369911
  · decide +kernel
  · decide +kernel

private theorem prime_222910318160052981430359685869937280354150460599 : Nat.Prime 222910318160052981430359685869937280354150460599 := by
  apply pocklington_prime 158 222910318160052981430359685869937280354150460599 2 284350935811553432342722 [(783926796385791729920059, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_783926796385791729920059
  · decide +kernel
  · decide +kernel

private theorem prime_624995112502598857880537626458594386886925770211 : Nat.Prime 624995112502598857880537626458594386886925770211 := by
  apply pocklington_prime 159 624995112502598857880537626458594386886925770211 2 5578777959840690 [(3639296327, 1), (149123563093, 1), (206430494819, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_3639296327
    · exact prime_149123563093
    · exact prime_206430494819
  · decide +kernel
  · decide +kernel

private theorem prime_783733531954561074042169405795272886848798676417 : Nat.Prime 783733531954561074042169405795272886848798676417 := by
  apply pocklington_prime 160 783733531954561074042169405795272886848798676417 2 2839666596301248 [(1689680011717, 1), (163341526173556067101, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1689680011717
    · exact prime_163341526173556067101
  · decide +kernel
  · decide +kernel

private theorem prime_5845296257595668545524969937697507923682374822769 : Nat.Prime 5845296257595668545524969937697507923682374822769 := by
  apply pocklington_prime 162 5845296257595668545524969937697507923682374822769 3 10563903057320144 [(3263089108439141, 1), (169571626806830167, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3263089108439141
    · exact prime_169571626806830167
  · decide +kernel
  · decide +kernel

private theorem prime_8466824428043025211364327026676258296637144215469 : Nat.Prime 8466824428043025211364327026676258296637144215469 := by
  apply pocklington_prime 163 8466824428043025211364327026676258296637144215469 2 49857596281030087916 [(169820148976265398248568678673, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_169820148976265398248568678673
  · decide +kernel
  · decide +kernel

private theorem prime_11540260242834787882865066735032698943809785214781 : Nat.Prime 11540260242834787882865066735032698943809785214781 := by
  apply pocklington_prime 163 11540260242834787882865066735032698943809785214781 3 1917280860 [(591933423144466301, 1), (10168502577346102309373, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_591933423144466301
    · exact prime_10168502577346102309373
  · decide +kernel
  · decide +kernel

private theorem prime_11692013098647223345629483497433542615764159168513 : Nat.Prime 11692013098647223345629483497433542615764159168513 := by
  apply pocklington_prime 164 11692013098647223345629483497433542615764159168513 5 2417851639229258349412353 [(2, 82)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_28823703291241135239378075616078003806433692452377 : Nat.Prime 28823703291241135239378075616078003806433692452377 := by
  apply pocklington_prime 165 28823703291241135239378075616078003806433692452377 3 5885138966070216 [(27059992801861, 1), (180994500674494909151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_27059992801861
    · exact prime_180994500674494909151
  · decide +kernel
  · decide +kernel

private theorem prime_338185169333173240514923562972860728644080494968033 : Nat.Prime 338185169333173240514923562972860728644080494968033 := by
  apply pocklington_prime 168 338185169333173240514923562972860728644080494968033 2 10142372842246010272 [(33343791891038659689049690719331, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_33343791891038659689049690719331
  · decide +kernel
  · decide +kernel

private theorem prime_4337164459554189228512446723299955772556035600216861 : Nat.Prime 4337164459554189228512446723299955772556035600216861 := by
  apply pocklington_prime 172 4337164459554189228512446723299955772556035600216861 2 5134120456281728354620 [(844772633693772615371978758153, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_844772633693772615371978758153
  · decide +kernel
  · decide +kernel

private theorem prime_4594583710560491645635751526549285859358477604635696339 : Nat.Prime 4594583710560491645635751526549285859358477604635696339 := by
  apply pocklington_prime 182 4594583710560491645635751526549285859358477604635696339 2 13586 [(338185169333173240514923562972860728644080494968033, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_338185169333173240514923562972860728644080494968033
  · decide +kernel
  · decide +kernel

private theorem prime_9424378100280679642492512595407253389178938079908232331 : Nat.Prime 9424378100280679642492512595407253389178938079908232331 := by
  apply pocklington_prime 183 9424378100280679642492512595407253389178938079908232331 2 114091570 [(82603632330422656489804747146588072976635680269, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_82603632330422656489804747146588072976635680269
  · decide +kernel
  · decide +kernel

private theorem prime_37039384484592776011496295016981622297628544025851992941 : Nat.Prime 37039384484592776011496295016981622297628544025851992941 := by
  apply pocklington_prime 185 37039384484592776011496295016981622297628544025851992941 3 8540 [(4337164459554189228512446723299955772556035600216861, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4337164459554189228512446723299955772556035600216861
  · decide +kernel
  · decide +kernel

private theorem prime_381245244168307683916110189448251815510606591683179198413 : Nat.Prime 381245244168307683916110189448251815510606591683179198413 := by
  apply pocklington_prime 188 381245244168307683916110189448251815510606591683179198413 3 2301545309916664309926028 [(165647507579206439029113385183729, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_165647507579206439029113385183729
  · decide +kernel
  · decide +kernel

private theorem prime_755329623338365767690003976874558819319370593128035091773 : Nat.Prime 755329623338365767690003976874558819319370593128035091773 := by
  apply pocklington_prime 189 755329623338365767690003976874558819319370593128035091773 3 93175291752486797196 [(6303162421, 1), (1286107462301499088611236017, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_6303162421
    · exact prime_1286107462301499088611236017
  · decide +kernel
  · decide +kernel

private theorem prime_6186839483188081057359578944798746943282056698405817114377 : Nat.Prime 6186839483188081057359578944798746943282056698405817114377 := by
  apply pocklington_prime 192 6186839483188081057359578944798746943282056698405817114377 2 972649137304 [(6360813211983957007218787070803966254645071419, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_6360813211983957007218787070803966254645071419
  · decide +kernel
  · decide +kernel

private theorem prime_71480402861675621827588464800435686040398437348131862678029 : Nat.Prime 71480402861675621827588464800435686040398437348131862678029 := by
  apply pocklington_prime 196 71480402861675621827588464800435686040398437348131862678029 3 114369538948 [(624995112502598857880537626458594386886925770211, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_624995112502598857880537626458594386886925770211
  · decide +kernel
  · decide +kernel

private theorem prime_1267414748406860844837814708626360987524116889239516863392899 : Nat.Prime 1267414748406860844837814708626360987524116889239516863392899 := by
  apply pocklington_prime 200 1267414748406860844837814708626360987524116889239516863392899 2 60128334223081455391806 [(21078494270349144640203795405271495583, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_21078494270349144640203795405271495583
  · decide +kernel
  · decide +kernel

private theorem prime_2975591535078494718909305165623136593204335955651117007329441 : Nat.Prime 2975591535078494718909305165623136593204335955651117007329441 := by
  apply pocklington_prime 201 2975591535078494718909305165623136593204335955651117007329441 3 11032424407258437715947384480 [(269713294669918387873542906279953, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_269713294669918387873542906279953
  · decide +kernel
  · decide +kernel

private theorem prime_13069986864076131112511481053390016640271992301459565850340749 : Nat.Prime 13069986864076131112511481053390016640271992301459565850340749 := by
  apply pocklington_prime 204 13069986864076131112511481053390016640271992301459565850340749 3 16480129423118499902284978236 [(793075498893923446306659551766893, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_793075498893923446306659551766893
  · decide +kernel
  · decide +kernel

private theorem prime_58387494976689811946050543144059712425518768137696747285724137 : Nat.Prime 58387494976689811946050543144059712425518768137696747285724137 := by
  apply pocklington_prime 206 58387494976689811946050543144059712425518768137696747285724137 2 1540850522851512 [(37893029927807262180467058770445642408510705803, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_37893029927807262180467058770445642408510705803
  · decide +kernel
  · decide +kernel

private theorem prime_61215612744362229891517172886374051822671685076055638391932761 : Nat.Prime 61215612744362229891517172886374051822671685076055638391932761 := by
  apply pocklington_prime 206 61215612744362229891517172886374051822671685076055638391932761 3 718164036486390269261480 [(85239039598611688861510293506586525887, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_85239039598611688861510293506586525887
  · decide +kernel
  · decide +kernel

private theorem prime_146077849095258012979038455861030312917057687842761187789973177 : Nat.Prime 146077849095258012979038455861030312917057687842761187789973177 := by
  apply pocklington_prime 207 146077849095258012979038455861030312917057687842761187789973177 3 153816235103457660264 [(949690707206591257658731804641172954333459, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_949690707206591257658731804641172954333459
  · decide +kernel
  · decide +kernel

private theorem prime_2664114949855619584109608289419788421246686434900528907621879971 : Nat.Prime 2664114949855619584109608289419788421246686434900528907621879971 := by
  apply pocklington_prime 211 2664114949855619584109608289419788421246686434900528907621879971 2 430610 [(6186839483188081057359578944798746943282056698405817114377, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_6186839483188081057359578944798746943282056698405817114377
  · decide +kernel
  · decide +kernel

private theorem prime_62445757679625501623613464788119810740822352982203619037814633403 : Nat.Prime 62445757679625501623613464788119810740822352982203619037814633403 := by
  apply pocklington_prime 216 62445757679625501623613464788119810740822352982203619037814633403 2 3363523878 [(527139582257152360326147113, 1), (35219468381230647874180972343, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_527139582257152360326147113
    · exact prime_35219468381230647874180972343
  · decide +kernel
  · decide +kernel

private theorem prime_454615927419808773958577474395365170636625613457385422816486990269 : Nat.Prime 454615927419808773958577474395365170636625613457385422816486990269 := by
  apply pocklington_prime 219 454615927419808773958577474395365170636625613457385422816486990269 2 5457992413527644230493652 [(83293616585659291522031653667513694677459, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_83293616585659291522031653667513694677459
  · decide +kernel
  · decide +kernel

private theorem prime_350000113790274485117608195498144854771206594206143335374881117929449 : Nat.Prime 350000113790274485117608195498144854771206594206143335374881117929449 := by
  apply pocklington_prime 228 350000113790274485117608195498144854771206594206143335374881117929449 3 206373316928224641092885951530344 [(1695956236008952420180894674164854417, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1695956236008952420180894674164854417
  · decide +kernel
  · decide +kernel

private theorem prime_1459317127017586164407033692809122197743568219198207207240923238763491 : Nat.Prime 1459317127017586164407033692809122197743568219198207207240923238763491 := by
  apply pocklington_prime 230 1459317127017586164407033692809122197743568219198207207240923238763491 2 3210 [(454615927419808773958577474395365170636625613457385422816486990269, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_454615927419808773958577474395365170636625613457385422816486990269
  · decide +kernel
  · decide +kernel

private theorem prime_278250615653964496453789380561052231353575125393909944975170902735006837 : Nat.Prime 278250615653964496453789380561052231353575125393909944975170902735006837 := by
  apply pocklington_prime 238 278250615653964496453789380561052231353575125393909944975170902735006837 3 335375549154100768164744574559696508 [(829668758965227674886213854084617667, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_829668758965227674886213854084617667
  · decide +kernel
  · decide +kernel

private theorem prime_6144793408643039671781838523123136564262878350989411988346808108641719181 : Nat.Prime 6144793408643039671781838523123136564262878350989411988346808108641719181 := by
  apply pocklington_prime 242 6144793408643039671781838523123136564262878350989411988346808108641719181 3 1337399380605351620 [(4594583710560491645635751526549285859358477604635696339, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4594583710560491645635751526549285859358477604635696339
  · decide +kernel
  · decide +kernel

private theorem prime_117504538593074400427737928388882587654502667373845200897650126031087933453 : Nat.Prime 117504538593074400427737928388882587654502667373845200897650126031087933453 := by
  apply pocklington_prime 247 117504538593074400427737928388882587654502667373845200897650126031087933453 2 304624331614411328717332 [(349411383010507, 1), (1103959148965448509169614606248578773, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_349411383010507
    · exact prime_1103959148965448509169614606248578773
  · decide +kernel
  · decide +kernel

private theorem prime_714696272793328144398266086141957836924682538824991661733398808429300038647 : Nat.Prime 714696272793328144398266086141957836924682538824991661733398808429300038647 := by
  apply pocklington_prime 249 714696272793328144398266086141957836924682538824991661733398808429300038647 2 11445073282 [(62445757679625501623613464788119810740822352982203619037814633403, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_62445757679625501623613464788119810740822352982203619037814633403
  · decide +kernel
  · decide +kernel

private theorem prime_26095945016530583732316173529641316659983290289218201172432025174287545591181 : Nat.Prime 26095945016530583732316173529641316659983290289218201172432025174287545591181 := by
  apply pocklington_prime 254 26095945016530583732316173529641316659983290289218201172432025174287545591181 2 92896792116100159843432056554119860 [(280913306284209512537014865939323350314063, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_280913306284209512537014865939323350314063
  · decide +kernel
  · decide +kernel

private theorem prime_13336720310605842975259952816448849283990680938489330771771124722348868478590337 : Nat.Prime 13336720310605842975259952816448849283990680938489330771771124722348868478590337 := by
  apply pocklington_prime 263 13336720310605842975259952816448849283990680938489330771771124722348868478590337 3 64415498335172784732288 [(204962740230135290131909, 1), (1010145082205879109459017954438383, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_204962740230135290131909
    · exact prime_1010145082205879109459017954438383
  · decide +kernel
  · decide +kernel

private theorem prime_18619036413957272264883441567192329032271546458004763406349665089689393272516381 : Nat.Prime 18619036413957272264883441567192329032271546458004763406349665089689393272516381 := by
  apply pocklington_prime 264 18619036413957272264883441567192329032271546458004763406349665089689393272516381 3 86051851101244988730759555775020 [(216369969683172731782792581732918506525243702069, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_216369969683172731782792581732918506525243702069
  · decide +kernel
  · decide +kernel

private theorem prime_369318777768986567474423605441467763425794698617365769175220216931933959983220981 : Nat.Prime 369318777768986567474423605441467763425794698617365769175220216931933959983220981 := by
  apply pocklington_prime 268 369318777768986567474423605441467763425794698617365769175220216931933959983220981 3 440920978385390984155707773780 [(187995956531839247917, 1), (4455455585818145628899366680973, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_187995956531839247917
    · exact prime_4455455585818145628899366680973
  · decide +kernel
  · decide +kernel

private theorem prime_5826957718315520568633040017293555450660222118573613540472014058220207820032015817 : Nat.Prime 5826957718315520568633040017293555450660222118573613540472014058220207820032015817 := by
  apply pocklington_prime 272 5826957718315520568633040017293555450660222118573613540472014058220207820032015817 3 618285647743905815288334936 [(9424378100280679642492512595407253389178938079908232331, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_9424378100280679642492512595407253389178938079908232331
  · decide +kernel
  · decide +kernel

private theorem prime_1438162357094018237623322621379307302244907642412634963262500830763644613114911285323 : Nat.Prime 1438162357094018237623322621379307302244907642412634963262500830763644613114911285323 := by
  apply pocklington_prime 280 1438162357094018237623322621379307302244907642412634963262500830763644613114911285323 2 169858530706113519806372682085327538 [(8466824428043025211364327026676258296637144215469, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_8466824428043025211364327026676258296637144215469
  · decide +kernel
  · decide +kernel

private theorem prime_27187150285995102227753931297087386696228777572312655423097754219006539355466577665441 : Nat.Prime 27187150285995102227753931297087386696228777572312655423097754219006539355466577665441 := by
  apply pocklington_prime 284 27187150285995102227753931297087386696228777572312655423097754219006539355466577665441 3 220231246725677202390876640 [(184819450638039675781, 1), (667939420704366317264748218998817585191, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_184819450638039675781
    · exact prime_667939420704366317264748218998817585191
  · decide +kernel
  · decide +kernel

private theorem prime_813672329919907795509032808672504412860070139160393241021029067559172251750472021321961 : Nat.Prime 813672329919907795509032808672504412860070139160393241021029067559172251750472021321961 := by
  apply pocklington_prime 289 813672329919907795509032808672504412860070139160393241021029067559172251750472021321961 3 501860431791374614171504193640 [(24981600608433818934196097063, 1), (64900244165820193740088053703, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_24981600608433818934196097063
    · exact prime_64900244165820193740088053703
  · decide +kernel
  · decide +kernel

private theorem prime_19374604600475631905788312572374943948829658143534071951076650300376107132677427609991909 : Nat.Prime 19374604600475631905788312572374943948829658143534071951076650300376107132677427609991909 := by
  apply pocklington_prime 294 19374604600475631905788312572374943948829658143534071951076650300376107132677427609991909 3 24720908077209746612601210650826388298724 [(783733531954561074042169405795272886848798676417, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_783733531954561074042169405795272886848798676417
  · decide +kernel
  · decide +kernel

private theorem prime_97026211369845882848170303434409577614570373076103185707032773895893503496049562567126731 : Nat.Prime 97026211369845882848170303434409577614570373076103185707032773895893503496049562567126731 := by
  apply pocklington_prime 296 97026211369845882848170303434409577614570373076103185707032773895893503496049562567126731 2 66487406728473642030 [(1459317127017586164407033692809122197743568219198207207240923238763491, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1459317127017586164407033692809122197743568219198207207240923238763491
  · decide +kernel
  · decide +kernel

private theorem prime_368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301 : Nat.Prime 368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301 := by
  apply pocklington_prime 308 368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301 3 256139100 [(1438162357094018237623322621379307302244907642412634963262500830763644613114911285323, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1438162357094018237623322621379307302244907642412634963262500830763644613114911285323
  · decide +kernel
  · decide +kernel

private theorem prime_9731897901257744464208077526282782988129079026661029273172653543534128886917452489880241039129 : Nat.Prime 9731897901257744464208077526282782988129079026661029273172653543534128886917452489880241039129 := by
  apply pocklington_prime 313 9731897901257744464208077526282782988129079026661029273172653543534128886917452489880241039129 3 3652957205088001155771632924168 [(2664114949855619584109608289419788421246686434900528907621879971, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2664114949855619584109608289419788421246686434900528907621879971
  · decide +kernel
  · decide +kernel

private theorem prime_35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081 : Nat.Prime 35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081 := by
  apply pocklington_prime 325 35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081 2 306312650518838066156360 [(117504538593074400427737928388882587654502667373845200897650126031087933453, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_117504538593074400427737928388882587654502667373845200897650126031087933453
  · decide +kernel
  · decide +kernel

private theorem prime_76492727843197005865284160090907981705191034057044790706811662471390236362642040538238425917141789 : Nat.Prime 76492727843197005865284160090907981705191034057044790706811662471390236362642040538238425917141789 := by
  apply pocklington_prime 326 76492727843197005865284160090907981705191034057044790706811662471390236362642040538238425917141789 3 107028301049104174417604 [(714696272793328144398266086141957836924682538824991661733398808429300038647, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_714696272793328144398266086141957836924682538824991661733398808429300038647
  · decide +kernel
  · decide +kernel

private theorem prime_562428917603422426410519249158018509055198515761927106454643936887015984608067863534177571963311973 : Nat.Prime 562428917603422426410519249158018509055198515761927106454643936887015984608067863534177571963311973 := by
  apply pocklington_prime 329 562428917603422426410519249158018509055198515761927106454643936887015984608067863534177571963311973 3 1945227049215973445957713280317887126393116 [(2014452405251650875436021, 1), (143529222133682043846207484116227, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2014452405251650875436021
    · exact prime_143529222133682043846207484116227
  · decide +kernel
  · decide +kernel

private theorem prime_1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117 : Nat.Prime 1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117 := by
  apply pocklington_prime 340 1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117 3 49236 [(35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081
  · decide +kernel
  · decide +kernel

private theorem prime_2271687140040362425129315704815311729266645866088365032310978935286770440549801619604590786566296492897 : Nat.Prime 2271687140040362425129315704815311729266645866088365032310978935286770440549801619604590786566296492897 := by
  apply pocklington_prime 341 2271687140040362425129315704815311729266645866088365032310978935286770440549801619604590786566296492897 3 23413128349216 [(97026211369845882848170303434409577614570373076103185707032773895893503496049562567126731, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_97026211369845882848170303434409577614570373076103185707032773895893503496049562567126731
  · decide +kernel
  · decide +kernel

private theorem prime_25796317769853123167348178493445270469977633618406792176952599487848358776758422172369429398977027543539 : Nat.Prime 25796317769853123167348178493445270469977633618406792176952599487848358776758422172369429398977027543539 := by
  apply pocklington_prime 344 25796317769853123167348178493445270469977633618406792176952599487848358776758422172369429398977027543539 2 210846667225479038268026278111093604766594 [(103660913567098747, 1), (1180255262340644967040377300225886867377878491, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_103660913567098747
    · exact prime_1180255262340644967040377300225886867377878491
  · decide +kernel
  · decide +kernel

private theorem prime_140802255493437183965016513476342857498987739064421026383093570744323715776883281154418997937889133627153 : Nat.Prime 140802255493437183965016513476342857498987739064421026383093570744323715776883281154418997937889133627153 := by
  apply pocklington_plus 346 140802255493437183965016513476342857498987739064421026383093570744323715776883281154418997937889133627153 5 1189979493698341317759239440885862 (70401127746718591982508256738171428749493869532210513191546785372161857888441640577209498968944566813575, 70401127746718591982508256738171428749493869532210513191546785372161857888441640577209498968944566813576) [(9758097142855842526436021, 1), (12125649124004480225520284637217137450334954727, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_9758097142855842526436021
    · exact prime_12125649124004480225520284637217137450334954727
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_231211221365136401660508426634634156276006399514316762272841324333642070061489755389098909697453461772997 : Nat.Prime 231211221365136401660508426634634156276006399514316762272841324333642070061489755389098909697453461772997 := by
  apply pocklington_prime 347 231211221365136401660508426634634156276006399514316762272841324333642070061489755389098909697453461772997 3 182427434788626762469085922560675878287738604 [(1267414748406860844837814708626360987524116889239516863392899, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1267414748406860844837814708626360987524116889239516863392899
  · decide +kernel
  · decide +kernel

private theorem prime_690334244203667768780188232261447302669446513889511437469473686404677228258113619758096230361214201159016493949 : Nat.Prime 690334244203667768780188232261447302669446513889511437469473686404677228258113619758096230361214201159016493949 := by
  apply pocklington_prime 369 690334244203667768780188232261447302669446513889511437469473686404677228258113619758096230361214201159016493949 3 11823323546921676706315645518776917502718180210204 [(58387494976689811946050543144059712425518768137696747285724137, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_58387494976689811946050543144059712425518768137696747285724137
  · decide +kernel
  · decide +kernel

private theorem prime_1231312693637327475383720003129487931408741852202045208374953444316525475550246778962497737069179202636323133325313 : Nat.Prime 1231312693637327475383720003129487931408741852202045208374953444316525475550246778962497737069179202636323133325313 := by
  apply pocklington_prime 380 1231312693637327475383720003129487931408741852202045208374953444316525475550246778962497737069179202636323133325313 5 784637716923335095479473677900958302012794430558004314113 [(2, 190)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_48698495109146965626345307653078909639002778865591617374775202559293242639821112066517085850802399245624362755906637 : Nat.Prime 48698495109146965626345307653078909639002778865591617374775202559293242639821112066517085850802399245624362755906637 := by
  apply pocklington_plus 385 48698495109146965626345307653078909639002778865591617374775202559293242639821112066517085850802399245624362755906637 2 1887808002042 (48698495109146965626345307653078909639002778865591617374775202559293242639821112066517085850802399245624362755906634, 48698495109146965626345307653078909639002778865591617374775202559293242639821112066517085850802399245624362755906635) [(25796317769853123167348178493445270469977633618406792176952599487848358776758422172369429398977027543539, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_25796317769853123167348178493445270469977633618406792176952599487848358776758422172369429398977027543539
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_2462843654525988669239501269502065212007715024348408715241952545162751012208749156397095709314494853176239820644242950333121 : Nat.Prime 2462843654525988669239501269502065212007715024348408715241952545162751012208749156397095709314494853176239820644242950333121 := by
  apply pocklington_prime 410 2462843654525988669239501269502065212007715024348408715241952545162751012208749156397095709314494853176239820644242950333121 3 20968269639363907642420815017753966090239536320 [(526919266374579772487192716159, 1), (222910318160052981430359685869937280354150460599, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_526919266374579772487192716159
    · exact prime_222910318160052981430359685869937280354150460599
  · decide +kernel
  · decide +kernel

private theorem prime_102491959518230934106402461165333403713978034815914919073091476928896157668528626207337752599971958796145811266535097326647423830281 : Nat.Prime 102491959518230934106402461165333403713978034815914919073091476928896157668528626207337752599971958796145811266535097326647423830281 := by
  apply pocklington_plus 436 102491959518230934106402461165333403713978034815914919073091476928896157668528626207337752599971958796145811266535097326647423830281 3 3927505191067308759516387779377461092233530608936870322 (102491959518230934106402461165333403713978034815914919073091476928896157668528626207337752599971958796145811266535097326647423830279, 102491959518230934106402461165333403713978034815914919073091476928896157668528626207337752599971958796145811266535097326647423830280) [(26095945016530583732316173529641316659983290289218201172432025174287545591181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_26095945016530583732316173529641316659983290289218201172432025174287545591181
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_372141426839350727961253789638658321589064376671906846864122981980486452795766387922536388620964160938928854673786761803650320718322728961 : Nat.Prime 372141426839350727961253789638658321589064376671906846864122981980486452795766387922536388620964160938928854673786761803650320718322728961 := by
  apply pocklington_prime 457 372141426839350727961253789638658321589064376671906846864122981980486452795766387922536388620964160938928854673786761803650320718322728961 11 431359146674410236714672241392314090778194310760649159697657763987455 [(2, 229)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2
  · decide +kernel
  · decide +kernel

private theorem case_373_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 373 ∣ p - 1 → 4 * 373 ∣ q - 1 →
      p * q ∣ 2 ^ 373 - 2 ^ ((373 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (1493, 1), (6996402304983061, 1), (368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_1493
    · exact prime_6996402304983061
    · exact prime_368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_373_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 373 ∣ p - 1 → 4 * 373 ∣ q - 1 →
      p * q ∣ 2 ^ 373 + 2 ^ ((373 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(10856405213, 1), (1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_10856405213
    · exact prime_1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · decide +kernel

private theorem case_379_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 379 ∣ p - 1 → 4 * 379 ∣ q - 1 →
      p * q ∣ 2 ^ 379 - 2 ^ ((379 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (4549, 1), (10219357, 1), (273417303839929, 1), (19374604600475631905788312572374943948829658143534071951076650300376107132677427609991909, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_4549
    · exact prime_10219357
    · exact prime_273417303839929
    · exact prime_19374604600475631905788312572374943948829658143534071951076650300376107132677427609991909
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_379_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 379 ∣ p - 1 → 4 * 379 ∣ q - 1 →
      p * q ∣ 2 ^ 379 + 2 ^ ((379 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(1231312693637327475383720003129487931408741852202045208374953444316525475550246778962497737069179202636323133325313, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1231312693637327475383720003129487931408741852202045208374953444316525475550246778962497737069179202636323133325313
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    decide +kernel

private theorem case_381_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 381 ∣ p - 1 → 4 * 381 ∣ q - 1 →
      p * q ∣ 2 ^ 381 - 2 ^ ((381 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (18797, 1), (72118729, 1), (2792688414613, 1), (8988357880501, 1), (198168459411337, 1), (146077849095258012979038455861030312917057687842761187789973177, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_18797
    · exact prime_72118729
    · exact prime_2792688414613
    · exact prime_8988357880501
    · exact prime_198168459411337
    · exact prime_146077849095258012979038455861030312917057687842761187789973177
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_381_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 381 ∣ p - 1 → 4 * 381 ∣ q - 1 →
      p * q ∣ 2 ^ 381 + 2 ^ ((381 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (509, 1), (26417, 1), (124347733, 1), (140385293, 1), (118996959723157, 1), (64502434019215168363033, 1), (90133566917913517709497, 1), (2333058913172380761753692385973, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_509
    · exact prime_26417
    · exact prime_124347733
    · exact prime_140385293
    · exact prime_118996959723157
    · exact prime_64502434019215168363033
    · exact prime_90133566917913517709497
    · exact prime_2333058913172380761753692385973
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_397_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 397 ∣ p - 1 → 4 * 397 ∣ q - 1 →
      p * q ∣ 2 ^ 397 - 2 ^ ((397 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (11117, 1), (70290725429, 1), (296904314911204768361866863639017, 1), (278250615653964496453789380561052231353575125393909944975170902735006837, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_11117
    · exact prime_70290725429
    · exact prime_296904314911204768361866863639017
    · exact prime_278250615653964496453789380561052231353575125393909944975170902735006837
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_397_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 397 ∣ p - 1 → 4 * 397 ∣ q - 1 →
      p * q ∣ 2 ^ 397 + 2 ^ ((397 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(14293, 1), (25409, 1), (6312301, 1), (140802255493437183965016513476342857498987739064421026383093570744323715776883281154418997937889133627153, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_14293
    · exact prime_25409
    · exact prime_6312301
    · exact prime_140802255493437183965016513476342857498987739064421026383093570744323715776883281154418997937889133627153
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_399_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 399 ∣ p - 1 → 4 * 399 ∣ q - 1 →
      p * q ∣ 2 ^ 399 - 2 ^ ((399 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (113, 1), (1429, 1), (2129, 1), (25537, 1), (131101, 1), (160969, 1), (525313, 1), (568177, 1), (12828649, 1), (104038692997, 1), (126848469231149, 1), (679253585011429, 1), (84350684843543413, 1), (185155691294150619421, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_113
    · exact prime_1429
    · exact prime_2129
    · exact prime_25537
    · exact prime_131101
    · exact prime_160969
    · exact prime_525313
    · exact prime_568177
    · exact prime_12828649
    · exact prime_104038692997
    · exact prime_126848469231149
    · exact prime_679253585011429
    · exact prime_84350684843543413
    · exact prime_185155691294150619421
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_399_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 399 ∣ p - 1 → 4 * 399 ∣ q - 1 →
      p * q ∣ 2 ^ 399 + 2 ^ ((399 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (229, 1), (457, 1), (1597, 1), (14449, 1), (186733, 1), (275415303169, 1), (3713714829105113122459933, 1), (449329386292232535250647435097, 1), (42965845405183475755389522097684729, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_229
    · exact prime_457
    · exact prime_1597
    · exact prime_14449
    · exact prime_186733
    · exact prime_275415303169
    · exact prime_3713714829105113122459933
    · exact prime_449329386292232535250647435097
    · exact prime_42965845405183475755389522097684729
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_403_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 403 ∣ p - 1 → 4 * 403 ∣ q - 1 →
      p * q ∣ 2 ^ 403 - 2 ^ ((403 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (1613, 1), (8681, 1), (25793, 1), (49477, 1), (231211221365136401660508426634634156276006399514316762272841324333642070061489755389098909697453461772997, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_1613
    · exact prime_8681
    · exact prime_25793
    · exact prime_49477
    · exact prime_231211221365136401660508426634634156276006399514316762272841324333642070061489755389098909697453461772997
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_403_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 403 ∣ p - 1 → 4 * 403 ∣ q - 1 →
      p * q ∣ 2 ^ 403 + 2 ^ ((403 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(53, 1), (157, 1), (5581, 1), (384773, 1), (3604799537, 1), (24829930066167773, 1), (207728898616807400249, 1), (7083216645267849385001, 1), (8778333171415791489415008872975671482469, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_53
    · exact prime_157
    · exact prime_5581
    · exact prime_384773
    · exact prime_3604799537
    · exact prime_24829930066167773
    · exact prime_207728898616807400249
    · exact prime_7083216645267849385001
    · exact prime_8778333171415791489415008872975671482469
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_409_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 409 ∣ p - 1 → 4 * 409 ∣ q - 1 →
      p * q ∣ 2 ^ 409 - 2 ^ ((409 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(1637, 1), (9817, 1), (8878514532229, 1), (694786550303622241850993, 1), (13336720310605842975259952816448849283990680938489330771771124722348868478590337, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_1637
    · exact prime_9817
    · exact prime_8878514532229
    · exact prime_694786550303622241850993
    · exact prime_13336720310605842975259952816448849283990680938489330771771124722348868478590337
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_409_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 409 ∣ p - 1 → 4 * 409 ∣ q - 1 →
      p * q ∣ 2 ^ 409 + 2 ^ ((409 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (4909, 1), (1531297, 1), (1856861, 1), (2920693541, 1), (348355901370793093, 1), (18619036413957272264883441567192329032271546458004763406349665089689393272516381, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_4909
    · exact prime_1531297
    · exact prime_1856861
    · exact prime_2920693541
    · exact prime_348355901370793093
    · exact prime_18619036413957272264883441567192329032271546458004763406349665089689393272516381
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_417_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 417 ∣ p - 1 → 4 * 417 ∣ q - 1 →
      p * q ∣ 2 ^ 417 - 2 ^ ((417 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (557, 1), (1669, 1), (10009, 1), (8468437, 1), (575563253225402647909054046710513, 1), (458830307187721731781832219556946069, 1), (1251163891299967635860272509229764287909, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_557
    · exact prime_1669
    · exact prime_10009
    · exact prime_8468437
    · exact prime_575563253225402647909054046710513
    · exact prime_458830307187721731781832219556946069
    · exact prime_1251163891299967635860272509229764287909
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_417_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 417 ∣ p - 1 → 4 * 417 ∣ q - 1 →
      p * q ∣ 2 ^ 417 + 2 ^ ((417 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (1408349, 1), (15736774913, 1), (61941520273, 1), (492717674609, 1), (2635018202833, 1), (12763660054721, 1), (2975591535078494718909305165623136593204335955651117007329441, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_1408349
    · exact prime_15736774913
    · exact prime_61941520273
    · exact prime_492717674609
    · exact prime_2635018202833
    · exact prime_12763660054721
    · exact prime_2975591535078494718909305165623136593204335955651117007329441
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_421_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 421 ∣ p - 1 → 4 * 421 ∣ q - 1 →
      p * q ∣ 2 ^ 421 - 2 ^ ((421 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (31142213, 1), (3457679737, 1), (164309144186724605822604107161663474799516846681, 1), (61215612744362229891517172886374051822671685076055638391932761, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_31142213
    · exact prime_3457679737
    · exact prime_164309144186724605822604107161663474799516846681
    · exact prime_61215612744362229891517172886374051822671685076055638391932761
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_421_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 421 ∣ p - 1 → 4 * 421 ∣ q - 1 →
      p * q ∣ 2 ^ 421 + 2 ^ ((421 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5442059869, 1), (13009023869226815161, 1), (76492727843197005865284160090907981705191034057044790706811662471390236362642040538238425917141789, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_5442059869
    · exact prime_13009023869226815161
    · exact prime_76492727843197005865284160090907981705191034057044790706811662471390236362642040538238425917141789
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_427_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 427 ∣ p - 1 → 4 * 427 ∣ q - 1 →
      p * q ∣ 2 ^ 427 - 2 ^ ((427 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (733, 1), (1709, 1), (117955793453, 1), (368140581013, 1), (58173423339751902869230813472914416283229, 1), (755329623338365767690003976874558819319370593128035091773, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_733
    · exact prime_1709
    · exact prime_117955793453
    · exact prime_368140581013
    · exact prime_58173423339751902869230813472914416283229
    · exact prime_755329623338365767690003976874558819319370593128035091773
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_427_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 427 ∣ p - 1 → 4 * 427 ∣ q - 1 →
      p * q ∣ 2 ^ 427 + 2 ^ ((427 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(113, 1), (3456749, 1), (5124001, 1), (667055378149, 1), (7008531058606134366351354208075730417605687061, 1), (37039384484592776011496295016981622297628544025851992941, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_113
    · exact prime_3456749
    · exact prime_5124001
    · exact prime_667055378149
    · exact prime_7008531058606134366351354208075730417605687061
    · exact prime_37039384484592776011496295016981622297628544025851992941
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_433_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 433 ∣ p - 1 → 4 * 433 ∣ q - 1 →
      p * q ∣ 2 ^ 433 - 2 ^ ((433 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(1733, 1), (5197, 1), (2462843654525988669239501269502065212007715024348408715241952545162751012208749156397095709314494853176239820644242950333121, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_1733
    · exact prime_5197
    · exact prime_2462843654525988669239501269502065212007715024348408715241952545162751012208749156397095709314494853176239820644242950333121
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_433_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 433 ∣ p - 1 → 4 * 433 ∣ q - 1 →
      p * q ∣ 2 ^ 433 + 2 ^ ((433 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (31177, 1), (239017, 1), (262063468403105021, 1), (2271687140040362425129315704815311729266645866088365032310978935286770440549801619604590786566296492897, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_31177
    · exact prime_239017
    · exact prime_262063468403105021
    · exact prime_2271687140040362425129315704815311729266645866088365032310978935286770440549801619604590786566296492897
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_439_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 439 ∣ p - 1 → 4 * 439 ∣ q - 1 →
      p * q ∣ 2 ^ 439 - 2 ^ ((439 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(695377, 1), (3629778570814574724017301853, 1), (562428917603422426410519249158018509055198515761927106454643936887015984608067863534177571963311973, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_695377
    · exact prime_3629778570814574724017301853
    · exact prime_562428917603422426410519249158018509055198515761927106454643936887015984608067863534177571963311973
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_439_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 439 ∣ p - 1 → 4 * 439 ∣ q - 1 →
      p * q ∣ 2 ^ 439 + 2 ^ ((439 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (150554282629, 1), (44210591644829, 1), (1568971170249692917853, 1), (27187150285995102227753931297087386696228777572312655423097754219006539355466577665441, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_150554282629
    · exact prime_44210591644829
    · exact prime_1568971170249692917853
    · exact prime_27187150285995102227753931297087386696228777572312655423097754219006539355466577665441
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_453_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 453 ∣ p - 1 → 4 * 453 ∣ q - 1 →
      p * q ∣ 2 ^ 453 - 2 ^ ((453 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (1398353017, 1), (4373689270176379261201, 1), (130530323901899210670077, 1), (5826957718315520568633040017293555450660222118573613540472014058220207820032015817, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_1398353017
    · exact prime_4373689270176379261201
    · exact prime_130530323901899210670077
    · exact prime_5826957718315520568633040017293555450660222118573613540472014058220207820032015817
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_453_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 453 ∣ p - 1 → 4 * 453 ∣ q - 1 →
      p * q ∣ 2 ^ 453 + 2 ^ ((453 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (5437, 1), (23557, 1), (611095419792177937, 1), (147350640513623971909, 1), (54346923783128822033385022689299652510789697, 1), (2854495385411919762116496381035264358442074113, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_5437
    · exact prime_23557
    · exact prime_611095419792177937
    · exact prime_147350640513623971909
    · exact prime_54346923783128822033385022689299652510789697
    · exact prime_2854495385411919762116496381035264358442074113
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_457_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 457 ∣ p - 1 → 4 * 457 ∣ q - 1 →
      p * q ∣ 2 ^ 457 - 2 ^ ((457 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(372141426839350727961253789638658321589064376671906846864122981980486452795766387922536388620964160938928854673786761803650320718322728961, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_372141426839350727961253789638658321589064376671906846864122981980486452795766387922536388620964160938928854673786761803650320718322728961
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    decide +kernel

private theorem case_457_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 457 ∣ p - 1 → 4 * 457 ∣ q - 1 →
      p * q ∣ 2 ^ 457 + 2 ^ ((457 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (71293, 1), (6196333979234679466021864314534473, 1), (5845296257595668545524969937697507923682374822769, 1), (28823703291241135239378075616078003806433692452377, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_71293
    · exact prime_6196333979234679466021864314534473
    · exact prime_5845296257595668545524969937697507923682374822769
    · exact prime_28823703291241135239378075616078003806433692452377
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_463_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 463 ∣ p - 1 → 4 * 463 ∣ q - 1 →
      p * q ∣ 2 ^ 463 - 2 ^ ((463 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(16694937341, 1), (10547461581281, 1), (92273133899101, 1), (3844815826238691055385197298596714515071097181, 1), (381245244168307683916110189448251815510606591683179198413, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_16694937341
    · exact prime_10547461581281
    · exact prime_92273133899101
    · exact prime_3844815826238691055385197298596714515071097181
    · exact prime_381245244168307683916110189448251815510606591683179198413
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_463_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 463 ∣ p - 1 → 4 * 463 ∣ q - 1 →
      p * q ∣ 2 ^ 463 + 2 ^ ((463 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (46475941, 1), (102491959518230934106402461165333403713978034815914919073091476928896157668528626207337752599971958796145811266535097326647423830281, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_5
    · exact prime_46475941
    · exact prime_102491959518230934106402461165333403713978034815914919073091476928896157668528626207337752599971958796145811266535097326647423830281
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_469_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 469 ∣ p - 1 → 4 * 469 ∣ q - 1 →
      p * q ∣ 2 ^ 469 - 2 ^ ((469 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (269, 1), (42875177, 1), (2559066073, 1), (8158354429, 1), (297829119706021674037, 1), (2050706655742110008392345075817, 1), (71480402861675621827588464800435686040398437348131862678029, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_269
    · exact prime_42875177
    · exact prime_2559066073
    · exact prime_8158354429
    · exact prime_297829119706021674037
    · exact prime_2050706655742110008392345075817
    · exact prime_71480402861675621827588464800435686040398437348131862678029
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_469_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 469 ∣ p - 1 → 4 * 469 ∣ q - 1 →
      p * q ∣ 2 ^ 469 + 2 ^ ((469 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(113, 1), (1877, 1), (15152453, 1), (9739278030221, 1), (48698495109146965626345307653078909639002778865591617374775202559293242639821112066517085850802399245624362755906637, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_113
    · exact prime_1877
    · exact prime_15152453
    · exact prime_9739278030221
    · exact prime_48698495109146965626345307653078909639002778865591617374775202559293242639821112066517085850802399245624362755906637
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_471_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 471 ∣ p - 1 → 4 * 471 ∣ q - 1 →
      p * q ∣ 2 ^ 471 - 2 ^ ((471 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (5653, 1), (167677, 1), (54994615633, 1), (3768143933833, 1), (182687704666362864775461208552445184771578920961, 1), (13069986864076131112511481053390016640271992301459565850340749, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_5653
    · exact prime_167677
    · exact prime_54994615633
    · exact prime_3768143933833
    · exact prime_182687704666362864775461208552445184771578920961
    · exact prime_13069986864076131112511481053390016640271992301459565850340749
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_471_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 471 ∣ p - 1 → 4 * 471 ∣ q - 1 →
      p * q ∣ 2 ^ 471 + 2 ^ ((471 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (3769, 1), (2790467761, 1), (1542530589829, 1), (5941035366826969, 1), (2203942033439148343973, 1), (497442758627359008183994483801, 1), (11540260242834787882865066735032698943809785214781, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_3769
    · exact prime_2790467761
    · exact prime_1542530589829
    · exact prime_5941035366826969
    · exact prime_2203942033439148343973
    · exact prime_497442758627359008183994483801
    · exact prime_11540260242834787882865066735032698943809785214781
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_481_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 481 ∣ p - 1 → 4 * 481 ∣ q - 1 →
      p * q ∣ 2 ^ 481 - 2 ^ ((481 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(53, 1), (157, 1), (593, 1), (481001, 1), (231769777, 1), (16441275231629, 1), (690334244203667768780188232261447302669446513889511437469473686404677228258113619758096230361214201159016493949, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_53
    · exact prime_157
    · exact prime_593
    · exact prime_481001
    · exact prime_231769777
    · exact prime_16441275231629
    · exact prime_690334244203667768780188232261447302669446513889511437469473686404677228258113619758096230361214201159016493949
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_481_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 481 ∣ p - 1 → 4 * 481 ∣ q - 1 →
      p * q ∣ 2 ^ 481 + 2 ^ ((481 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (149, 1), (1613, 1), (2582009, 1), (114389497, 1), (184481113, 1), (258190389365279446113985999067417377, 1), (369318777768986567474423605441467763425794698617365769175220216931933959983220981, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_149
    · exact prime_1613
    · exact prime_2582009
    · exact prime_114389497
    · exact prime_184481113
    · exact prime_258190389365279446113985999067417377
    · exact prime_369318777768986567474423605441467763425794698617365769175220216931933959983220981
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_487_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 487 ∣ p - 1 → 4 * 487 ∣ q - 1 →
      p * q ∣ 2 ^ 487 - 2 ^ ((487 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(1949, 1), (765127390408075650743952748313, 1), (43606879892485863631197356078278763527729, 1), (6144793408643039671781838523123136564262878350989411988346808108641719181, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_1949
    · exact prime_765127390408075650743952748313
    · exact prime_43606879892485863631197356078278763527729
    · exact prime_6144793408643039671781838523123136564262878350989411988346808108641719181
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_487_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 487 ∣ p - 1 → 4 * 487 ∣ q - 1 →
      p * q ∣ 2 ^ 487 + 2 ^ ((487 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (7793, 1), (890237, 1), (15064591396749221, 1), (78572879035003693344205781, 1), (9731897901257744464208077526282782988129079026661029273172653543534128886917452489880241039129, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_7793
    · exact prime_890237
    · exact prime_15064591396749221
    · exact prime_78572879035003693344205781
    · exact prime_9731897901257744464208077526282782988129079026661029273172653543534128886917452489880241039129
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_489_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 489 ∣ p - 1 → 4 * 489 ∣ q - 1 →
      p * q ∣ 2 ^ 489 - 2 ^ ((489 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (23473, 1), (1279966048012066420189837, 1), (11692013098647223345629483497433542615764159168513, 1), (350000113790274485117608195498144854771206594206143335374881117929449, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_23473
    · exact prime_1279966048012066420189837
    · exact prime_11692013098647223345629483497433542615764159168513
    · exact prime_350000113790274485117608195498144854771206594206143335374881117929449
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_489_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 489 ∣ p - 1 → 4 * 489 ∣ q - 1 →
      p * q ∣ 2 ^ 489 + 2 ^ ((489 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (653, 1), (9781, 1), (7807049, 1), (4826612561, 1), (168007642969, 1), (9716134201585679932947173, 1), (813672329919907795509032808672504412860070139160393241021029067559172251750472021321961, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_653
    · exact prime_9781
    · exact prime_7807049
    · exact prime_4826612561
    · exact prime_168007642969
    · exact prime_9716134201585679932947173
    · exact prime_813672329919907795509032808672504412860070139160393241021029067559172251750472021321961
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def badPrimes : List ℕ := [5, 11, 17, 23, 29, 53, 59, 131, 137, 149, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491]

private theorem badPrimes_prop : ∀ r ∈ badPrimes, r.Prime ∧ r ≠ 3 ∧ r % 3 ≠ 1 := by
  intro r hr
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem valid_block_368 : ∀ k : Fin 64,
    let m := k.val + 368
    m % 2 = 1 → ¬ 9 ∣ m → (∀ r ∈ badPrimes, ¬ r ∣ m) →
    m ∈ [373, 379, 381, 397, 399, 403, 409, 417, 421, 427] := by
  decide +kernel

private theorem valid_block_432 : ∀ k : Fin 64,
    let m := k.val + 432
    m % 2 = 1 → ¬ 9 ∣ m → (∀ r ∈ badPrimes, ¬ r ∣ m) →
    m ∈ [433, 439, 453, 457, 463, 469, 471, 481, 487, 489] := by
  decide +kernel

private theorem valid_m_mem (m : ℕ) (hlo : 367 < m)
    (hhi : m ≤ 495) (hodd : m % 2 = 1) (h9 : ¬ 9 ∣ m)
    (hbad : ∀ r ∈ badPrimes, ¬ r ∣ m) :
    m ∈ [373, 379, 381, 397, 399, 403, 409, 417, 421, 427, 433, 439, 453, 457, 463, 469, 471, 481, 487, 489] := by
  by_cases hblock : m ≤ 431
  · have hmEq : m - 368 + 368 = m := by omega
    have hmem := valid_block_368 ⟨m - 368, by omega⟩
    change (m - 368 + 368) % 2 = 1 → ¬ 9 ∣ m - 368 + 368 →
      (∀ r ∈ badPrimes, ¬ r ∣ m - 368 + 368) →
      m - 368 + 368 ∈ [373, 379, 381, 397, 399, 403, 409, 417, 421, 427] at hmem
    rw [hmEq] at hmem
    specialize hmem hodd h9 hbad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  ·
    have hmEq : m - 432 + 432 = m := by omega
    have hmem := valid_block_432 ⟨m - 432, by omega⟩
    change (m - 432 + 432) % 2 = 1 → ¬ 9 ∣ m - 432 + 432 →
      (∀ r ∈ badPrimes, ¬ r ∣ m - 432 + 432) →
      m - 432 + 432 ∈ [433, 439, 453, 457, 463, 469, 471, 481, 487, 489] at hmem
    rw [hmEq] at hmem
    specialize hmem hodd h9 hbad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m p q n hm_odd hm9 hmr3 hm367 hm_le hp hq hlt hmod8 h4p h4q hbranch
  have hnbad : ∀ r ∈ badPrimes, ¬ r ∣ m := by
    intro r hr hrm
    obtain ⟨hrp, hr3, hrmod⟩ := badPrimes_prop r hr
    rcases hmr3 r hrp hrm with h | h
    · exact hr3 h
    · exact hrmod h
  have hmem := valid_m_mem m hm367 hm_le hm_odd hm9 hnbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hbranch with hL | hM
    · exact case_373_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_373_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_379_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_379_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_381_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_381_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_397_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_397_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_399_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_399_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_403_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_403_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_409_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_409_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_417_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_417_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_421_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_421_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_427_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_427_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_433_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_433_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_439_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_439_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_453_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_453_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_457_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_457_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_463_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_463_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_469_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_469_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_471_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_471_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_481_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_481_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_487_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_487_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact case_489_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact case_489_M p q n hp hq hlt hmod8 h4p h4q hM

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1.window
