import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1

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

private def checkPairs (m : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  L.all (fun x => L.all (fun y => checkPair m x.1 y.1))

private theorem elim_branch {m B : ℕ} (L : List (ℕ × ℕ))
    (hprod : powListProd L = B)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hchk : checkPairs m L = true) :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
      p * q ∣ B → p * q ≠ 4 + n ^ 2 := by
  intro p q n hp hq hlt hmod8 h4p h4q hpqdiv heq
  have hpdiv : p ∣ B := (dvd_mul_right p q).trans hpqdiv
  have hqdiv : q ∣ B := (dvd_mul_left q p).trans hpqdiv
  obtain ⟨x, hx, rfl⟩ := prime_mem_powList hp L hL (hprod ▸ hpdiv)
  obtain ⟨y, hy, rfl⟩ := prime_mem_powList hq L hL (hprod ▸ hqdiv)
  unfold checkPairs at hchk
  rw [List.all_eq_true] at hchk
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

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_223 : Nat.Prime 223 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_263 : Nat.Prime 263 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_401 : Nat.Prime 401 := by norm_num
private theorem prime_409 : Nat.Prime 409 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_479 : Nat.Prime 479 := by norm_num
private theorem prime_487 : Nat.Prime 487 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_499 : Nat.Prime 499 := by norm_num
private theorem prime_503 : Nat.Prime 503 := by norm_num
private theorem prime_509 : Nat.Prime 509 := by norm_num
private theorem prime_541 : Nat.Prime 541 := by norm_num
private theorem prime_563 : Nat.Prime 563 := by norm_num
private theorem prime_569 : Nat.Prime 569 := by norm_num
private theorem prime_577 : Nat.Prime 577 := by norm_num
private theorem prime_593 : Nat.Prime 593 := by norm_num
private theorem prime_599 : Nat.Prime 599 := by norm_num
private theorem prime_617 : Nat.Prime 617 := by norm_num
private theorem prime_631 : Nat.Prime 631 := by norm_num
private theorem prime_647 : Nat.Prime 647 := by norm_num
private theorem prime_661 : Nat.Prime 661 := by norm_num
private theorem prime_677 : Nat.Prime 677 := by norm_num
private theorem prime_691 : Nat.Prime 691 := by norm_num
private theorem prime_701 : Nat.Prime 701 := by norm_num
private theorem prime_719 : Nat.Prime 719 := by norm_num
private theorem prime_727 : Nat.Prime 727 := by norm_num
private theorem prime_739 : Nat.Prime 739 := by norm_num
private theorem prime_757 : Nat.Prime 757 := by norm_num
private theorem prime_853 : Nat.Prime 853 := by norm_num
private theorem prime_907 : Nat.Prime 907 := by norm_num
private theorem prime_911 : Nat.Prime 911 := by norm_num
private theorem prime_983 : Nat.Prime 983 := by norm_num
private theorem prime_997 : Nat.Prime 997 := by norm_num
private theorem prime_1013 : Nat.Prime 1013 := by norm_num
private theorem prime_1021 : Nat.Prime 1021 := by norm_num
private theorem prime_1031 : Nat.Prime 1031 := by norm_num
private theorem prime_1087 : Nat.Prime 1087 := by norm_num
private theorem prime_1093 : Nat.Prime 1093 := by norm_num
private theorem prime_1109 : Nat.Prime 1109 := by norm_num
private theorem prime_1171 : Nat.Prime 1171 := by norm_num
private theorem prime_1193 : Nat.Prime 1193 := by norm_num
private theorem prime_1201 : Nat.Prime 1201 := by norm_num
private theorem prime_1213 : Nat.Prime 1213 := by norm_num
private theorem prime_1223 : Nat.Prime 1223 := by norm_num
private theorem prime_1229 : Nat.Prime 1229 := by norm_num
private theorem prime_1231 : Nat.Prime 1231 := by norm_num
private theorem prime_1237 : Nat.Prime 1237 := by norm_num
private theorem prime_1249 : Nat.Prime 1249 := by norm_num
private theorem prime_1301 : Nat.Prime 1301 := by norm_num
private theorem prime_1303 : Nat.Prime 1303 := by norm_num
private theorem prime_1321 : Nat.Prime 1321 := by norm_num
private theorem prime_1367 : Nat.Prime 1367 := by norm_num
private theorem prime_1373 : Nat.Prime 1373 := by norm_num
private theorem prime_1409 : Nat.Prime 1409 := by norm_num
private theorem prime_1429 : Nat.Prime 1429 := by norm_num
private theorem prime_1447 : Nat.Prime 1447 := by norm_num
private theorem prime_1451 : Nat.Prime 1451 := by norm_num
private theorem prime_1459 : Nat.Prime 1459 := by norm_num
private theorem prime_1483 : Nat.Prime 1483 := by norm_num
private theorem prime_1511 : Nat.Prime 1511 := by norm_num
private theorem prime_1543 : Nat.Prime 1543 := by norm_num
private theorem prime_1579 : Nat.Prime 1579 := by norm_num
private theorem prime_1613 : Nat.Prime 1613 := by norm_num
private theorem prime_1627 : Nat.Prime 1627 := by norm_num
private theorem prime_1693 : Nat.Prime 1693 := by norm_num
private theorem prime_1697 : Nat.Prime 1697 := by norm_num
private theorem prime_1721 : Nat.Prime 1721 := by norm_num
private theorem prime_1931 : Nat.Prime 1931 := by norm_num
private theorem prime_1987 : Nat.Prime 1987 := by norm_num
private theorem prime_2207 : Nat.Prime 2207 := by norm_num
private theorem prime_2273 : Nat.Prime 2273 := by norm_num
private theorem prime_2281 : Nat.Prime 2281 := by norm_num
private theorem prime_2287 : Nat.Prime 2287 := by norm_num
private theorem prime_2381 : Nat.Prime 2381 := by norm_num
private theorem prime_2557 : Nat.Prime 2557 := by norm_num
private theorem prime_2617 : Nat.Prime 2617 := by norm_num
private theorem prime_2683 : Nat.Prime 2683 := by norm_num
private theorem prime_2707 : Nat.Prime 2707 := by norm_num
private theorem prime_2719 : Nat.Prime 2719 := by norm_num
private theorem prime_2729 : Nat.Prime 2729 := by norm_num
private theorem prime_2741 : Nat.Prime 2741 := by norm_num
private theorem prime_2753 : Nat.Prime 2753 := by norm_num
private theorem prime_2801 : Nat.Prime 2801 := by norm_num
private theorem prime_2861 : Nat.Prime 2861 := by norm_num
private theorem prime_2953 : Nat.Prime 2953 := by norm_num
private theorem prime_2971 : Nat.Prime 2971 := by norm_num
private theorem prime_3049 : Nat.Prime 3049 := by norm_num
private theorem prime_3121 : Nat.Prime 3121 := by norm_num
private theorem prime_3137 : Nat.Prime 3137 := by norm_num
private theorem prime_3221 : Nat.Prime 3221 := by norm_num
private theorem prime_3491 : Nat.Prime 3491 := by norm_num
private theorem prime_3571 : Nat.Prime 3571 := by norm_num
private theorem prime_3631 : Nat.Prime 3631 := by norm_num
private theorem prime_3727 : Nat.Prime 3727 := by norm_num
private theorem prime_3833 : Nat.Prime 3833 := by norm_num
private theorem prime_3881 : Nat.Prime 3881 := by norm_num
private theorem prime_3947 : Nat.Prime 3947 := by norm_num
private theorem prime_4027 : Nat.Prime 4027 := by norm_num
private theorem prime_4481 : Nat.Prime 4481 := by norm_num
private theorem prime_4657 : Nat.Prime 4657 := by norm_num
private theorem prime_4733 : Nat.Prime 4733 := by norm_num
private theorem prime_4793 : Nat.Prime 4793 := by norm_num
private theorem prime_4817 : Nat.Prime 4817 := by norm_num
private theorem prime_5101 : Nat.Prime 5101 := by norm_num
private theorem prime_5233 : Nat.Prime 5233 := by norm_num
private theorem prime_5297 : Nat.Prime 5297 := by norm_num
private theorem prime_5393 : Nat.Prime 5393 := by norm_num
private theorem prime_5419 : Nat.Prime 5419 := by norm_num
private theorem prime_5441 : Nat.Prime 5441 := by norm_num
private theorem prime_5557 : Nat.Prime 5557 := by norm_num
private theorem prime_5659 : Nat.Prime 5659 := by norm_num
private theorem prime_5669 : Nat.Prime 5669 := by norm_num
private theorem prime_5701 : Nat.Prime 5701 := by norm_num
private theorem prime_5821 : Nat.Prime 5821 := by norm_num
private theorem prime_6217 : Nat.Prime 6217 := by norm_num
private theorem prime_6263 : Nat.Prime 6263 := by norm_num
private theorem prime_6763 : Nat.Prime 6763 := by norm_num
private theorem prime_6857 : Nat.Prime 6857 := by norm_num
private theorem prime_7369 : Nat.Prime 7369 := by norm_num
private theorem prime_7523 : Nat.Prime 7523 := by norm_num
private theorem prime_7741 : Nat.Prime 7741 := by norm_num
private theorem prime_8089 : Nat.Prime 8089 := by norm_num
private theorem prime_8377 : Nat.Prime 8377 := by norm_num
private theorem prime_8467 : Nat.Prime 8467 := by norm_num
private theorem prime_8863 : Nat.Prime 8863 := by norm_num
private theorem prime_9157 : Nat.Prime 9157 := by norm_num
private theorem prime_9461 : Nat.Prime 9461 := by norm_num
private theorem prime_9811 : Nat.Prime 9811 := by norm_num
private theorem prime_10243 : Nat.Prime 10243 := by
  apply pocklington_prime 14 10243 7 1 [(2, 1), (3, 2), (569, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_569
  · decide +kernel
  · decide +kernel

private theorem prime_10883 : Nat.Prime 10883 := by
  apply pocklington_prime 14 10883 2 1 [(2, 1), (5441, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_5441
  · decide +kernel
  · decide +kernel

private theorem prime_11261 : Nat.Prime 11261 := by
  apply pocklington_prime 14 11261 2 1 [(2, 2), (5, 1), (563, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_563
  · decide +kernel
  · decide +kernel

private theorem prime_11329 : Nat.Prime 11329 := by
  apply pocklington_prime 14 11329 7 59 [(2, 6), (3, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_11351 : Nat.Prime 11351 := by
  apply pocklington_prime 14 11351 7 1 [(2, 1), (5, 2), (227, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_227
  · decide +kernel
  · decide +kernel

private theorem prime_11587 : Nat.Prime 11587 := by
  apply pocklington_prime 14 11587 2 1 [(2, 1), (3, 1), (1931, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1931
  · decide +kernel
  · decide +kernel

private theorem prime_11887 : Nat.Prime 11887 := by
  apply pocklington_prime 14 11887 3 1 [(2, 1), (3, 1), (7, 1), (283, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_283
  · decide +kernel
  · decide +kernel

private theorem prime_12517 : Nat.Prime 12517 := by
  apply pocklington_prime 14 12517 6 1 [(2, 2), (3, 1), (7, 1), (149, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_149
  · decide +kernel
  · decide +kernel

private theorem prime_13457 : Nat.Prime 13457 := by
  apply pocklington_prime 14 13457 3 1 [(2, 4), (29, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_14449 : Nat.Prime 14449 := by
  apply pocklington_prime 14 14449 22 43 [(2, 4), (3, 1), (7, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_14831 : Nat.Prime 14831 := by
  apply pocklington_prime 14 14831 11 1 [(2, 1), (5, 1), (1483, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1483
  · decide +kernel
  · decide +kernel

private theorem prime_15091 : Nat.Prime 15091 := by
  apply pocklington_prime 14 15091 2 1 [(2, 1), (3, 1), (5, 1), (503, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_503
  · decide +kernel
  · decide +kernel

private theorem prime_15991 : Nat.Prime 15991 := by
  apply pocklington_prime 14 15991 12 41 [(2, 1), (3, 1), (5, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_16519 : Nat.Prime 16519 := by
  apply pocklington_prime 15 16519 3 1 [(2, 1), (3, 1), (2753, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2753
  · decide +kernel
  · decide +kernel

private theorem prime_16693 : Nat.Prime 16693 := by
  apply pocklington_prime 15 16693 2 107 [(2, 2), (3, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_16787 : Nat.Prime 16787 := by
  apply pocklington_prime 15 16787 2 109 [(2, 1), (7, 1), (11, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_17167 : Nat.Prime 17167 := by
  apply pocklington_prime 15 17167 3 1 [(2, 1), (3, 1), (2861, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2861
  · decide +kernel
  · decide +kernel

private theorem prime_17203 : Nat.Prime 17203 := by
  apply pocklington_prime 15 17203 2 61 [(2, 1), (3, 1), (47, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_18061 : Nat.Prime 18061 := by
  apply pocklington_prime 15 18061 6 43 [(2, 2), (3, 1), (5, 1), (7, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_18379 : Nat.Prime 18379 := by
  apply pocklington_prime 15 18379 3 1 [(2, 1), (3, 2), (1021, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1021
  · decide +kernel
  · decide +kernel

private theorem prime_18401 : Nat.Prime 18401 := by
  apply pocklington_prime 15 18401 3 23 [(2, 5), (5, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_19013 : Nat.Prime 19013 := by
  apply pocklington_prime 15 19013 2 97 [(2, 2), (7, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_19139 : Nat.Prime 19139 := by
  apply pocklington_prime 15 19139 2 1 [(2, 1), (7, 1), (1367, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_1367
  · decide +kernel
  · decide +kernel

private theorem prime_19727 : Nat.Prime 19727 := by
  apply pocklington_prime 15 19727 5 1 [(2, 1), (7, 1), (1409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_1409
  · decide +kernel
  · decide +kernel

private theorem prime_20269 : Nat.Prime 20269 := by
  apply pocklington_prime 15 20269 2 1 [(2, 2), (3, 2), (563, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_563
  · decide +kernel
  · decide +kernel

private theorem prime_20369 : Nat.Prime 20369 := by
  apply pocklington_prime 15 20369 3 67 [(2, 4), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_21841 : Nat.Prime 21841 := by
  apply pocklington_prime 15 21841 11 91 [(2, 4), (3, 1), (5, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_22003 : Nat.Prime 22003 := by
  apply pocklington_prime 15 22003 2 1 [(2, 1), (3, 1), (19, 1), (193, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_193
  · decide +kernel
  · decide +kernel

private theorem prime_22621 : Nat.Prime 22621 := by
  apply pocklington_prime 15 22621 2 29 [(2, 2), (3, 1), (5, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_25321 : Nat.Prime 25321 := by
  apply pocklington_prime 15 25321 19 1 [(2, 3), (3, 1), (5, 1), (211, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_211
  · decide +kernel
  · decide +kernel

private theorem prime_26177 : Nat.Prime 26177 := by
  apply pocklington_prime 15 26177 3 1 [(2, 6), (409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_409
  · decide +kernel
  · decide +kernel

private theorem prime_26263 : Nat.Prime 26263 := by
  apply pocklington_prime 15 26263 3 1 [(2, 1), (3, 2), (1459, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1459
  · decide +kernel
  · decide +kernel

private theorem prime_26561 : Nat.Prime 26561 := by
  apply pocklington_prime 15 26561 3 83 [(2, 6), (5, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_26801 : Nat.Prime 26801 := by
  apply pocklington_prime 15 26801 3 67 [(2, 4), (5, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_28349 : Nat.Prime 28349 := by
  apply pocklington_prime 15 28349 2 1 [(2, 2), (19, 1), (373, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_373
  · decide +kernel
  · decide +kernel

private theorem prime_31379 : Nat.Prime 31379 := by
  apply pocklington_prime 15 31379 2 1 [(2, 1), (29, 1), (541, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_541
  · decide +kernel
  · decide +kernel

private theorem prime_31991 : Nat.Prime 31991 := by
  apply pocklington_prime 15 31991 7 1 [(2, 1), (5, 1), (7, 1), (457, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_457
  · decide +kernel
  · decide +kernel

private theorem prime_32353 : Nat.Prime 32353 := by
  apply pocklington_prime 15 32353 15 1 [(2, 5), (3, 1), (337, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_337
  · decide +kernel
  · decide +kernel

private theorem prime_35447 : Nat.Prime 35447 := by
  apply pocklington_prime 16 35447 5 1 [(2, 1), (37, 1), (479, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_479
  · decide +kernel
  · decide +kernel

private theorem prime_36709 : Nat.Prime 36709 := by
  apply pocklington_prime 16 36709 2 23 [(2, 2), (3, 1), (7, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_36871 : Nat.Prime 36871 := by
  apply pocklington_prime 16 36871 15 1 [(2, 1), (3, 1), (5, 1), (1229, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1229
  · decide +kernel
  · decide +kernel

private theorem prime_37447 : Nat.Prime 37447 := by
  apply pocklington_prime 16 37447 3 1 [(2, 1), (3, 1), (79, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_79
  · decide +kernel
  · decide +kernel

private theorem prime_38917 : Nat.Prime 38917 := by
  apply pocklington_prime 16 38917 5 47 [(2, 2), (3, 2), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_39631 : Nat.Prime 39631 := by
  apply pocklington_prime 16 39631 3 1 [(2, 1), (3, 1), (5, 1), (1321, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1321
  · decide +kernel
  · decide +kernel

private theorem prime_40739 : Nat.Prime 40739 := by
  apply pocklington_prime 16 40739 2 1 [(2, 1), (20369, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_20369
  · decide +kernel
  · decide +kernel

private theorem prime_41143 : Nat.Prime 41143 := by
  apply pocklington_prime 16 41143 3 1 [(2, 1), (3, 1), (6857, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_6857
  · decide +kernel
  · decide +kernel

private theorem prime_41201 : Nat.Prime 41201 := by
  apply pocklington_prime 16 41201 3 103 [(2, 4), (5, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_42463 : Nat.Prime 42463 := by
  apply pocklington_prime 16 42463 3 1 [(2, 1), (3, 2), (7, 1), (337, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_337
  · decide +kernel
  · decide +kernel

private theorem prime_42569 : Nat.Prime 42569 := by
  apply pocklington_prime 16 42569 3 1 [(2, 3), (17, 1), (313, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_313
  · decide +kernel
  · decide +kernel

private theorem prime_45317 : Nat.Prime 45317 := by
  apply pocklington_prime 16 45317 2 1 [(2, 2), (11329, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_11329
  · decide +kernel
  · decide +kernel

private theorem prime_46027 : Nat.Prime 46027 := by
  apply pocklington_prime 16 46027 2 1 [(2, 1), (3, 2), (2557, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2557
  · decide +kernel
  · decide +kernel

private theorem prime_46441 : Nat.Prime 46441 := by
  apply pocklington_prime 16 46441 7 215 [(2, 3), (3, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_47269 : Nat.Prime 47269 := by
  apply pocklington_prime 16 47269 6 101 [(2, 2), (3, 2), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_47653 : Nat.Prime 47653 := by
  apply pocklington_prime 16 47653 13 1 [(2, 2), (3, 1), (11, 1), (19, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_48353 : Nat.Prime 48353 := by
  apply pocklington_prime 16 48353 3 1 [(2, 5), (1511, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_1511
  · decide +kernel
  · decide +kernel

private theorem prime_50077 : Nat.Prime 50077 := by
  apply pocklington_prime 16 50077 2 107 [(2, 2), (3, 2), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_50833 : Nat.Prime 50833 := by
  apply pocklington_prime 16 50833 7 1 [(2, 4), (3, 2), (353, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_353
  · decide +kernel
  · decide +kernel

private theorem prime_51551 : Nat.Prime 51551 := by
  apply pocklington_prime 16 51551 11 1 [(2, 1), (5, 2), (1031, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1031
  · decide +kernel
  · decide +kernel

private theorem prime_57881 : Nat.Prime 57881 := by
  apply pocklington_prime 16 57881 3 1 [(2, 3), (5, 1), (1447, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1447
  · decide +kernel
  · decide +kernel

private theorem prime_63727 : Nat.Prime 63727 := by
  apply pocklington_prime 16 63727 6 43 [(2, 1), (3, 1), (13, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_67567 : Nat.Prime 67567 := by
  apply pocklington_prime 17 67567 3 1 [(2, 1), (3, 1), (11261, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11261
  · decide +kernel
  · decide +kernel

private theorem prime_68669 : Nat.Prime 68669 := by
  apply pocklington_prime 17 68669 2 1 [(2, 2), (17167, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_17167
  · decide +kernel
  · decide +kernel

private theorem prime_69467 : Nat.Prime 69467 := by
  apply pocklington_prime 17 69467 2 1 [(2, 1), (47, 1), (739, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_47
    · exact prime_739
  · decide +kernel
  · decide +kernel

private theorem prime_70639 : Nat.Prime 70639 := by
  apply pocklington_prime 17 70639 3 193 [(2, 1), (3, 1), (61, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_61
  · decide +kernel
  · decide +kernel

private theorem prime_71549 : Nat.Prime 71549 := by
  apply pocklington_prime 17 71549 2 1 [(2, 2), (31, 1), (577, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_577
  · decide +kernel
  · decide +kernel

private theorem prime_77479 : Nat.Prime 77479 := by
  apply pocklington_prime 17 77479 6 1 [(2, 1), (3, 1), (37, 1), (349, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_349
  · decide +kernel
  · decide +kernel

private theorem prime_78941 : Nat.Prime 78941 := by
  apply pocklington_prime 17 78941 2 1 [(2, 2), (5, 1), (3947, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_3947
  · decide +kernel
  · decide +kernel

private theorem prime_86171 : Nat.Prime 86171 := by
  apply pocklington_prime 17 86171 7 1 [(2, 1), (5, 1), (7, 1), (1231, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_1231
  · decide +kernel
  · decide +kernel

private theorem prime_93253 : Nat.Prime 93253 := by
  apply pocklington_prime 17 93253 2 1 [(2, 2), (3, 1), (19, 1), (409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_409
  · decide +kernel
  · decide +kernel

private theorem prime_93329 : Nat.Prime 93329 := by
  apply pocklington_prime 17 93329 3 1 [(2, 4), (19, 1), (307, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_307
  · decide +kernel
  · decide +kernel

private theorem prime_95089 : Nat.Prime 95089 := by
  apply pocklington_prime 17 95089 13 283 [(2, 4), (3, 1), (7, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_95947 : Nat.Prime 95947 := by
  apply pocklington_prime 17 95947 2 1 [(2, 1), (3, 1), (15991, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_15991
  · decide +kernel
  · decide +kernel

private theorem prime_97561 : Nat.Prime 97561 := by
  apply pocklington_prime 17 97561 11 271 [(2, 3), (3, 2), (5, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_101653 : Nat.Prime 101653 := by
  apply pocklington_prime 17 101653 5 197 [(2, 2), (3, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_101863 : Nat.Prime 101863 := by
  apply pocklington_prime 17 101863 3 1 [(2, 1), (3, 2), (5659, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5659
  · decide +kernel
  · decide +kernel

private theorem prime_103657 : Nat.Prime 103657 := by
  apply pocklington_prime 17 103657 5 1 [(2, 3), (3, 1), (7, 1), (617, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_617
  · decide +kernel
  · decide +kernel

private theorem prime_109073 : Nat.Prime 109073 := by
  apply pocklington_prime 17 109073 3 1 [(2, 4), (17, 1), (401, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_401
  · decide +kernel
  · decide +kernel

private theorem prime_109717 : Nat.Prime 109717 := by
  apply pocklington_prime 17 109717 5 223 [(2, 2), (3, 1), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_115763 : Nat.Prime 115763 := by
  apply pocklington_prime 17 115763 2 1 [(2, 1), (57881, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_57881
  · decide +kernel
  · decide +kernel

private theorem prime_117101 : Nat.Prime 117101 := by
  apply pocklington_prime 17 117101 2 1 [(2, 2), (5, 2), (1171, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1171
  · decide +kernel
  · decide +kernel

private theorem prime_122921 : Nat.Prime 122921 := by
  apply pocklington_prime 17 122921 3 1 [(2, 3), (5, 1), (7, 1), (439, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_439
  · decide +kernel
  · decide +kernel

private theorem prime_126151 : Nat.Prime 126151 := by
  apply pocklington_prime 17 126151 11 1 [(2, 1), (3, 1), (5, 2), (29, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_139339 : Nat.Prime 139339 := by
  apply pocklington_prime 18 139339 2 1 [(2, 1), (3, 2), (7741, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7741
  · decide +kernel
  · decide +kernel

private theorem prime_142553 : Nat.Prime 142553 := by
  apply pocklington_prime 18 142553 3 173 [(2, 3), (103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_103
  · decide +kernel
  · decide +kernel

private theorem prime_146837 : Nat.Prime 146837 := by
  apply pocklington_prime 18 146837 2 1 [(2, 2), (36709, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_36709
  · decide +kernel
  · decide +kernel

private theorem prime_157579 : Nat.Prime 157579 := by
  apply pocklington_prime 18 157579 2 1 [(2, 1), (3, 1), (26263, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_26263
  · decide +kernel
  · decide +kernel

private theorem prime_159629 : Nat.Prime 159629 := by
  apply pocklington_prime 18 159629 3 1 [(2, 2), (7, 1), (5701, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_5701
  · decide +kernel
  · decide +kernel

private theorem prime_162917 : Nat.Prime 162917 := by
  apply pocklington_prime 18 162917 2 241 [(2, 2), (13, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_175361 : Nat.Prime 175361 := by
  apply pocklington_prime 18 175361 3 137 [(2, 8), (5, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_185243 : Nat.Prime 185243 := by
  apply pocklington_prime 18 185243 2 1 [(2, 1), (23, 1), (4027, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_4027
  · decide +kernel
  · decide +kernel

private theorem prime_210599 : Nat.Prime 210599 := by
  apply pocklington_prime 18 210599 7 1 [(2, 1), (29, 1), (3631, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_3631
  · decide +kernel
  · decide +kernel

private theorem prime_211873 : Nat.Prime 211873 := by
  apply pocklington_prime 18 211873 11 1 [(2, 5), (3, 1), (2207, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2207
  · decide +kernel
  · decide +kernel

private theorem prime_223679 : Nat.Prime 223679 := by
  apply pocklington_prime 18 223679 7 1 [(2, 1), (7, 1), (13, 1), (1229, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_1229
  · decide +kernel
  · decide +kernel

private theorem prime_224683 : Nat.Prime 224683 := by
  apply pocklington_prime 18 224683 3 1 [(2, 1), (3, 1), (37447, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37447
  · decide +kernel
  · decide +kernel

private theorem prime_225307 : Nat.Prime 225307 := by
  apply pocklington_prime 18 225307 2 1 [(2, 1), (3, 2), (12517, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_12517
  · decide +kernel
  · decide +kernel

private theorem prime_232681 : Nat.Prime 232681 := by
  apply pocklington_prime 18 232681 13 277 [(2, 3), (3, 1), (5, 1), (7, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_234203 : Nat.Prime 234203 := by
  apply pocklington_prime 18 234203 2 1 [(2, 1), (117101, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_117101
  · decide +kernel
  · decide +kernel

private theorem prime_239231 : Nat.Prime 239231 := by
  apply pocklington_prime 18 239231 11 1 [(2, 1), (5, 1), (47, 1), (509, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_47
    · exact prime_509
  · decide +kernel
  · decide +kernel

private theorem prime_246251 : Nat.Prime 246251 := by
  apply pocklington_prime 18 246251 2 197 [(2, 1), (5, 4)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_250543 : Nat.Prime 250543 := by
  apply pocklington_prime 18 250543 5 449 [(2, 1), (3, 2), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_254197 : Nat.Prime 254197 := by
  apply pocklington_prime 18 254197 6 307 [(2, 2), (3, 2), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_260201 : Nat.Prime 260201 := by
  apply pocklington_prime 18 260201 3 1 [(2, 3), (5, 2), (1301, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1301
  · decide +kernel
  · decide +kernel

private theorem prime_266183 : Nat.Prime 266183 := by
  apply pocklington_prime 19 266183 5 1 [(2, 1), (7, 1), (19013, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_19013
  · decide +kernel
  · decide +kernel

private theorem prime_281651 : Nat.Prime 281651 := by
  apply pocklington_prime 19 281651 6 131 [(2, 1), (5, 2), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_304813 : Nat.Prime 304813 := by
  apply pocklington_prime 19 304813 2 1 [(2, 2), (3, 2), (8467, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_8467
  · decide +kernel
  · decide +kernel

private theorem prime_312047 : Nat.Prime 312047 := by
  apply pocklington_prime 19 312047 5 1 [(2, 1), (7, 1), (31, 1), (719, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_31
    · exact prime_719
  · decide +kernel
  · decide +kernel

private theorem prime_326779 : Nat.Prime 326779 := by
  apply pocklington_prime 19 326779 2 509 [(2, 1), (3, 1), (107, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_107
  · decide +kernel
  · decide +kernel

private theorem prime_338153 : Nat.Prime 338153 := by
  apply pocklington_prime 19 338153 3 1 [(2, 3), (43, 1), (983, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_983
  · decide +kernel
  · decide +kernel

private theorem prime_368021 : Nat.Prime 368021 := by
  apply pocklington_prime 19 368021 2 1 [(2, 2), (5, 1), (18401, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_18401
  · decide +kernel
  · decide +kernel

private theorem prime_368153 : Nat.Prime 368153 := by
  apply pocklington_prime 19 368153 3 1 [(2, 3), (17, 1), (2707, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_2707
  · decide +kernel
  · decide +kernel

private theorem prime_373291 : Nat.Prime 373291 := by
  apply pocklington_prime 19 373291 2 541 [(2, 1), (3, 1), (5, 1), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_382363 : Nat.Prime 382363 := by
  apply pocklington_prime 19 382363 3 1 [(2, 1), (3, 1), (63727, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_63727
  · decide +kernel
  · decide +kernel

private theorem prime_405781 : Nat.Prime 405781 := by
  apply pocklington_prime 19 405781 2 1 [(2, 2), (3, 1), (5, 1), (6763, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_6763
  · decide +kernel
  · decide +kernel

private theorem prime_426331 : Nat.Prime 426331 := by
  apply pocklington_prime 19 426331 2 1 [(2, 1), (3, 3), (5, 1), (1579, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1579
  · decide +kernel
  · decide +kernel

private theorem prime_465989 : Nat.Prime 465989 := by
  apply pocklington_prime 19 465989 2 1 [(2, 2), (97, 1), (1201, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_97
    · exact prime_1201
  · decide +kernel
  · decide +kernel

private theorem prime_500177 : Nat.Prime 500177 := by
  apply pocklington_prime 19 500177 3 1 [(2, 4), (43, 1), (727, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_727
  · decide +kernel
  · decide +kernel

private theorem prime_503413 : Nat.Prime 503413 := by
  apply pocklington_prime 19 503413 2 461 [(2, 2), (3, 1), (7, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_525313 : Nat.Prime 525313 := by
  apply pocklington_prime 20 525313 5 513 [(2, 10)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_580837 : Nat.Prime 580837 := by
  apply pocklington_prime 20 580837 2 499 [(2, 2), (3, 1), (97, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_97
  · decide +kernel
  · decide +kernel

private theorem prime_589181 : Nat.Prime 589181 := by
  apply pocklington_prime 20 589181 3 331 [(2, 2), (5, 1), (89, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_89
  · decide +kernel
  · decide +kernel

private theorem prime_616393 : Nat.Prime 616393 := by
  apply pocklington_prime 20 616393 10 1 [(2, 3), (3, 2), (7, 1), (1223, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_1223
  · decide +kernel
  · decide +kernel

private theorem prime_616669 : Nat.Prime 616669 := by
  apply pocklington_prime 20 616669 2 67 [(2, 2), (3, 1), (13, 1), (59, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_59
  · decide +kernel
  · decide +kernel

private theorem prime_631529 : Nat.Prime 631529 := by
  apply pocklington_prime 20 631529 3 1 [(2, 3), (78941, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_78941
  · decide +kernel
  · decide +kernel

private theorem prime_658303 : Nat.Prime 658303 := by
  apply pocklington_prime 20 658303 6 1 [(2, 1), (3, 1), (109717, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_109717
  · decide +kernel
  · decide +kernel

private theorem prime_672193 : Nat.Prime 672193 := by
  apply pocklington_prime 20 672193 5 389 [(2, 6), (3, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_676943 : Nat.Prime 676943 := by
  apply pocklington_prime 20 676943 7 1 [(2, 1), (7, 1), (48353, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_48353
  · decide +kernel
  · decide +kernel

private theorem prime_681089 : Nat.Prime 681089 := by
  apply pocklington_prime 20 681089 3 313 [(2, 7), (17, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_683437 : Nat.Prime 683437 := by
  apply pocklington_prime 20 683437 5 337 [(2, 2), (3, 1), (13, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_690491 : Nat.Prime 690491 := by
  apply pocklington_prime 20 690491 2 1 [(2, 1), (5, 1), (29, 1), (2381, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_29
    · exact prime_2381
  · decide +kernel
  · decide +kernel

private theorem prime_744493 : Nat.Prime 744493 := by
  apply pocklington_prime 20 744493 2 1 [(2, 2), (3, 1), (7, 1), (8863, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_8863
  · decide +kernel
  · decide +kernel

private theorem prime_763613 : Nat.Prime 763613 := by
  apply pocklington_prime 20 763613 2 547 [(2, 2), (349, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_349
  · decide +kernel
  · decide +kernel

private theorem prime_855739 : Nat.Prime 855739 := by
  apply pocklington_prime 20 855739 2 53 [(2, 1), (3, 3), (13, 1), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_858589 : Nat.Prime 858589 := by
  apply pocklington_prime 20 858589 2 1 [(2, 2), (3, 1), (71549, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_71549
  · decide +kernel
  · decide +kernel

private theorem prime_877297 : Nat.Prime 877297 := by
  apply pocklington_prime 20 877297 13 373 [(2, 4), (3, 1), (7, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_917353 : Nat.Prime 917353 := by
  apply pocklington_prime 20 917353 7 137 [(2, 3), (3, 3), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_987251 : Nat.Prime 987251 := by
  apply pocklington_prime 20 987251 2 359 [(2, 1), (5, 3), (11, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_1002173 : Nat.Prime 1002173 := by
  apply pocklington_prime 20 1002173 2 1 [(2, 2), (250543, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_250543
  · decide +kernel
  · decide +kernel

private theorem prime_1021697 : Nat.Prime 1021697 := by
  apply pocklington_prime 20 1021697 3 307 [(2, 8), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_1195897 : Nat.Prime 1195897 := by
  apply pocklington_prime 21 1195897 5 1 [(2, 3), (3, 1), (13, 1), (3833, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_3833
  · decide +kernel
  · decide +kernel

private theorem prime_1250407 : Nat.Prime 1250407 := by
  apply pocklington_prime 21 1250407 3 1 [(2, 1), (3, 2), (69467, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_69467
  · decide +kernel
  · decide +kernel

private theorem prime_1268669 : Nat.Prime 1268669 := by
  apply pocklington_prime 21 1268669 2 1 [(2, 2), (19, 1), (16693, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_16693
  · decide +kernel
  · decide +kernel

private theorem prime_1353887 : Nat.Prime 1353887 := by
  apply pocklington_prime 21 1353887 5 1 [(2, 1), (676943, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_676943
  · decide +kernel
  · decide +kernel

private theorem prime_1477051 : Nat.Prime 1477051 := by
  apply pocklington_prime 21 1477051 2 229 [(2, 1), (3, 1), (5, 2), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_1477507 : Nat.Prime 1477507 := by
  apply pocklington_prime 21 1477507 2 1 [(2, 1), (3, 1), (246251, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_246251
  · decide +kernel
  · decide +kernel

private theorem prime_1516061 : Nat.Prime 1516061 := by
  apply pocklington_prime 21 1516061 3 221 [(2, 2), (5, 1), (7, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_1601749 : Nat.Prime 1601749 := by
  apply pocklington_prime 21 1601749 6 1 [(2, 2), (3, 3), (14831, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_14831
  · decide +kernel
  · decide +kernel

private theorem prime_1681003 : Nat.Prime 1681003 := by
  apply pocklington_prime 21 1681003 11 1 [(2, 1), (3, 2), (47, 1), (1987, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_47
    · exact prime_1987
  · decide +kernel
  · decide +kernel

private theorem prime_1728323 : Nat.Prime 1728323 := by
  apply pocklington_prime 21 1728323 2 1 [(2, 1), (17, 1), (50833, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_50833
  · decide +kernel
  · decide +kernel

private theorem prime_1948129 : Nat.Prime 1948129 := by
  apply pocklington_prime 21 1948129 11 223 [(2, 5), (3, 1), (7, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_2004347 : Nat.Prime 2004347 := by
  apply pocklington_prime 21 2004347 2 1 [(2, 1), (1002173, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_1002173
  · decide +kernel
  · decide +kernel

private theorem prime_2247541 : Nat.Prime 2247541 := by
  apply pocklington_prime 22 2247541 10 797 [(2, 2), (3, 1), (5, 1), (47, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_2442827 : Nat.Prime 2442827 := by
  apply pocklington_prime 22 2442827 2 1 [(2, 1), (71, 1), (17203, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_71
    · exact prime_17203
  · decide +kernel
  · decide +kernel

private theorem prime_2443729 : Nat.Prime 2443729 := by
  apply pocklington_prime 22 2443729 11 1039 [(2, 4), (3, 1), (7, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_2513179 : Nat.Prime 2513179 := by
  apply pocklington_prime 22 2513179 7 191 [(2, 1), (3, 2), (17, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_2549069 : Nat.Prime 2549069 := by
  apply pocklington_prime 22 2549069 3 337 [(2, 2), (31, 1), (61, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_61
  · decide +kernel
  · decide +kernel

private theorem prime_2577857 : Nat.Prime 2577857 := by
  apply pocklington_prime 22 2577857 3 857 [(2, 6), (47, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_2775011 : Nat.Prime 2775011 := by
  apply pocklington_prime 22 2775011 2 1367 [(2, 1), (5, 1), (7, 1), (29, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_2789669 : Nat.Prime 2789669 := by
  apply pocklington_prime 22 2789669 3 331 [(2, 2), (7, 2), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_3520897 : Nat.Prime 3520897 := by
  apply pocklington_prime 22 3520897 10 173 [(2, 7), (3, 1), (53, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_53
  · decide +kernel
  · decide +kernel

private theorem prime_3802867 : Nat.Prime 3802867 := by
  apply pocklington_prime 22 3802867 2 1621 [(2, 1), (3, 1), (17, 1), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_4097063 : Nat.Prime 4097063 := by
  apply pocklington_prime 22 4097063 5 1 [(2, 1), (29, 1), (70639, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_70639
  · decide +kernel
  · decide +kernel

private theorem prime_4393061 : Nat.Prime 4393061 := by
  apply pocklington_prime 23 4393061 10 1 [(2, 2), (5, 1), (7, 1), (31379, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_31379
  · decide +kernel
  · decide +kernel

private theorem prime_4445153 : Nat.Prime 4445153 := by
  apply pocklington_prime 23 4445153 3 1 [(2, 5), (31, 1), (4481, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_4481
  · decide +kernel
  · decide +kernel

private theorem prime_4479493 : Nat.Prime 4479493 := by
  apply pocklington_prime 23 4479493 5 1 [(2, 2), (3, 1), (373291, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_373291
  · decide +kernel
  · decide +kernel

private theorem prime_5445833 : Nat.Prime 5445833 := by
  apply pocklington_prime 23 5445833 3 1 [(2, 3), (7, 1), (31, 1), (3137, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_31
    · exact prime_3137
  · decide +kernel
  · decide +kernel

private theorem prime_5751877 : Nat.Prime 5751877 := by
  apply pocklington_prime 23 5751877 5 1 [(2, 2), (3, 1), (13, 1), (36871, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_36871
  · decide +kernel
  · decide +kernel

private theorem prime_5852239 : Nat.Prime 5852239 := by
  apply pocklington_prime 23 5852239 3 1 [(2, 1), (3, 1), (7, 1), (139339, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_139339
  · decide +kernel
  · decide +kernel

private theorem prime_5910029 : Nat.Prime 5910029 := by
  apply pocklington_prime 23 5910029 2 1 [(2, 2), (1477507, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_1477507
  · decide +kernel
  · decide +kernel

private theorem prime_5956189 : Nat.Prime 5956189 := by
  apply pocklington_prime 23 5956189 19 97 [(2, 2), (3, 1), (7, 1), (17, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_6386453 : Nat.Prime 6386453 := by
  apply pocklington_prime 23 6386453 3 1 [(2, 2), (313, 1), (5101, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_313
    · exact prime_5101
  · decide +kernel
  · decide +kernel

private theorem prime_6406997 : Nat.Prime 6406997 := by
  apply pocklington_prime 23 6406997 2 1 [(2, 2), (1601749, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_1601749
  · decide +kernel
  · decide +kernel

private theorem prime_7416361 : Nat.Prime 7416361 := by
  apply pocklington_prime 23 7416361 11 763 [(2, 3), (3, 5), (5, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_8194127 : Nat.Prime 8194127 := by
  apply pocklington_prime 23 8194127 5 1 [(2, 1), (4097063, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_4097063
  · decide +kernel
  · decide +kernel

private theorem prime_8361953 : Nat.Prime 8361953 := by
  apply pocklington_prime 23 8361953 3 103 [(2, 5), (43, 1), (59, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_59
  · decide +kernel
  · decide +kernel

private theorem prime_8602549 : Nat.Prime 8602549 := by
  apply pocklington_prime 24 8602549 2 947 [(2, 2), (3, 1), (757, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_757
  · decide +kernel
  · decide +kernel

private theorem prime_8786123 : Nat.Prime 8786123 := by
  apply pocklington_prime 24 8786123 2 1 [(2, 1), (4393061, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_4393061
  · decide +kernel
  · decide +kernel

private theorem prime_9139583 : Nat.Prime 9139583 := by
  apply pocklington_prime 24 9139583 5 1 [(2, 1), (29, 1), (157579, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_157579
  · decide +kernel
  · decide +kernel

private theorem prime_9261041 : Nat.Prime 9261041 := by
  apply pocklington_prime 24 9261041 3 1 [(2, 4), (5, 1), (115763, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_115763
  · decide +kernel
  · decide +kernel

private theorem prime_10052717 : Nat.Prime 10052717 := by
  apply pocklington_prime 24 10052717 2 1 [(2, 2), (2513179, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_2513179
  · decide +kernel
  · decide +kernel

private theorem prime_10474693 : Nat.Prime 10474693 := by
  apply pocklington_prime 24 10474693 6 3221 [(2, 2), (3, 1), (271, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_271
  · decide +kernel
  · decide +kernel

private theorem prime_10891667 : Nat.Prime 10891667 := by
  apply pocklington_prime 24 10891667 2 1 [(2, 1), (5445833, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_5445833
  · decide +kernel
  · decide +kernel

private theorem prime_11404241 : Nat.Prime 11404241 := by
  apply pocklington_prime 24 11404241 3 1 [(2, 4), (5, 1), (142553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_142553
  · decide +kernel
  · decide +kernel

private theorem prime_11517881 : Nat.Prime 11517881 := by
  apply pocklington_prime 24 11517881 3 1 [(2, 3), (5, 1), (11, 1), (26177, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_26177
  · decide +kernel
  · decide +kernel

private theorem prime_14183737 : Nat.Prime 14183737 := by
  apply pocklington_prime 24 14183737 22 1723 [(2, 3), (3, 1), (7, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_14564623 : Nat.Prime 14564623 := by
  apply pocklington_prime 24 14564623 3 1 [(2, 1), (3, 1), (59, 1), (41143, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_59
    · exact prime_41143
  · decide +kernel
  · decide +kernel

private theorem prime_14656963 : Nat.Prime 14656963 := by
  apply pocklington_prime 24 14656963 5 1 [(2, 1), (3, 1), (2442827, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2442827
  · decide +kernel
  · decide +kernel

private theorem prime_15504233 : Nat.Prime 15504233 := by
  apply pocklington_prime 24 15504233 3 1 [(2, 3), (41, 1), (47269, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_47269
  · decide +kernel
  · decide +kernel

private theorem prime_16250291 : Nat.Prime 16250291 := by
  apply pocklington_prime 24 16250291 7 863 [(2, 1), (5, 1), (7, 1), (269, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_269
  · decide +kernel
  · decide +kernel

private theorem prime_17325013 : Nat.Prime 17325013 := by
  apply pocklington_prime 25 17325013 7 131 [(2, 2), (3, 1), (103, 1), (107, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_103
    · exact prime_107
  · decide +kernel
  · decide +kernel

private theorem prime_18528907 : Nat.Prime 18528907 := by
  apply pocklington_prime 25 18528907 2 1 [(2, 1), (3, 1), (11, 1), (53, 1), (5297, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_53
    · exact prime_5297
  · decide +kernel
  · decide +kernel

private theorem prime_22817203 : Nat.Prime 22817203 := by
  apply pocklington_prime 25 22817203 2 1 [(2, 1), (3, 1), (3802867, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3802867
  · decide +kernel
  · decide +kernel

private theorem prime_26774897 : Nat.Prime 26774897 := by
  apply pocklington_prime 25 26774897 3 1 [(2, 4), (43, 1), (38917, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_38917
  · decide +kernel
  · decide +kernel

private theorem prime_26876959 : Nat.Prime 26876959 := by
  apply pocklington_prime 25 26876959 3 1 [(2, 1), (3, 1), (4479493, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_4479493
  · decide +kernel
  · decide +kernel

private theorem prime_27046681 : Nat.Prime 27046681 := by
  apply pocklington_prime 25 27046681 11 877 [(2, 3), (3, 1), (5, 1), (257, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_257
  · decide +kernel
  · decide +kernel

private theorem prime_27864601 : Nat.Prime 27864601 := by
  apply pocklington_prime 25 27864601 11 1 [(2, 3), (3, 1), (5, 2), (46441, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_46441
  · decide +kernel
  · decide +kernel

private theorem prime_28404853 : Nat.Prime 28404853 := by
  apply pocklington_prime 25 28404853 5 1 [(2, 2), (3, 1), (7, 1), (338153, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_338153
  · decide +kernel
  · decide +kernel

private theorem prime_29153359 : Nat.Prime 29153359 := by
  apply pocklington_prime 25 29153359 3 127 [(2, 1), (3, 4), (13, 1), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_30499849 : Nat.Prime 30499849 := by
  apply pocklington_prime 25 30499849 11 419 [(2, 3), (3, 3), (337, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_337
  · decide +kernel
  · decide +kernel

private theorem prime_32575469 : Nat.Prime 32575469 := by
  apply pocklington_prime 25 32575469 2 1 [(2, 2), (17, 1), (29, 1), (16519, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_29
    · exact prime_16519
  · decide +kernel
  · decide +kernel

private theorem prime_38300963 : Nat.Prime 38300963 := by
  apply pocklington_prime 26 38300963 5 1 [(2, 1), (7, 1), (103, 1), (26561, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_103
    · exact prime_26561
  · decide +kernel
  · decide +kernel

private theorem prime_42152563 : Nat.Prime 42152563 := by
  apply pocklington_prime 26 42152563 2 1 [(2, 1), (3, 4), (260201, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_260201
  · decide +kernel
  · decide +kernel

private theorem prime_49164763 : Nat.Prime 49164763 := by
  apply pocklington_prime 26 49164763 2 1 [(2, 1), (3, 1), (8194127, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_8194127
  · decide +kernel
  · decide +kernel

private theorem prime_53013347 : Nat.Prime 53013347 := by
  apply pocklington_prime 26 53013347 2 1 [(2, 1), (1579, 1), (16787, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_1579
    · exact prime_16787
  · decide +kernel
  · decide +kernel

private theorem prime_57403057 : Nat.Prime 57403057 := by
  apply pocklington_prime 26 57403057 5 1 [(2, 4), (3, 1), (1195897, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1195897
  · decide +kernel
  · decide +kernel

private theorem prime_62824889 : Nat.Prime 62824889 := by
  apply pocklington_prime 26 62824889 3 3329 [(2, 3), (7, 1), (337, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_337
  · decide +kernel
  · decide +kernel

private theorem prime_67487207 : Nat.Prime 67487207 := by
  apply pocklington_prime 27 67487207 5 1039 [(2, 1), (47, 1), (691, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_47
    · exact prime_691
  · decide +kernel
  · decide +kernel

private theorem prime_72589567 : Nat.Prime 72589567 := by
  apply pocklington_prime 27 72589567 3 1 [(2, 1), (3, 1), (7, 1), (1728323, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_1728323
  · decide +kernel
  · decide +kernel

private theorem prime_74995301 : Nat.Prime 74995301 := by
  apply pocklington_prime 27 74995301 2 1 [(2, 2), (5, 2), (37, 1), (20269, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_37
    · exact prime_20269
  · decide +kernel
  · decide +kernel

private theorem prime_77168353 : Nat.Prime 77168353 := by
  apply pocklington_prime 27 77168353 5 5783 [(2, 5), (3, 1), (139, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_139
  · decide +kernel
  · decide +kernel

private theorem prime_77335711 : Nat.Prime 77335711 := by
  apply pocklington_prime 27 77335711 12 1 [(2, 1), (3, 1), (5, 1), (2577857, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_2577857
  · decide +kernel
  · decide +kernel

private theorem prime_98002601 : Nat.Prime 98002601 := by
  apply pocklington_prime 27 98002601 13 277 [(2, 3), (5, 2), (29, 1), (61, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_29
    · exact prime_61
  · decide +kernel
  · decide +kernel

private theorem prime_98133829 : Nat.Prime 98133829 := by
  apply pocklington_prime 27 98133829 6 229 [(2, 2), (3, 1), (13, 1), (41, 1), (67, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_41
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_98149787 : Nat.Prime 98149787 := by
  apply pocklington_prime 27 98149787 2 1 [(2, 1), (7, 1), (23, 1), (304813, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_23
    · exact prime_304813
  · decide +kernel
  · decide +kernel

private theorem prime_100596607 : Nat.Prime 100596607 := by
  apply pocklington_prime 27 100596607 3 1 [(2, 1), (3, 1), (11, 1), (101, 1), (15091, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_101
    · exact prime_15091
  · decide +kernel
  · decide +kernel

private theorem prime_101806637 : Nat.Prime 101806637 := by
  apply pocklington_prime 27 101806637 2 6007 [(2, 2), (19, 1), (223, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_223
  · decide +kernel
  · decide +kernel

private theorem prime_106301189 : Nat.Prime 106301189 := by
  apply pocklington_prime 27 106301189 3 1 [(2, 2), (7, 3), (77479, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_77479
  · decide +kernel
  · decide +kernel

private theorem prime_122718437 : Nat.Prime 122718437 := by
  apply pocklington_prime 27 122718437 2 1 [(2, 2), (677, 1), (45317, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_677
    · exact prime_45317
  · decide +kernel
  · decide +kernel

private theorem prime_142241147 : Nat.Prime 142241147 := by
  apply pocklington_prime 28 142241147 2 1 [(2, 1), (103, 1), (690491, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_103
    · exact prime_690491
  · decide +kernel
  · decide +kernel

private theorem prime_184481113 : Nat.Prime 184481113 := by
  apply pocklington_prime 28 184481113 15 2503 [(2, 3), (3, 1), (37, 1), (83, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_83
  · decide +kernel
  · decide +kernel

private theorem prime_201846361 : Nat.Prime 201846361 := by
  apply pocklington_prime 28 201846361 7 5479 [(2, 3), (3, 1), (5, 1), (307, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_307
  · decide +kernel
  · decide +kernel

private theorem prime_222572447 : Nat.Prime 222572447 := by
  apply pocklington_prime 28 222572447 5 1 [(2, 1), (89, 1), (1250407, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_89
    · exact prime_1250407
  · decide +kernel
  · decide +kernel

private theorem prime_231769777 : Nat.Prime 231769777 := by
  apply pocklington_prime 28 231769777 5 181 [(2, 4), (3, 1), (7, 1), (37, 1), (103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_37
    · exact prime_103
  · decide +kernel
  · decide +kernel

private theorem prime_253733801 : Nat.Prime 253733801 := by
  apply pocklington_prime 28 253733801 3 1 [(2, 3), (5, 2), (1268669, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1268669
  · decide +kernel
  · decide +kernel

private theorem prime_285433069 : Nat.Prime 285433069 := by
  apply pocklington_prime 29 285433069 6 4643 [(2, 2), (3, 1), (47, 1), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_47
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_311570027 : Nat.Prime 311570027 := by
  apply pocklington_prime 29 311570027 2 1163 [(2, 1), (29, 1), (31, 1), (149, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_31
    · exact prime_149
  · decide +kernel
  · decide +kernel

private theorem prime_358791833 : Nat.Prime 358791833 := by
  apply pocklington_prime 29 358791833 3 1 [(2, 3), (7, 1), (6406997, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_6406997
  · decide +kernel
  · decide +kernel

private theorem prime_362558653 : Nat.Prime 362558653 := by
  apply pocklington_prime 29 362558653 2 1 [(2, 2), (3, 1), (277, 1), (109073, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_277
    · exact prime_109073
  · decide +kernel
  · decide +kernel

private theorem prime_365094991 : Nat.Prime 365094991 := by
  apply pocklington_prime 29 365094991 3 1 [(2, 1), (3, 2), (5, 1), (13, 1), (312047, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_312047
  · decide +kernel
  · decide +kernel

private theorem prime_373272577 : Nat.Prime 373272577 := by
  apply pocklington_prime 29 373272577 5 821 [(2, 12), (3, 1), (37, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
  · decide +kernel
  · decide +kernel

private theorem prime_402386429 : Nat.Prime 402386429 := by
  apply pocklington_prime 29 402386429 2 1 [(2, 2), (100596607, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_100596607
  · decide +kernel
  · decide +kernel

private theorem prime_432655397 : Nat.Prime 432655397 := by
  apply pocklington_prime 29 432655397 3 1 [(2, 2), (331, 1), (326779, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_331
    · exact prime_326779
  · decide +kernel
  · decide +kernel

private theorem prime_439710203 : Nat.Prime 439710203 := by
  apply pocklington_prime 29 439710203 2 17987 [(2, 1), (17, 1), (719, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_719
  · decide +kernel
  · decide +kernel

private theorem prime_469725901 : Nat.Prime 469725901 := by
  apply pocklington_prime 29 469725901 6 1 [(2, 2), (3, 1), (5, 2), (7, 1), (223679, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_223679
  · decide +kernel
  · decide +kernel

private theorem prime_505830757 : Nat.Prime 505830757 := by
  apply pocklington_prime 29 505830757 5 1 [(2, 2), (3, 1), (42152563, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_42152563
  · decide +kernel
  · decide +kernel

private theorem prime_520379897 : Nat.Prime 520379897 := by
  apply pocklington_prime 29 520379897 3 1 [(2, 3), (103, 1), (631529, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_103
    · exact prime_631529
  · decide +kernel
  · decide +kernel

private theorem prime_539455909 : Nat.Prime 539455909 := by
  apply pocklington_prime 30 539455909 7 4079 [(2, 2), (3, 1), (103, 1), (107, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_103
    · exact prime_107
  · decide +kernel
  · decide +kernel

private theorem prime_544749497 : Nat.Prime 544749497 := by
  apply pocklington_prime 30 544749497 3 1 [(2, 3), (17, 1), (113, 1), (35447, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_113
    · exact prime_35447
  · decide +kernel
  · decide +kernel

private theorem prime_568210697 : Nat.Prime 568210697 := by
  apply pocklington_prime 30 568210697 3 1 [(2, 3), (83, 1), (855739, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_83
    · exact prime_855739
  · decide +kernel
  · decide +kernel

private theorem prime_666184021 : Nat.Prime 666184021 := by
  apply pocklington_prime 30 666184021 7 1 [(2, 2), (3, 1), (5, 1), (109, 1), (101863, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_109
    · exact prime_101863
  · decide +kernel
  · decide +kernel

private theorem prime_691072861 : Nat.Prime 691072861 := by
  apply pocklington_prime 30 691072861 6 1 [(2, 2), (3, 1), (5, 1), (11517881, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11517881
  · decide +kernel
  · decide +kernel

private theorem prime_736753891 : Nat.Prime 736753891 := by
  apply pocklington_prime 30 736753891 3 1 [(2, 1), (3, 1), (5, 1), (109, 1), (225307, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_109
    · exact prime_225307
  · decide +kernel
  · decide +kernel

private theorem prime_856752889 : Nat.Prime 856752889 := by
  apply pocklington_prime 30 856752889 7 1 [(2, 3), (3, 1), (97, 1), (368021, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_97
    · exact prime_368021
  · decide +kernel
  · decide +kernel

private theorem prime_963984121 : Nat.Prime 963984121 := by
  apply pocklington_prime 30 963984121 31 4373 [(2, 3), (3, 1), (5, 1), (11, 1), (167, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_167
  · decide +kernel
  · decide +kernel

private theorem prime_1093620377 : Nat.Prime 1093620377 := by
  apply pocklington_prime 31 1093620377 3 499 [(2, 3), (23, 1), (43, 1), (277, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_43
    · exact prime_277
  · decide +kernel
  · decide +kernel

private theorem prime_1263751147 : Nat.Prime 1263751147 := by
  apply pocklington_prime 31 1263751147 5 16151 [(2, 1), (3, 5), (7, 1), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_1306623239 : Nat.Prime 1306623239 := by
  apply pocklington_prime 31 1306623239 11 1 [(2, 1), (23, 1), (28404853, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_28404853
  · decide +kernel
  · decide +kernel

private theorem prime_1564176017 : Nat.Prime 1564176017 := by
  apply pocklington_prime 31 1564176017 3 1009 [(2, 4), (13, 1), (29, 1), (257, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_29
    · exact prime_257
  · decide +kernel
  · decide +kernel

private theorem prime_1751768647 : Nat.Prime 1751768647 := by
  apply pocklington_prime 31 1751768647 5 1 [(2, 1), (3, 1), (31, 1), (59, 1), (159629, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_59
    · exact prime_159629
  · decide +kernel
  · decide +kernel

private theorem prime_1868713421 : Nat.Prime 1868713421 := by
  apply pocklington_prime 31 1868713421 10 3191 [(2, 2), (5, 1), (7, 1), (47, 1), (89, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_47
    · exact prime_89
  · decide +kernel
  · decide +kernel

private theorem prime_1923097349 : Nat.Prime 1923097349 := by
  apply pocklington_prime 31 1923097349 2 13033 [(2, 2), (37, 1), (997, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_997
  · decide +kernel
  · decide +kernel

private theorem prime_1933526201 : Nat.Prime 1933526201 := by
  apply pocklington_prime 31 1933526201 7 461 [(2, 3), (5, 2), (67, 1), (313, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_67
    · exact prime_313
  · decide +kernel
  · decide +kernel

private theorem prime_1991376059 : Nat.Prime 1991376059 := by
  apply pocklington_prime 31 1991376059 2 1 [(2, 1), (7, 1), (142241147, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_142241147
  · decide +kernel
  · decide +kernel

private theorem prime_2507066293 : Nat.Prime 2507066293 := by
  apply pocklington_prime 32 2507066293 2 1 [(2, 2), (3, 1), (47, 1), (4445153, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_47
    · exact prime_4445153
  · decide +kernel
  · decide +kernel

private theorem prime_2761721777 : Nat.Prime 2761721777 := by
  apply pocklington_prime 32 2761721777 3 1 [(2, 4), (11, 1), (67, 1), (234203, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_67
    · exact prime_234203
  · decide +kernel
  · decide +kernel

private theorem prime_3141244451 : Nat.Prime 3141244451 := by
  apply pocklington_prime 32 3141244451 6 1 [(2, 1), (5, 2), (62824889, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_62824889
  · decide +kernel
  · decide +kernel

private theorem prime_3555339061 : Nat.Prime 3555339061 := by
  apply pocklington_prime 32 3555339061 6 13289 [(2, 2), (3, 1), (5, 1), (7, 3), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_3705983513 : Nat.Prime 3705983513 := by
  apply pocklington_prime 32 3705983513 3 5939 [(2, 3), (7, 1), (11, 1), (1013, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_1013
  · decide +kernel
  · decide +kernel

private theorem prime_3803666017 : Nat.Prime 3803666017 := by
  apply pocklington_prime 32 3803666017 5 12301 [(2, 5), (3, 1), (3221, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3221
  · decide +kernel
  · decide +kernel

private theorem prime_3845314939 : Nat.Prime 3845314939 := by
  apply pocklington_prime 32 3845314939 2 1 [(2, 1), (3, 1), (23, 1), (27864601, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_27864601
  · decide +kernel
  · decide +kernel

private theorem prime_3848243389 : Nat.Prime 3848243389 := by
  apply pocklington_prime 32 3848243389 2 1 [(2, 2), (3, 1), (11, 1), (29153359, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_29153359
  · decide +kernel
  · decide +kernel

private theorem prime_3909134963 : Nat.Prime 3909134963 := by
  apply pocklington_prime 32 3909134963 2 1 [(2, 1), (73, 1), (26774897, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_73
    · exact prime_26774897
  · decide +kernel
  · decide +kernel

private theorem prime_4021456973 : Nat.Prime 4021456973 := by
  apply pocklington_prime 32 4021456973 2 1 [(2, 2), (13, 1), (77335711, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_77335711
  · decide +kernel
  · decide +kernel

private theorem prime_4057974853 : Nat.Prime 4057974853 := by
  apply pocklington_prime 32 4057974853 2 1 [(2, 2), (3, 1), (37, 1), (9139583, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_9139583
  · decide +kernel
  · decide +kernel

private theorem prime_4697259011 : Nat.Prime 4697259011 := by
  apply pocklington_prime 33 4697259011 6 1 [(2, 1), (5, 1), (469725901, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_469725901
  · decide +kernel
  · decide +kernel

private theorem prime_4959325597 : Nat.Prime 4959325597 := by
  apply pocklington_prime 33 4959325597 6 1 [(2, 2), (3, 1), (23, 1), (97, 1), (185243, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_97
    · exact prime_185243
  · decide +kernel
  · decide +kernel

private theorem prime_5600944757 : Nat.Prime 5600944757 := by
  apply pocklington_prime 33 5600944757 2 22907 [(2, 2), (11, 1), (5557, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_5557
  · decide +kernel
  · decide +kernel

private theorem prime_5610886573 : Nat.Prime 5610886573 := by
  apply pocklington_prime 33 5610886573 5 1 [(2, 2), (3, 1), (41, 1), (11404241, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_11404241
  · decide +kernel
  · decide +kernel

private theorem prime_6885321581 : Nat.Prime 6885321581 := by
  apply pocklington_prime 33 6885321581 2 1 [(2, 2), (5, 1), (2729, 1), (126151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_2729
    · exact prime_126151
  · decide +kernel
  · decide +kernel

private theorem prime_10017360247 : Nat.Prime 10017360247 := by
  apply pocklington_prime 34 10017360247 3 1 [(2, 1), (3, 1), (23, 1), (72589567, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_72589567
  · decide +kernel
  · decide +kernel

private theorem prime_10498795589 : Nat.Prime 10498795589 := by
  apply pocklington_prime 34 10498795589 2 1 [(2, 2), (25321, 1), (103657, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_25321
    · exact prime_103657
  · decide +kernel
  · decide +kernel

private theorem prime_11313277123 : Nat.Prime 11313277123 := by
  apply pocklington_prime 34 11313277123 3 1 [(2, 1), (3, 1), (7, 1), (19, 1), (23, 1), (616393, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_23
    · exact prime_616393
  · decide +kernel
  · decide +kernel

private theorem prime_11942627797 : Nat.Prime 11942627797 := by
  apply pocklington_prime 34 11942627797 6 1 [(2, 2), (3, 3), (11, 1), (10052717, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_10052717
  · decide +kernel
  · decide +kernel

private theorem prime_16496998997 : Nat.Prime 16496998997 := by
  apply pocklington_prime 34 16496998997 2 20879 [(2, 2), (53, 1), (3727, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_53
    · exact prime_3727
  · decide +kernel
  · decide +kernel

private theorem prime_17461447307 : Nat.Prime 17461447307 := by
  apply pocklington_prime 35 17461447307 2 53987 [(2, 1), (59, 1), (2741, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_59
    · exact prime_2741
  · decide +kernel
  · decide +kernel

private theorem prime_19707683773 : Nat.Prime 19707683773 := by
  apply pocklington_prime 35 19707683773 5 1 [(2, 2), (3, 1), (7, 3), (17, 1), (281651, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_281651
  · decide +kernel
  · decide +kernel

private theorem prime_20359230601 : Nat.Prime 20359230601 := by
  apply pocklington_prime 35 20359230601 7 48683 [(2, 3), (3, 1), (5, 2), (17, 1), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_25448993807 : Nat.Prime 25448993807 := by
  apply pocklington_prime 35 25448993807 10 1 [(2, 1), (41, 1), (127, 1), (2443729, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_127
    · exact prime_2443729
  · decide +kernel
  · decide +kernel

private theorem prime_25570297523 : Nat.Prime 25570297523 := by
  apply pocklington_prime 35 25570297523 5 1 [(2, 1), (7, 1), (11, 1), (181, 1), (917353, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_181
    · exact prime_917353
  · decide +kernel
  · decide +kernel

private theorem prime_46531191151 : Nat.Prime 46531191151 := by
  apply pocklington_prime 36 46531191151 6 51521 [(2, 1), (3, 4), (5, 2), (223, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_223
  · decide +kernel
  · decide +kernel

private theorem prime_51861618869 : Nat.Prime 51861618869 := by
  apply pocklington_prime 36 51861618869 3 65393 [(2, 2), (331, 1), (599, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_331
    · exact prime_599
  · decide +kernel
  · decide +kernel

private theorem prime_80308060993 : Nat.Prime 80308060993 := by
  apply pocklington_prime 37 80308060993 5 4273 [(2, 6), (3, 2), (67, 1), (487, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_67
    · exact prime_487
  · decide +kernel
  · decide +kernel

private theorem prime_84465504919 : Nat.Prime 84465504919 := by
  apply pocklington_prime 37 84465504919 3 1 [(2, 1), (3, 3), (1564176017, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1564176017
  · decide +kernel
  · decide +kernel

private theorem prime_97312479361 : Nat.Prime 97312479361 := by
  apply pocklington_prime 37 97312479361 7 24473 [(2, 7), (3, 1), (5, 1), (19, 1), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_102496113847 : Nat.Prime 102496113847 := by
  apply pocklington_prime 37 102496113847 6 1 [(2, 1), (3, 2), (7, 1), (139, 1), (5852239, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_139
    · exact prime_5852239
  · decide +kernel
  · decide +kernel

private theorem prime_104619052523 : Nat.Prime 104619052523 := by
  apply pocklington_prime 37 104619052523 2 1 [(2, 1), (71, 1), (736753891, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_71
    · exact prime_736753891
  · decide +kernel
  · decide +kernel

private theorem prime_137556276163 : Nat.Prime 137556276163 := by
  apply pocklington_prime 38 137556276163 2 1 [(2, 1), (3, 1), (853, 1), (26876959, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_853
    · exact prime_26876959
  · decide +kernel
  · decide +kernel

private theorem prime_209238105047 : Nat.Prime 209238105047 := by
  apply pocklington_prime 38 209238105047 5 1 [(2, 1), (104619052523, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_104619052523
  · decide +kernel
  · decide +kernel

private theorem prime_236344687097 : Nat.Prime 236344687097 := by
  apply pocklington_prime 38 236344687097 3 1 [(2, 3), (7, 1), (43, 1), (98149787, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_43
    · exact prime_98149787
  · decide +kernel
  · decide +kernel

private theorem prime_249330332327 : Nat.Prime 249330332327 := by
  apply pocklington_prime 38 249330332327 5 1 [(2, 1), (31, 1), (4021456973, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_4021456973
  · decide +kernel
  · decide +kernel

private theorem prime_277811290123 : Nat.Prime 277811290123 := by
  apply pocklington_prime 39 277811290123 2 1 [(2, 1), (3, 1), (67, 1), (691072861, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_67
    · exact prime_691072861
  · decide +kernel
  · decide +kernel

private theorem prime_307168226569 : Nat.Prime 307168226569 := by
  apply pocklington_prime 39 307168226569 11 2671 [(2, 3), (3, 8), (7, 1), (313, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_313
  · decide +kernel
  · decide +kernel

private theorem prime_318538204183 : Nat.Prime 318538204183 := by
  apply pocklington_prime 39 318538204183 3 1 [(2, 1), (3, 4), (11, 2), (16250291, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_16250291
  · decide +kernel
  · decide +kernel

private theorem prime_379373067751 : Nat.Prime 379373067751 := by
  apply pocklington_prime 39 379373067751 3 1 [(2, 1), (3, 1), (5, 3), (505830757, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_505830757
  · decide +kernel
  · decide +kernel

private theorem prime_394563864677 : Nat.Prime 394563864677 := by
  apply pocklington_prime 39 394563864677 3 68567 [(2, 2), (97, 1), (14831, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_97
    · exact prime_14831
  · decide +kernel
  · decide +kernel

private theorem prime_430004845931 : Nat.Prime 430004845931 := by
  apply pocklington_prime 39 430004845931 6 1 [(2, 1), (5, 1), (11, 1), (3909134963, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_3909134963
  · decide +kernel
  · decide +kernel

private theorem prime_456494082799 : Nat.Prime 456494082799 := by
  apply pocklington_prime 39 456494082799 6 59659 [(2, 1), (3, 1), (13, 1), (263, 1), (373, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_263
    · exact prime_373
  · decide +kernel
  · decide +kernel

private theorem prime_461947005917 : Nat.Prime 461947005917 := by
  apply pocklington_prime 39 461947005917 3 1 [(2, 2), (11, 1), (10498795589, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_10498795589
  · decide +kernel
  · decide +kernel

private theorem prime_467811806281 : Nat.Prime 467811806281 := by
  apply pocklington_prime 39 467811806281 11 86197 [(2, 3), (3, 1), (5, 1), (7, 2), (13, 1), (71, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_71
  · decide +kernel
  · decide +kernel

private theorem prime_523667002657 : Nat.Prime 523667002657 := by
  apply pocklington_prime 39 523667002657 13 712961 [(2, 5), (3, 1), (7, 1), (1093, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_1093
  · decide +kernel
  · decide +kernel

private theorem prime_533661625873 : Nat.Prime 533661625873 := by
  apply pocklington_prime 39 533661625873 5 1 [(2, 4), (3, 2), (3705983513, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3705983513
  · decide +kernel
  · decide +kernel

private theorem prime_675881890991 : Nat.Prime 675881890991 := by
  apply pocklington_prime 40 675881890991 13 724783 [(2, 1), (5, 1), (93253, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_93253
  · decide +kernel
  · decide +kernel

private theorem prime_715443070763 : Nat.Prime 715443070763 := by
  apply pocklington_prime 40 715443070763 2 1 [(2, 1), (7, 1), (127, 1), (402386429, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_127
    · exact prime_402386429
  · decide +kernel
  · decide +kernel

private theorem prime_780459888079 : Nat.Prime 780459888079 := by
  apply pocklington_prime 40 780459888079 3 1 [(2, 1), (3, 2), (13, 1), (229, 1), (14564623, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_229
    · exact prime_14564623
  · decide +kernel
  · decide +kernel

private theorem prime_1132305928571 : Nat.Prime 1132305928571 := by
  apply pocklington_prime 41 1132305928571 2 1 [(2, 1), (5, 1), (41, 1), (2761721777, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_41
    · exact prime_2761721777
  · decide +kernel
  · decide +kernel

private theorem prime_1171387980793 : Nat.Prime 1171387980793 := by
  apply pocklington_prime 41 1171387980793 5 1 [(2, 3), (3, 2), (37, 1), (439710203, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_439710203
  · decide +kernel
  · decide +kernel

private theorem prime_1193312900149 : Nat.Prime 1193312900149 := by
  apply pocklington_prime 41 1193312900149 7 8087 [(2, 2), (3, 1), (37, 1), (109, 1), (3049, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_109
    · exact prime_3049
  · decide +kernel
  · decide +kernel

private theorem prime_1563602700109 : Nat.Prime 1563602700109 := by
  apply pocklington_prime 41 1563602700109 2 81077 [(2, 2), (3, 1), (599, 1), (2683, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_599
    · exact prime_2683
  · decide +kernel
  · decide +kernel

private theorem prime_1759217765581 : Nat.Prime 1759217765581 := by
  apply pocklington_prime 41 1759217765581 6 233017 [(2, 2), (3, 3), (5, 1), (11, 1), (31, 1), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_31
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_2264611857143 : Nat.Prime 2264611857143 := by
  apply pocklington_prime 42 2264611857143 5 1 [(2, 1), (1132305928571, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_1132305928571
  · decide +kernel
  · decide +kernel

private theorem prime_3909313092313 : Nat.Prime 3909313092313 := by
  apply pocklington_prime 42 3909313092313 7 1969459 [(2, 3), (3, 2), (19, 1), (1451, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_1451
  · decide +kernel
  · decide +kernel

private theorem prime_4099844553881 : Nat.Prime 4099844553881 := by
  apply pocklington_prime 42 4099844553881 3 1 [(2, 3), (5, 1), (102496113847, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_102496113847
  · decide +kernel
  · decide +kernel

private theorem prime_4343215646437 : Nat.Prime 4343215646437 := by
  apply pocklington_prime 42 4343215646437 5 1 [(2, 2), (3, 1), (277, 1), (1306623239, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_277
    · exact prime_1306623239
  · decide +kernel
  · decide +kernel

private theorem prime_4746181497403 : Nat.Prime 4746181497403 := by
  apply pocklington_prime 43 4746181497403 3 1 [(2, 1), (3, 1), (17, 1), (46531191151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_46531191151
  · decide +kernel
  · decide +kernel

private theorem prime_4981857697937 : Nat.Prime 4981857697937 := by
  apply pocklington_prime 43 4981857697937 5 148471 [(2, 4), (7, 2), (127, 1), (337, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_127
    · exact prime_337
  · decide +kernel
  · decide +kernel

private theorem prime_5364759977671 : Nat.Prime 5364759977671 := by
  apply pocklington_prime 43 5364759977671 6 1725497 [(2, 1), (3, 1), (5, 1), (37, 1), (2801, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_37
    · exact prime_2801
  · decide +kernel
  · decide +kernel

private theorem prime_5584674701497 : Nat.Prime 5584674701497 := by
  apply pocklington_prime 43 5584674701497 7 1 [(2, 3), (3, 1), (11, 2), (1923097349, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_1923097349
  · decide +kernel
  · decide +kernel

private theorem prime_7390441040441 : Nat.Prime 7390441040441 := by
  apply pocklington_prime 43 7390441040441 3 1 [(2, 3), (5, 1), (593, 1), (311570027, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_593
    · exact prime_311570027
  · decide +kernel
  · decide +kernel

private theorem prime_9207398301349 : Nat.Prime 9207398301349 := by
  apply pocklington_prime 44 9207398301349 2 1 [(2, 2), (3, 1), (13, 1), (23, 1), (67, 1), (38300963, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_23
    · exact prime_67
    · exact prime_38300963
  · decide +kernel
  · decide +kernel

private theorem prime_10236740439329 : Nat.Prime 10236740439329 := by
  apply pocklington_prime 44 10236740439329 3 1 [(2, 5), (13, 1), (29, 1), (241, 1), (3520897, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_29
    · exact prime_241
    · exact prime_3520897
  · decide +kernel
  · decide +kernel

private theorem prime_10473722609957 : Nat.Prime 10473722609957 := by
  apply pocklington_prime 44 10473722609957 2 1 [(2, 2), (31, 1), (84465504919, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_84465504919
  · decide +kernel
  · decide +kernel

private theorem prime_10934999827679 : Nat.Prime 10934999827679 := by
  apply pocklington_prime 44 10934999827679 7 79139 [(2, 1), (1627, 1), (42463, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_1627
    · exact prime_42463
  · decide +kernel
  · decide +kernel

private theorem prime_11856400945021 : Nat.Prime 11856400945021 := by
  apply pocklington_prime 44 11856400945021 2 1 [(2, 2), (3, 2), (5, 1), (647, 1), (101806637, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_647
    · exact prime_101806637
  · decide +kernel
  · decide +kernel

private theorem prime_14780882080883 : Nat.Prime 14780882080883 := by
  apply pocklington_prime 44 14780882080883 2 1 [(2, 1), (7390441040441, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_7390441040441
  · decide +kernel
  · decide +kernel

private theorem prime_17637260034881 : Nat.Prime 17637260034881 := by
  apply pocklington_prime 45 17637260034881 3 1 [(2, 6), (5, 1), (97, 1), (568210697, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_97
    · exact prime_568210697
  · decide +kernel
  · decide +kernel

private theorem prime_22015687597801 : Nat.Prime 22015687597801 := by
  apply pocklington_prime 45 22015687597801 41 1 [(2, 3), (3, 1), (5, 2), (13, 1), (23, 1), (122718437, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_23
    · exact prime_122718437
  · decide +kernel
  · decide +kernel

private theorem prime_25462058109757 : Nat.Prime 25462058109757 := by
  apply pocklington_prime 45 25462058109757 2 1 [(2, 2), (3, 1), (23, 1), (73, 1), (1263751147, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_73
    · exact prime_1263751147
  · decide +kernel
  · decide +kernel

private theorem prime_27547678215997 : Nat.Prime 27547678215997 := by
  apply pocklington_prime 45 27547678215997 14 1372369 [(2, 2), (3, 1), (349, 1), (4793, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_349
    · exact prime_4793
  · decide +kernel
  · decide +kernel

private theorem prime_28697669455813 : Nat.Prime 28697669455813 := by
  apply pocklington_prime 45 28697669455813 2 49523 [(2, 2), (3, 1), (7, 2), (131, 1), (7523, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_131
    · exact prime_7523
  · decide +kernel
  · decide +kernel

private theorem prime_48663496151353 : Nat.Prime 48663496151353 := by
  apply pocklington_prime 46 48663496151353 5 1 [(2, 3), (3, 2), (675881890991, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_675881890991
  · decide +kernel
  · decide +kernel

private theorem prime_53014776476273 : Nat.Prime 53014776476273 := by
  apply pocklington_prime 46 53014776476273 3 1 [(2, 4), (13, 1), (19, 1), (37, 1), (362558653, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_19
    · exact prime_37
    · exact prime_362558653
  · decide +kernel
  · decide +kernel

private theorem prime_53341091019473 : Nat.Prime 53341091019473 := by
  apply pocklington_prime 46 53341091019473 3 1 [(2, 4), (131, 1), (25448993807, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_131
    · exact prime_25448993807
  · decide +kernel
  · decide +kernel

private theorem prime_54878158287193 : Nat.Prime 54878158287193 := by
  apply pocklington_prime 46 54878158287193 5 1 [(2, 3), (3, 1), (6263, 1), (365094991, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_6263
    · exact prime_365094991
  · decide +kernel
  · decide +kernel

private theorem prime_72467579428577 : Nat.Prime 72467579428577 := by
  apply pocklington_prime 47 72467579428577 3 1 [(2, 5), (2264611857143, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_2264611857143
  · decide +kernel
  · decide +kernel

private theorem prime_74323515777853 : Nat.Prime 74323515777853 := by
  apply pocklington_prime 47 74323515777853 5 3441479 [(2, 2), (3, 1), (11, 1), (19, 1), (79, 1), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_19
    · exact prime_79
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_82324334351173 : Nat.Prime 82324334351173 := by
  apply pocklington_prime 47 82324334351173 5 1 [(2, 2), (3, 1), (210599, 1), (32575469, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_210599
    · exact prime_32575469
  · decide +kernel
  · decide +kernel

private theorem prime_92551047539789 : Nat.Prime 92551047539789 := by
  apply pocklington_prime 47 92551047539789 2 1 [(2, 2), (19, 2), (53, 2), (22817203, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_53
    · exact prime_22817203
  · decide +kernel
  · decide +kernel

private theorem prime_102742738049683 : Nat.Prime 102742738049683 := by
  apply pocklington_prime 47 102742738049683 2 1 [(2, 1), (3, 2), (368153, 1), (15504233, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_368153
    · exact prime_15504233
  · decide +kernel
  · decide +kernel

private theorem prime_157661163902833 : Nat.Prime 157661163902833 := by
  apply pocklington_prime 48 157661163902833 5 231019 [(2, 4), (3, 1), (349, 1), (40739, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_349
    · exact prime_40739
  · decide +kernel
  · decide +kernel

private theorem prime_184505118612863 : Nat.Prime 184505118612863 := by
  apply pocklington_prime 48 184505118612863 5 1 [(2, 1), (59, 1), (1563602700109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_59
    · exact prime_1563602700109
  · decide +kernel
  · decide +kernel

private theorem prime_196342372356257 : Nat.Prime 196342372356257 := by
  apply pocklington_prime 48 196342372356257 3 1 [(2, 5), (7, 2), (349, 1), (358791833, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_349
    · exact prime_358791833
  · decide +kernel
  · decide +kernel

private theorem prime_222041385647231 : Nat.Prime 222041385647231 := by
  apply pocklington_prime 48 222041385647231 13 154369 [(2, 1), (5, 1), (23, 1), (107, 1), (211, 1), (277, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_23
    · exact prime_107
    · exact prime_211
    · exact prime_277
  · decide +kernel
  · decide +kernel

private theorem prime_302756422009117 : Nat.Prime 302756422009117 := by
  apply pocklington_prime 49 302756422009117 7 143653 [(2, 2), (3, 1), (29, 1), (307, 1), (19727, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_307
    · exact prime_19727
  · decide +kernel
  · decide +kernel

private theorem prime_338431049916629 : Nat.Prime 338431049916629 := by
  apply pocklington_prime 49 338431049916629 3 13281529 [(2, 2), (23, 1), (47, 1), (71, 1), (83, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_47
    · exact prime_71
    · exact prime_83
  · decide +kernel
  · decide +kernel

private theorem prime_434805476571463 : Nat.Prime 434805476571463 := by
  apply pocklington_prime 49 434805476571463 3 1 [(2, 1), (3, 1), (72467579428577, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_72467579428577
  · decide +kernel
  · decide +kernel

private theorem prime_567704754958193 : Nat.Prime 567704754958193 := by
  apply pocklington_prime 50 567704754958193 3 1 [(2, 4), (2971, 1), (11942627797, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2971
    · exact prime_11942627797
  · decide +kernel
  · decide +kernel

private theorem prime_796279928888299 : Nat.Prime 796279928888299 := by
  apply pocklington_prime 50 796279928888299 2 2536361 [(2, 1), (3, 1), (53, 1), (987251, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_53
    · exact prime_987251
  · decide +kernel
  · decide +kernel

private theorem prime_1480848996994337 : Nat.Prime 1480848996994337 := by
  apply pocklington_prime 51 1480848996994337 3 1 [(2, 5), (2273, 1), (20359230601, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2273
    · exact prime_20359230601
  · decide +kernel
  · decide +kernel

private theorem prime_1815093885356291 : Nat.Prime 1815093885356291 := by
  apply pocklington_prime 51 1815093885356291 2 1 [(2, 1), (5, 1), (7, 2), (11, 1), (17, 1), (89, 1), (222572447, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_89
    · exact prime_222572447
  · decide +kernel
  · decide +kernel

private theorem prime_1819685607715103 : Nat.Prime 1819685607715103 := by
  apply pocklington_prime 51 1819685607715103 5 21120383 [(2, 1), (1087, 1), (39631, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_1087
    · exact prime_39631
  · decide +kernel
  · decide +kernel

private theorem prime_2453587368365873 : Nat.Prime 2453587368365873 := by
  apply pocklington_prime 52 2453587368365873 3 29269 [(2, 4), (47, 1), (10243, 1), (10883, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_47
    · exact prime_10243
    · exact prime_10883
  · decide +kernel
  · decide +kernel

private theorem prime_2513413129954543 : Nat.Prime 2513413129954543 := by
  apply pocklington_prime 52 2513413129954543 5 1 [(2, 1), (3, 1), (23, 1), (37, 1), (281, 1), (1751768647, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_37
    · exact prime_281
    · exact prime_1751768647
  · decide +kernel
  · decide +kernel

private theorem prime_3457622042749267 : Nat.Prime 3457622042749267 := by
  apply pocklington_prime 52 3457622042749267 2 1 [(2, 1), (3, 1), (7, 1), (82324334351173, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_82324334351173
  · decide +kernel
  · decide +kernel

private theorem prime_5547676360117973 : Nat.Prime 5547676360117973 := by
  apply pocklington_prime 53 5547676360117973 2 9368617 [(2, 2), (241, 1), (499, 1), (1231, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_241
    · exact prime_499
    · exact prime_1231
  · decide +kernel
  · decide +kernel

private theorem prime_7570390327211773 : Nat.Prime 7570390327211773 := by
  apply pocklington_prime 53 7570390327211773 6 3515539 [(2, 2), (3, 2), (97, 1), (616669, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_97
    · exact prime_616669
  · decide +kernel
  · decide +kernel

private theorem prime_8861085190774909 : Nat.Prime 8861085190774909 := by
  apply pocklington_prime 53 8861085190774909 6 593627 [(2, 2), (3, 2), (7, 1), (13, 1), (1543, 1), (2953, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_1543
    · exact prime_2953
  · decide +kernel
  · decide +kernel

private theorem prime_11632293942370469 : Nat.Prime 11632293942370469 := by
  apply pocklington_prime 54 11632293942370469 3 1461979 [(2, 2), (83, 1), (349, 1), (68669, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_83
    · exact prime_349
    · exact prime_68669
  · decide +kernel
  · decide +kernel

private theorem prime_15652997156572669 : Nat.Prime 15652997156572669 := by
  apply pocklington_prime 54 15652997156572669 6 1 [(2, 2), (3, 2), (434805476571463, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_434805476571463
  · decide +kernel
  · decide +kernel

private theorem prime_17803984478124349 : Nat.Prime 17803984478124349 := by
  apply pocklington_prime 54 17803984478124349 6 1 [(2, 2), (3, 4), (7, 1), (307, 1), (25570297523, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_307
    · exact prime_25570297523
  · decide +kernel
  · decide +kernel

private theorem prime_30779216853274517 : Nat.Prime 30779216853274517 := by
  apply pocklington_prime 55 30779216853274517 2 1 [(2, 2), (11, 1), (59, 1), (11856400945021, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_59
    · exact prime_11856400945021
  · decide +kernel
  · decide +kernel

private theorem prime_36087683221592147 : Nat.Prime 36087683221592147 := by
  apply pocklington_prime 56 36087683221592147 2 1 [(2, 1), (29, 2), (47, 1), (456494082799, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_47
    · exact prime_456494082799
  · decide +kernel
  · decide +kernel

private theorem prime_51828586622281841 : Nat.Prime 51828586622281841 := by
  apply pocklington_prime 56 51828586622281841 6 1 [(2, 4), (5, 1), (7, 1), (92551047539789, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_92551047539789
  · decide +kernel
  · decide +kernel

private theorem prime_69186562412120809 : Nat.Prime 69186562412120809 := by
  apply pocklington_prime 56 69186562412120809 7 1 [(2, 3), (3, 1), (97, 1), (9461, 1), (3141244451, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_97
    · exact prime_9461
    · exact prime_3141244451
  · decide +kernel
  · decide +kernel

private theorem prime_79869132504856291 : Nat.Prime 79869132504856291 := by
  apply pocklington_prime 57 79869132504856291 2 59362267 [(2, 1), (3, 1), (5, 1), (197, 1), (251, 1), (907, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_197
    · exact prime_251
    · exact prime_907
  · decide +kernel
  · decide +kernel

private theorem prime_92525303484856757 : Nat.Prime 92525303484856757 := by
  apply pocklington_prime 57 92525303484856757 3 130612831 [(2, 2), (211, 1), (367, 1), (2287, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_211
    · exact prime_367
    · exact prime_2287
  · decide +kernel
  · decide +kernel

private theorem prime_114835914561123841 : Nat.Prime 114835914561123841 := by
  apply pocklington_prime 57 114835914561123841 11 38653 [(2, 9), (3, 1), (5, 1), (7, 2), (349, 1), (22621, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_349
    · exact prime_22621
  · decide +kernel
  · decide +kernel

private theorem prime_120772443595719887 : Nat.Prime 120772443595719887 := by
  apply pocklington_prime 57 120772443595719887 5 1 [(2, 1), (51551, 1), (1171387980793, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_51551
    · exact prime_1171387980793
  · decide +kernel
  · decide +kernel

private theorem prime_365883785511434081 : Nat.Prime 365883785511434081 := by
  apply pocklington_prime 59 365883785511434081 3 1 [(2, 5), (5, 1), (11, 1), (109, 1), (277, 1), (6885321581, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_109
    · exact prime_277
    · exact prime_6885321581
  · decide +kernel
  · decide +kernel

private theorem prime_473000157711296729 : Nat.Prime 473000157711296729 := by
  apply pocklington_prime 59 473000157711296729 3 1 [(2, 3), (103, 1), (107, 1), (5364759977671, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_103
    · exact prime_107
    · exact prime_5364759977671
  · decide +kernel
  · decide +kernel

private theorem prime_556338525912325157 : Nat.Prime 556338525912325157 := by
  apply pocklington_prime 59 556338525912325157 3 5704499 [(2, 2), (7, 1), (11, 1), (13, 1), (37, 1), (658303, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_37
    · exact prime_658303
  · decide +kernel
  · decide +kernel

private theorem prime_687925847634172813 : Nat.Prime 687925847634172813 := by
  apply pocklington_prime 60 687925847634172813 2 1 [(2, 2), (3, 3), (7, 1), (239231, 1), (3803666017, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_239231
    · exact prime_3803666017
  · decide +kernel
  · decide +kernel

private theorem prime_987879984327104437 : Nat.Prime 987879984327104437 := by
  apply pocklington_prime 60 987879984327104437 6 1 [(2, 2), (3, 2), (277, 1), (311, 1), (318538204183, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_277
    · exact prime_311
    · exact prime_318538204183
  · decide +kernel
  · decide +kernel

private theorem prime_1675797084414989531 : Nat.Prime 1675797084414989531 := by
  apply pocklington_prime 61 1675797084414989531 2 1 [(2, 1), (5, 1), (29, 1), (109, 1), (53014776476273, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_29
    · exact prime_109
    · exact prime_53014776476273
  · decide +kernel
  · decide +kernel

private theorem prime_1746518852140345553 : Nat.Prime 1746518852140345553 := by
  apply pocklington_prime 61 1746518852140345553 3 1 [(2, 4), (109, 1), (211, 1), (4746181497403, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_109
    · exact prime_211
    · exact prime_4746181497403
  · decide +kernel
  · decide +kernel

private theorem prime_1825974273306994519 : Nat.Prime 1825974273306994519 := by
  apply pocklington_prime 61 1825974273306994519 3 1 [(2, 1), (3, 1), (74995301, 1), (4057974853, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_74995301
    · exact prime_4057974853
  · decide +kernel
  · decide +kernel

private theorem prime_2035259884744589189 : Nat.Prime 2035259884744589189 := by
  apply pocklington_prime 61 2035259884744589189 3 1 [(2, 2), (7, 1), (37, 1), (41, 1), (229, 1), (209238105047, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_37
    · exact prime_41
    · exact prime_229
    · exact prime_209238105047
  · decide +kernel
  · decide +kernel

private theorem prime_2277152295738815959 : Nat.Prime 2277152295738815959 := by
  apply pocklington_prime 61 2277152295738815959 3 1 [(2, 1), (3, 1), (151, 1), (2513413129954543, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_151
    · exact prime_2513413129954543
  · decide +kernel
  · decide +kernel

private theorem prime_3038210675611919657 : Nat.Prime 3038210675611919657 := by
  apply pocklington_prime 62 3038210675611919657 5 1 [(2, 3), (29, 1), (28349, 1), (461947005917, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_28349
    · exact prime_461947005917
  · decide +kernel
  · decide +kernel

private theorem prime_3351594168829979063 : Nat.Prime 3351594168829979063 := by
  apply pocklington_prime 62 3351594168829979063 5 1 [(2, 1), (1675797084414989531, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_1675797084414989531
  · decide +kernel
  · decide +kernel

private theorem prime_4016340239241103481 : Nat.Prime 4016340239241103481 := by
  apply pocklington_prime 62 4016340239241103481 3 1 [(2, 3), (5, 1), (7, 1), (18379, 1), (780459888079, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_18379
    · exact prime_780459888079
  · decide +kernel
  · decide +kernel

private theorem prime_4569735415745276093 : Nat.Prime 4569735415745276093 := by
  apply pocklington_prime 62 4569735415745276093 2 1195449659 [(2, 2), (647, 1), (1477051, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_647
    · exact prime_1477051
  · decide +kernel
  · decide +kernel

private theorem prime_7071389952745407137 : Nat.Prime 7071389952745407137 := by
  apply pocklington_prime 63 7071389952745407137 3 1 [(2, 5), (19, 1), (239, 1), (48663496151353, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_239
    · exact prime_48663496151353
  · decide +kernel
  · decide +kernel

private theorem prime_7273513281851561317 : Nat.Prime 7273513281851561317 := by
  apply pocklington_prime 63 7273513281851561317 5 1 [(2, 2), (3, 1), (11, 1), (13, 1), (17, 1), (109, 1), (131, 1), (17461447307, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_13
    · exact prime_17
    · exact prime_109
    · exact prime_131
    · exact prime_17461447307
  · decide +kernel
  · decide +kernel

private theorem prime_17785850410538221439 : Nat.Prime 17785850410538221439 := by
  apply pocklington_prime 64 17785850410538221439 7 1 [(2, 1), (7, 1), (229, 1), (5547676360117973, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_229
    · exact prime_5547676360117973
  · decide +kernel
  · decide +kernel

private theorem prime_26007561155890556369 : Nat.Prime 26007561155890556369 := by
  apply pocklington_prime 65 26007561155890556369 6 1638883601 [(2, 4), (7, 1), (43, 1), (103, 1), (31991, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_43
    · exact prime_103
    · exact prime_31991
  · decide +kernel
  · decide +kernel

private theorem prime_28869690772514509999 : Nat.Prime 28869690772514509999 := by
  apply pocklington_prime 65 28869690772514509999 3 30377377 [(2, 1), (3, 1), (26801, 1), (5910029, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_26801
    · exact prime_5910029
  · decide +kernel
  · decide +kernel

private theorem prime_43720747418745873557 : Nat.Prime 43720747418745873557 := by
  apply pocklington_prime 66 43720747418745873557 2 1 [(2, 2), (409, 1), (50077, 1), (533661625873, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_409
    · exact prime_50077
    · exact prime_533661625873
  · decide +kernel
  · decide +kernel

private theorem prime_98999459338435699919 : Nat.Prime 98999459338435699919 := by
  apply pocklington_prime 67 98999459338435699919 7 1 [(2, 1), (7, 1), (7071389952745407137, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7071389952745407137
  · decide +kernel
  · decide +kernel

private theorem prime_171857646012809566969 : Nat.Prime 171857646012809566969 := by
  apply pocklington_prime 68 171857646012809566969 7 1 [(2, 3), (3, 1), (19, 1), (109, 1), (3457622042749267, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_109
    · exact prime_3457622042749267
  · decide +kernel
  · decide +kernel

private theorem prime_1407496284259517575399 : Nat.Prime 1407496284259517575399 := by
  apply pocklington_prime 71 1407496284259517575399 6 1 [(2, 1), (3, 1), (11, 1), (31, 1), (687925847634172813, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_31
    · exact prime_687925847634172813
  · decide +kernel
  · decide +kernel

private theorem prime_1567788427285810782881 : Nat.Prime 1567788427285810782881 := by
  apply pocklington_prime 71 1567788427285810782881 7 1 [(2, 5), (5, 1), (283, 1), (337, 1), (102742738049683, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_283
    · exact prime_337
    · exact prime_102742738049683
  · decide +kernel
  · decide +kernel

private theorem prime_1780051652040095043377 : Nat.Prime 1780051652040095043377 := by
  apply pocklington_prime 71 1780051652040095043377 3 12000357179 [(2, 4), (13, 2), (53, 2), (59, 1), (331, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_53
    · exact prime_59
    · exact prime_331
  · decide +kernel
  · decide +kernel

private theorem prime_2522943287475336076931 : Nat.Prime 2522943287475336076931 := by
  apply pocklington_prime 72 2522943287475336076931 2 1 [(2, 1), (5, 1), (19, 1), (79, 1), (911, 1), (184505118612863, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_79
    · exact prime_911
    · exact prime_184505118612863
  · decide +kernel
  · decide +kernel

private theorem prime_3657518184562395883481 : Nat.Prime 3657518184562395883481 := by
  apply pocklington_prime 72 3657518184562395883481 3 1 [(2, 3), (5, 1), (8361953, 1), (10934999827679, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_8361953
    · exact prime_10934999827679
  · decide +kernel
  · decide +kernel

private theorem prime_5766523862311423508987 : Nat.Prime 5766523862311423508987 := by
  apply pocklington_prime 73 5766523862311423508987 2 1 [(2, 1), (13, 1), (73, 1), (3038210675611919657, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_73
    · exact prime_3038210675611919657
  · decide +kernel
  · decide +kernel

private theorem prime_16571666553574724503627 : Nat.Prime 16571666553574724503627 := by
  apply pocklington_prime 74 16571666553574724503627 2 1 [(2, 1), (3, 1), (11, 1), (13, 1), (877297, 1), (22015687597801, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_13
    · exact prime_877297
    · exact prime_22015687597801
  · decide +kernel
  · decide +kernel

private theorem prime_64972933175228881583749 : Nat.Prime 64972933175228881583749 := by
  apply pocklington_prime 76 64972933175228881583749 6 1 [(2, 2), (3, 1), (11, 2), (23, 1), (109, 1), (701, 1), (25462058109757, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_23
    · exact prime_109
    · exact prime_701
    · exact prime_25462058109757
  · decide +kernel
  · decide +kernel

private theorem prime_117070097457656623005977 : Nat.Prime 117070097457656623005977 := by
  apply pocklington_prime 77 117070097457656623005977 3 1 [(2, 3), (59, 1), (103, 1), (162917, 1), (14780882080883, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_59
    · exact prime_103
    · exact prime_162917
    · exact prime_14780882080883
  · decide +kernel
  · decide +kernel

private theorem prime_461291203265457936024109 : Nat.Prime 461291203265457936024109 := by
  apply pocklington_prime 79 461291203265457936024109 6 1 [(2, 2), (3, 2), (7, 1), (13, 1), (41, 1), (43, 1), (79869132504856291, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_41
    · exact prime_43
    · exact prime_79869132504856291
  · decide +kernel
  · decide +kernel

private theorem prime_3687531861438052950582913 : Nat.Prime 3687531861438052950582913 := by
  apply pocklington_prime 82 3687531861438052950582913 5 1 [(2, 7), (3, 1), (97, 1), (98999459338435699919, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_97
    · exact prime_98999459338435699919
  · decide +kernel
  · decide +kernel

private theorem prime_4091102936121805539709429 : Nat.Prime 4091102936121805539709429 := by
  apply pocklington_prime 82 4091102936121805539709429 6 9413071 [(2, 2), (3, 2), (17, 1), (103, 1), (744493, 1), (9261041, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_103
    · exact prime_744493
    · exact prime_9261041
  · decide +kernel
  · decide +kernel

private theorem prime_4445303707316031001009861 : Nat.Prime 4445303707316031001009861 := by
  apply pocklington_prime 82 4445303707316031001009861 6 1 [(2, 2), (3, 1), (5, 1), (67, 1), (359, 1), (1697, 1), (1815093885356291, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_67
    · exact prime_359
    · exact prime_1697
    · exact prime_1815093885356291
  · decide +kernel
  · decide +kernel

private theorem prime_5959358935984527488648293 : Nat.Prime 5959358935984527488648293 := by
  apply pocklington_prime 83 5959358935984527488648293 6 6685402121 [(2, 2), (3, 1), (127, 1), (313, 1), (1868713421, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_127
    · exact prime_313
    · exact prime_1868713421
  · decide +kernel
  · decide +kernel

private theorem prime_5996189356733355044555777 : Nat.Prime 5996189356733355044555777 := by
  apply pocklington_prime 83 5996189356733355044555777 3 1 [(2, 10), (17, 1), (19, 2), (31, 1), (30779216853274517, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_19
    · exact prime_31
    · exact prime_30779216853274517
  · decide +kernel
  · decide +kernel

private theorem prime_12664651565767139143440203 : Nat.Prime 12664651565767139143440203 := by
  apply pocklington_prime 84 12664651565767139143440203 2 1 [(2, 1), (11, 1), (409, 1), (1407496284259517575399, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_409
    · exact prime_1407496284259517575399
  · decide +kernel
  · decide +kernel

private theorem prime_38555914826054546965902503 : Nat.Prime 38555914826054546965902503 := by
  apply pocklington_prime 85 38555914826054546965902503 5 1 [(2, 1), (5751877, 1), (3351594168829979063, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5751877
    · exact prime_3351594168829979063
  · decide +kernel
  · decide +kernel

private theorem prime_49822599763422511139313971 : Nat.Prime 49822599763422511139313971 := by
  apply pocklington_prime 86 49822599763422511139313971 2 1 [(2, 1), (5, 1), (37, 1), (8602549, 1), (15652997156572669, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_37
    · exact prime_8602549
    · exact prime_15652997156572669
  · decide +kernel
  · decide +kernel

private theorem prime_61419843797108821994684149 : Nat.Prime 61419843797108821994684149 := by
  apply pocklington_prime 86 61419843797108821994684149 2 1 [(2, 2), (3, 1), (7, 2), (57403057, 1), (1819685607715103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_57403057
    · exact prime_1819685607715103
  · decide +kernel
  · decide +kernel

private theorem prime_275700717951546566946854497 : Nat.Prime 275700717951546566946854497 := by
  apply pocklington_prime 88 275700717951546566946854497 30 1 [(2, 5), (3, 1), (7, 1), (13, 1), (19, 1), (46027, 1), (36087683221592147, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_46027
    · exact prime_36087683221592147
  · decide +kernel
  · decide +kernel

private theorem prime_1196906582799680540867932481 : Nat.Prime 1196906582799680540867932481 := by
  apply pocklington_prime 90 1196906582799680540867932481 3 1 [(2, 6), (5, 1), (4697259011, 1), (796279928888299, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_4697259011
    · exact prime_796279928888299
  · decide +kernel
  · decide +kernel

private theorem prime_3605014511370167658033407009 : Nat.Prime 3605014511370167658033407009 := by
  apply pocklington_prime 92 3605014511370167658033407009 3 112808609 [(2, 5), (317, 1), (419, 1), (405781, 1), (18528907, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_317
    · exact prime_419
    · exact prime_405781
    · exact prime_18528907
  · decide +kernel
  · decide +kernel

private theorem prime_10255873343730509492930065799 : Nat.Prime 10255873343730509492930065799 := by
  apply pocklington_prime 94 10255873343730509492930065799 7 1 [(2, 1), (7, 1), (19, 1), (38555914826054546965902503, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_19
    · exact prime_38555914826054546965902503
  · decide +kernel
  · decide +kernel

private theorem prime_20511746687461018985860131599 : Nat.Prime 20511746687461018985860131599 := by
  apply pocklington_prime 95 20511746687461018985860131599 13 1 [(2, 1), (10255873343730509492930065799, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_10255873343730509492930065799
  · decide +kernel
  · decide +kernel

private theorem prime_45631782073509981025650312961 : Nat.Prime 45631782073509981025650312961 := by
  apply pocklington_prime 96 45631782073509981025650312961 7 1 [(2, 8), (3, 3), (5, 1), (19, 2), (3657518184562395883481, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_3657518184562395883481
  · decide +kernel
  · decide +kernel

private theorem prime_46599659711047809652593889369 : Nat.Prime 46599659711047809652593889369 := by
  apply pocklington_prime 96 46599659711047809652593889369 11 1 [(2, 3), (3, 4), (103, 1), (382363, 1), (1825974273306994519, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_103
    · exact prime_382363
    · exact prime_1825974273306994519
  · decide +kernel
  · decide +kernel

private theorem prime_6127581899703807800001946665349 : Nat.Prime 6127581899703807800001946665349 := by
  apply pocklington_prime 103 6127581899703807800001946665349 11 1 [(2, 2), (3, 1), (37, 1), (277, 1), (49822599763422511139313971, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_277
    · exact prime_49822599763422511139313971
  · decide +kernel
  · decide +kernel

private theorem prime_11264029918519957463227353215971 : Nat.Prime 11264029918519957463227353215971 := by
  apply pocklington_prime 104 11264029918519957463227353215971 3 3256004744291207 [(2, 1), (3, 1), (5, 1), (107, 1), (1721, 1), (3571, 1), (175361, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_107
    · exact prime_1721
    · exact prime_3571
    · exact prime_175361
  · decide +kernel
  · decide +kernel

private theorem prime_201680966734278289582033434408023 : Nat.Prime 201680966734278289582033434408023 := by
  apply pocklington_prime 108 201680966734278289582033434408023 5 14323193711311 [(2, 1), (672193, 1), (10473722609957, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_672193
    · exact prime_10473722609957
  · decide +kernel
  · decide +kernel

private theorem prime_1146082321503356186450588334541909 : Nat.Prime 1146082321503356186450588334541909 := by
  apply pocklington_prime 110 1146082321503356186450588334541909 6 1468058062009897 [(2, 2), (3, 1), (67487207, 1), (963984121, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_67487207
    · exact prime_963984121
  · decide +kernel
  · decide +kernel

private theorem prime_1457233164652026047607334399769549 : Nat.Prime 1457233164652026047607334399769549 := by
  apply pocklington_prime 111 1457233164652026047607334399769549 2 115213928697689 [(2, 2), (11, 1), (19, 1), (167, 1), (173, 1), (523667002657, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_19
    · exact prime_167
    · exact prime_173
    · exact prime_523667002657
  · decide +kernel
  · decide +kernel

private theorem prime_2876642249172016326160696843982089 : Nat.Prime 2876642249172016326160696843982089 := by
  apply pocklington_prime 112 2876642249172016326160696843982089 11 297038149196359 [(2, 3), (3, 1), (7, 4), (443, 1), (379373067751, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_443
    · exact prime_379373067751
  · decide +kernel
  · decide +kernel

private theorem prime_7414403600804771119435372209419407 : Nat.Prime 7414403600804771119435372209419407 := by
  apply pocklington_prime 113 7414403600804771119435372209419407 17 591409108153 [(2, 1), (3, 2), (2507066293, 1), (277811290123, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2507066293
    · exact prime_277811290123
  · decide +kernel
  · decide +kernel

private theorem prime_13711102097058026572747505861472833 : Nat.Prime 13711102097058026572747505861472833 := by
  apply pocklington_prime 114 13711102097058026572747505861472833 3 1 [(2, 6), (53341091019473, 1), (4016340239241103481, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_53341091019473
    · exact prime_4016340239241103481
  · decide +kernel
  · decide +kernel

private theorem prime_69198375955803998736265946505615589 : Nat.Prime 69198375955803998736265946505615589 := by
  apply pocklington_prime 116 69198375955803998736265946505615589 6 12966209312411 [(2, 2), (3, 1), (7, 1), (9811, 1), (22003, 1), (146837, 1), (2004347, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_9811
    · exact prime_22003
    · exact prime_146837
    · exact prime_2004347
  · decide +kernel
  · decide +kernel

private theorem prime_104167755499168696693743867494211841 : Nat.Prime 104167755499168696693743867494211841 := by
  apply pocklington_prime 117 104167755499168696693743867494211841 39 517534814903 [(2, 8), (3, 5), (5, 1), (271, 1), (426331, 1), (5600944757, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_271
    · exact prime_426331
    · exact prime_5600944757
  · decide +kernel
  · decide +kernel

private theorem prime_272228366701110094945972142240159033 : Nat.Prime 272228366701110094945972142240159033 := by
  apply pocklington_prime 118 272228366701110094945972142240159033 3 379883779159 [(2, 3), (7, 2), (13, 1), (631, 1), (2775011, 1), (80308060993, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_631
    · exact prime_2775011
    · exact prime_80308060993
  · decide +kernel
  · decide +kernel

private theorem prime_3194753987813988499397428643895659569 : Nat.Prime 3194753987813988499397428643895659569 := by
  apply pocklington_prime 122 3194753987813988499397428643895659569 23 1 [(2, 4), (3, 1), (7, 1), (13, 1), (53, 1), (224683, 1), (61419843797108821994684149, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_53
    · exact prime_224683
    · exact prime_61419843797108821994684149
  · decide +kernel
  · decide +kernel

private theorem prime_100232697175728485028323519008863739429 : Nat.Prime 100232697175728485028323519008863739429 := by
  apply pocklington_prime 127 100232697175728485028323519008863739429 2 6450306534844237243 [(2, 2), (3, 1), (2281, 1), (567704754958193, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2281
    · exact prime_567704754958193
  · decide +kernel
  · decide +kernel

private theorem prime_300252152912781460965937869044121029341 : Nat.Prime 300252152912781460965937869044121029341 := by
  apply pocklington_prime 128 300252152912781460965937869044121029341 2 631398425550472511 [(2, 2), (3, 1), (5, 1), (19, 1), (113, 1), (661, 1), (5584674701497, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_113
    · exact prime_661
    · exact prime_5584674701497
  · decide +kernel
  · decide +kernel

private theorem prime_3477396520339709531699943780276325113101 : Nat.Prime 3477396520339709531699943780276325113101 := by
  apply pocklington_prime 132 3477396520339709531699943780276325113101 3 41913070343 [(2, 2), (5, 2), (29, 1), (271, 1), (95089, 1), (98133829, 1), (11313277123, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_29
    · exact prime_271
    · exact prime_95089
    · exact prime_98133829
    · exact prime_11313277123
  · decide +kernel
  · decide +kernel

private theorem prime_104098941490565575247641178172348560863433 : Nat.Prime 104098941490565575247641178172348560863433 := by
  apply pocklington_prime 137 104098941490565575247641178172348560863433 3 1 [(2, 3), (31, 1), (307, 1), (1193, 1), (1146082321503356186450588334541909, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_307
    · exact prime_1193
    · exact prime_1146082321503356186450588334541909
  · decide +kernel
  · decide +kernel

private theorem prime_514547592795563165706564951879355960859701 : Nat.Prime 514547592795563165706564951879355960859701 := by
  apply pocklington_prime 139 514547592795563165706564951879355960859701 6 24942811499219 [(2, 2), (3, 1), (5, 2), (7, 3), (131, 1), (373272577, 1), (4099844553881, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_131
    · exact prime_373272577
    · exact prime_4099844553881
  · decide +kernel
  · decide +kernel

private theorem prime_50455592168903227107903715726570129520096917 : Nat.Prime 50455592168903227107903715726570129520096917 := by
  apply pocklington_prime 146 50455592168903227107903715726570129520096917 5 1 [(2, 2), (3, 1), (97, 1), (3848243389, 1), (11264029918519957463227353215971, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_97
    · exact prime_3848243389
    · exact prime_11264029918519957463227353215971
  · decide +kernel
  · decide +kernel

private theorem prime_191437330788353810703161186390934601749418469 : Nat.Prime 191437330788353810703161186390934601749418469 := by
  apply pocklington_prime 148 191437330788353810703161186390934601749418469 2 49745452386343039229 [(2, 2), (89, 1), (1353887, 1), (14656963, 1), (544749497, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_89
    · exact prime_1353887
    · exact prime_14656963
    · exact prime_544749497
  · decide +kernel
  · decide +kernel

private theorem prime_685768086213879870822884038313998613512717997 : Nat.Prime 685768086213879870822884038313998613512717997 := by
  apply pocklington_prime 149 685768086213879870822884038313998613512717997 3 1 [(2, 2), (11, 1), (17, 1), (19, 3), (491, 1), (272228366701110094945972142240159033, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_17
    · exact prime_19
    · exact prime_491
    · exact prime_272228366701110094945972142240159033
  · decide +kernel
  · decide +kernel

private theorem prime_114193878466223527772144221955949216864968539889 : Nat.Prime 114193878466223527772144221955949216864968539889 := by
  apply pocklington_prime 157 114193878466223527772144221955949216864968539889 3 46126981277409499231789 [(2, 4), (7, 1), (37, 1), (1213, 1), (49164763, 1), (10017360247, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_37
    · exact prime_1213
    · exact prime_49164763
    · exact prime_10017360247
  · decide +kernel
  · decide +kernel

private theorem prime_269801013130578289260026585367485151878717233637 : Nat.Prime 269801013130578289260026585367485151878717233637 := by
  apply pocklington_prime 158 269801013130578289260026585367485151878717233637 3 1 [(2, 2), (19, 2), (51828586622281841, 1), (3605014511370167658033407009, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_51828586622281841
    · exact prime_3605014511370167658033407009
  · decide +kernel
  · decide +kernel

private theorem prime_39195996877934852263618496850257438610166561426207 : Nat.Prime 39195996877934852263618496850257438610166561426207 := by
  apply pocklington_prime 165 39195996877934852263618496850257438610166561426207 5 31871860832753 [(2, 1), (3, 2), (858589, 1), (2247541, 1), (3845314939, 1), (9207398301349, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_858589
    · exact prime_2247541
    · exact prime_3845314939
    · exact prime_9207398301349
  · decide +kernel
  · decide +kernel

private theorem prime_71886806411385266818871175012413599350287882353789 : Nat.Prime 71886806411385266818871175012413599350287882353789 := by
  apply pocklington_prime 166 71886806411385266818871175012413599350287882353789 6 1 [(2, 2), (3, 1), (31, 1), (349, 1), (43720747418745873557, 1), (12664651565767139143440203, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_349
    · exact prime_43720747418745873557
    · exact prime_12664651565767139143440203
  · decide +kernel
  · decide +kernel

private theorem prime_627135950046957636217895949604119017762664982819313 : Nat.Prime 627135950046957636217895949604119017762664982819313 := by
  apply pocklington_prime 169 627135950046957636217895949604119017762664982819313 3 1 [(2, 4), (39195996877934852263618496850257438610166561426207, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_39195996877934852263618496850257438610166561426207
  · decide +kernel
  · decide +kernel

private theorem prime_9045895269141802005455245118874839920795243025964953 : Nat.Prime 9045895269141802005455245118874839920795243025964953 := by
  apply pocklington_prime 173 9045895269141802005455245118874839920795243025964953 3 1 [(2, 3), (73, 1), (2719, 1), (3909313092313, 1), (1457233164652026047607334399769549, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_73
    · exact prime_2719
    · exact prime_3909313092313
    · exact prime_1457233164652026047607334399769549
  · decide +kernel
  · decide +kernel

private theorem prime_15122794963477958801767628736641696877820044716621489 : Nat.Prime 15122794963477958801767628736641696877820044716621489 := by
  apply pocklington_prime 174 15122794963477958801767628736641696877820044716621489 3 1 [(2, 4), (313, 1), (2522943287475336076931, 1), (1196906582799680540867932481, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_313
    · exact prime_2522943287475336076931
    · exact prime_1196906582799680540867932481
  · decide +kernel
  · decide +kernel

private theorem prime_2210377779810599738874402632542748023280773857561455801 : Nat.Prime 2210377779810599738874402632542748023280773857561455801 := by
  apply pocklington_prime 181 2210377779810599738874402632542748023280773857561455801 3 108080547438599574996667381 [(2, 3), (5, 2), (7, 1), (17, 1), (73, 1), (53013347, 1), (222041385647231, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_73
    · exact prime_53013347
    · exact prime_222041385647231
  · decide +kernel
  · decide +kernel

private theorem prime_33270794494862287942126749490038623066541566189518417901 : Nat.Prime 33270794494862287942126749490038623066541566189518417901 := by
  apply pocklington_prime 185 33270794494862287942126749490038623066541566189518417901 3 1 [(2, 2), (5, 2), (19, 2), (4569735415745276093, 1), (201680966734278289582033434408023, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_4569735415745276093
    · exact prime_201680966734278289582033434408023
  · decide +kernel
  · decide +kernel

private theorem prime_676225826717693246267753651425201502096185217869204605841 : Nat.Prime 676225826717693246267753651425201502096185217869204605841 := by
  apply pocklington_prime 189 676225826717693246267753651425201502096185217869204605841 7 1 [(2, 4), (3, 2), (5, 1), (109, 1), (28697669455813, 1), (300252152912781460965937869044121029341, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_109
    · exact prime_28697669455813
    · exact prime_300252152912781460965937869044121029341
  · decide +kernel
  · decide +kernel

private theorem prime_6395375588121100883440814657083560825282870457413014051377 : Nat.Prime 6395375588121100883440814657083560825282870457413014051377 := by
  apply pocklington_prime 193 6395375588121100883440814657083560825282870457413014051377 5 1 [(2, 4), (3, 1), (11, 1), (13, 1), (103, 1), (9045895269141802005455245118874839920795243025964953, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_13
    · exact prime_103
    · exact prime_9045895269141802005455245118874839920795243025964953
  · decide +kernel
  · decide +kernel

private theorem prime_16604357881937225238424512575661123150885173218001655977113 : Nat.Prime 16604357881937225238424512575661123150885173218001655977113 := by
  apply pocklington_prime 194 16604357881937225238424512575661123150885173218001655977113 11 1 [(2, 3), (3, 1), (313, 1), (2210377779810599738874402632542748023280773857561455801, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_313
    · exact prime_2210377779810599738874402632542748023280773857561455801
  · decide +kernel
  · decide +kernel

private theorem prime_109523613891960622128918772611717566734022062134617569680233 : Nat.Prime 109523613891960622128918772611717566734022062134617569680233 := by
  apply pocklington_prime 197 109523613891960622128918772611717566734022062134617569680233 3 1 [(2, 3), (331, 1), (10891667, 1), (54878158287193, 1), (69198375955803998736265946505615589, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_331
    · exact prime_10891667
    · exact prime_54878158287193
    · exact prime_69198375955803998736265946505615589
  · decide +kernel
  · decide +kernel

private theorem prime_9593963676285821579895400611891812054374771943664575363659273 : Nat.Prime 9593963676285821579895400611891812054374771943664575363659273 := by
  apply pocklington_prime 203 9593963676285821579895400611891812054374771943664575363659273 15 5869376905485132040632918197 [(2, 3), (3, 1), (7, 2), (37, 1), (16496998997, 1), (2277152295738815959, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_37
    · exact prime_16496998997
    · exact prime_2277152295738815959
  · decide +kernel
  · decide +kernel

private theorem prime_44330544153812472562387530302993597418712010163095512613990869 : Nat.Prime 44330544153812472562387530302993597418712010163095512613990869 := by
  apply pocklington_prime 205 44330544153812472562387530302993597418712010163095512613990869 14 5911006068858460555469061379709 [(2, 2), (3, 2), (13, 1), (277, 1), (3491, 1), (16571666553574724503627, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_277
    · exact prime_3491
    · exact prime_16571666553574724503627
  · decide +kernel
  · decide +kernel

private theorem prime_2579952711176655735937970997173991075191455315147085559008964881 : Nat.Prime 2579952711176655735937970997173991075191455315147085559008964881 := by
  apply pocklington_prime 211 2579952711176655735937970997173991075191455315147085559008964881 3 1 [(2, 4), (5, 1), (7, 1), (181, 1), (1303, 1), (1991376059, 1), (715443070763, 1), (13711102097058026572747505861472833, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_181
    · exact prime_1303
    · exact prime_1991376059
    · exact prime_715443070763
    · exact prime_13711102097058026572747505861472833
  · decide +kernel
  · decide +kernel

private theorem prime_3642077276006204715526548004486882147594843940603326473967528439 : Nat.Prime 3642077276006204715526548004486882147594843940603326473967528439 := by
  apply pocklington_prime 212 3642077276006204715526548004486882147594843940603326473967528439 13 2874513918728613882862345453979 [(2, 1), (23, 1), (53, 1), (8786123, 1), (137556276163, 1), (430004845931, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_53
    · exact prime_8786123
    · exact prime_137556276163
    · exact prime_430004845931
  · decide +kernel
  · decide +kernel

private theorem prime_62728037516756258715574777675141252652561861165291767427250856249 : Nat.Prime 62728037516756258715574777675141252652561861165291767427250856249 := by
  apply pocklington_prime 216 62728037516756258715574777675141252652561861165291767427250856249 13 1 [(2, 3), (3, 1), (7, 1), (61, 1), (79, 1), (19139, 1), (5610886573, 1), (97312479361, 1), (7414403600804771119435372209419407, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_61
    · exact prime_79
    · exact prime_19139
    · exact prime_5610886573
    · exact prime_97312479361
    · exact prime_7414403600804771119435372209419407
  · decide +kernel
  · decide +kernel

private theorem prime_80301657687590797172184505227259097921678080254248376642081905777 : Nat.Prime 80301657687590797172184505227259097921678080254248376642081905777 := by
  apply pocklington_prime 216 80301657687590797172184505227259097921678080254248376642081905777 3 9293781619204650634363907567 [(2, 4), (337, 1), (677, 1), (8089, 1), (11887, 1), (211873, 1), (465989, 1), (249330332327, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_337
    · exact prime_677
    · exact prime_8089
    · exact prime_11887
    · exact prime_211873
    · exact prime_465989
    · exact prime_249330332327
  · decide +kernel
  · decide +kernel

private theorem prime_1439613612836573900653387816423087019956832065852073741927002403599 : Nat.Prime 1439613612836573900653387816423087019956832065852073741927002403599 := by
  apply pocklington_prime 220 1439613612836573900653387816423087019956832065852073741927002403599 3 1 [(2, 1), (3, 2), (31, 1), (2579952711176655735937970997173991075191455315147085559008964881, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_2579952711176655735937970997173991075191455315147085559008964881
  · decide +kernel
  · decide +kernel

private theorem prime_502098685634155897289177493194939124676750877902497950209192655217041100557 : Nat.Prime 502098685634155897289177493194939124676750877902497950209192655217041100557 := by
  apply pocklington_prime 249 502098685634155897289177493194939124676750877902497950209192655217041100557 3 1 [(2, 2), (13, 1), (349, 1), (13457, 1), (20511746687461018985860131599, 1), (100232697175728485028323519008863739429, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_349
    · exact prime_13457
    · exact prime_20511746687461018985860131599
    · exact prime_100232697175728485028323519008863739429
  · decide +kernel
  · decide +kernel

private theorem prime_7778262174697629363453785911921127017017123583828869656300351035087381155797 : Nat.Prime 7778262174697629363453785911921127017017123583828869656300351035087381155797 := by
  apply pocklington_prime 253 7778262174697629363453785911921127017017123583828869656300351035087381155797 3 1 [(2, 2), (271, 1), (1693, 1), (67567, 1), (62728037516756258715574777675141252652561861165291767427250856249, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_271
    · exact prime_1693
    · exact prime_67567
    · exact prime_62728037516756258715574777675141252652561861165291767427250856249
  · decide +kernel
  · decide +kernel

private theorem prime_15971330269144846039246876225999124906492824909441141855981389550399714935349 : Nat.Prime 15971330269144846039246876225999124906492824909441141855981389550399714935349 := by
  apply pocklington_prime 254 15971330269144846039246876225999124906492824909441141855981389550399714935349 6 6664335513630341437600880349241 [(2, 2), (3, 2), (7, 1), (19, 1), (43, 1), (5419, 1), (120772443595719887, 1), (17785850410538221439, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_43
    · exact prime_5419
    · exact prime_120772443595719887
    · exact prime_17785850410538221439
  · decide +kernel
  · decide +kernel

private theorem prime_218077088253547751118150364218766113473203559083882843634003476434461277737777 : Nat.Prime 218077088253547751118150364218766113473203559083882843634003476434461277737777 := by
  apply pocklington_prime 257 218077088253547751118150364218766113473203559083882843634003476434461277737777 5 1 [(2, 4), (7, 3), (43, 1), (253733801, 1), (3642077276006204715526548004486882147594843940603326473967528439, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_43
    · exact prime_253733801
    · exact prime_3642077276006204715526548004486882147594843940603326473967528439
  · decide +kernel
  · decide +kernel

private theorem prime_546889939021685433057736691102762671948973556024580503929914710243151433970315133 : Nat.Prime 546889939021685433057736691102762671948973556024580503929914710243151433970315133 := by
  apply pocklington_prime 269 546889939021685433057736691102762671948973556024580503929914710243151433970315133 5 1 [(2, 2), (3, 2), (29, 1), (41, 1), (307, 1), (27046681, 1), (2453587368365873, 1), (627135950046957636217895949604119017762664982819313, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_41
    · exact prime_307
    · exact prime_27046681
    · exact prime_2453587368365873
    · exact prime_627135950046957636217895949604119017762664982819313
  · decide +kernel
  · decide +kernel

private theorem prime_174802489983036114824652187998285176088688960233070621341831261037900623118593165911 : Nat.Prime 174802489983036114824652187998285176088688960233070621341831261037900623118593165911 := by
  apply pocklington_prime 277 174802489983036114824652187998285176088688960233070621341831261037900623118593165911 14 1 [(2, 1), (5, 1), (266183, 1), (77168353, 1), (4445303707316031001009861, 1), (191437330788353810703161186390934601749418469, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_266183
    · exact prime_77168353
    · exact prime_4445303707316031001009861
    · exact prime_191437330788353810703161186390934601749418469
  · decide +kernel
  · decide +kernel

private theorem prime_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 : Nat.Prime 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 := by
  apply pocklington_prime 281 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 7 30856060928529122250731247863961614428973 [(2, 2), (3, 3), (5, 1), (11, 1), (29, 1), (31, 1), (41, 1), (43, 1), (71, 1), (113, 1), (127, 1), (281, 1), (283, 1), (86171, 1), (122921, 1), (1681003, 1), (7416361, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_29
    · exact prime_31
    · exact prime_41
    · exact prime_43
    · exact prime_71
    · exact prime_113
    · exact prime_127
    · exact prime_281
    · exact prime_283
    · exact prime_86171
    · exact prime_122921
    · exact prime_1681003
    · exact prime_7416361
  · decide +kernel
  · decide +kernel

private theorem prime_15541351137805832567355695254588151253139260287603415802670284661840802443732044480513 : Nat.Prime 15541351137805832567355695254588151253139260287603415802670284661840802443732044480513 := by
  apply pocklington_prime 284 15541351137805832567355695254588151253139260287603415802670284661840802443732044480513 5 2787593149816327892691964784081045188247553 [(2, 142)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_13431124120336562918666975517036239789950504948468214261420946773108132277940224495937597 : Nat.Prime 13431124120336562918666975517036239789950504948468214261420946773108132277940224495937597 := by
  apply pocklington_prime 293 13431124120336562918666975517036239789950504948468214261420946773108132277940224495937597 6 1 [(2, 2), (3, 1), (19, 1), (337, 1), (174802489983036114824652187998285176088688960233070621341831261037900623118593165911, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_337
    · exact prime_174802489983036114824652187998285176088688960233070621341831261037900623118593165911
  · decide +kernel
  · decide +kernel

private theorem prime_649797275497185142198020714431930609106230118173961398445319861407130604696640495961300489657 : Nat.Prime 649797275497185142198020714431930609106230118173961398445319861407130604696640495961300489657 := by
  apply pocklington_prime 309 649797275497185142198020714431930609106230118173961398445319861407130604696640495961300489657 5 2549047899904876450327217189 [(2, 3), (3, 2), (59, 1), (367, 1), (95947, 1), (10236740439329, 1), (28869690772514509999, 1), (5766523862311423508987, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_59
    · exact prime_367
    · exact prime_95947
    · exact prime_10236740439329
    · exact prime_28869690772514509999
    · exact prime_5766523862311423508987
  · decide +kernel
  · decide +kernel

private theorem prime_1484943149750594078473339925841207618951167421144378836638232405672667978963835563038783794577 : Nat.Prime 1484943149750594078473339925841207618951167421144378836638232405672667978963835563038783794577 := by
  apply pocklington_prime 310 1484943149750594078473339925841207618951167421144378836638232405672667978963835563038783794577 3 1 [(2, 4), (331, 1), (11351, 1), (11587, 1), (1480848996994337, 1), (1439613612836573900653387816423087019956832065852073741927002403599, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_331
    · exact prime_11351
    · exact prime_11587
    · exact prime_1480848996994337
    · exact prime_1439613612836573900653387816423087019956832065852073741927002403599
  · decide +kernel
  · decide +kernel

private theorem prime_300613450595050653169853516389035139504087366260264943426013315702268533480936328328948524855350568033150042113 : Nat.Prime 300613450595050653169853516389035139504087366260264943426013315702268533480936328328948524855350568033150042113 := by
  apply pocklington_prime 367 300613450595050653169853516389035139504087366260264943426013315702268533480936328328948524855350568033150042113 3 12259964326927110866866776217202473468949912977468817407 [(2, 184)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact prime_2
  · decide +kernel
  · decide +kernel

private theorem case_259_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 259 ∣ p - 1 → 4 * 259 ∣ q - 1 →
      p * q ∣ 2 ^ 259 - 2 ^ ((259 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (149, 1), (184481113, 1), (2035259884744589189, 1), (114193878466223527772144221955949216864968539889, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_149
    · exact prime_184481113
    · exact prime_2035259884744589189
    · exact prime_114193878466223527772144221955949216864968539889
  · decide +kernel

private theorem case_259_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 259 ∣ p - 1 → 4 * 259 ∣ q - 1 →
      p * q ∣ 2 ^ 259 + 2 ^ ((259 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(113, 1), (593, 1), (6217, 1), (231769777, 1), (9593963676285821579895400611891812054374771943664575363659273, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_113
    · exact prime_593
    · exact prime_6217
    · exact prime_231769777
    · exact prime_9593963676285821579895400611891812054374771943664575363659273
  · decide +kernel

private theorem case_271_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 271 ∣ p - 1 → 4 * 271 ∣ q - 1 →
      p * q ∣ 2 ^ 271 - 2 ^ ((271 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(10474693, 1), (104167755499168696693743867494211841, 1), (3477396520339709531699943780276325113101, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_10474693
    · exact prime_104167755499168696693743867494211841
    · exact prime_3477396520339709531699943780276325113101
  · decide +kernel

private theorem case_271_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 271 ∣ p - 1 → 4 * 271 ∣ q - 1 →
      p * q ∣ 2 ^ 271 + 2 ^ ((271 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (97561, 1), (7778262174697629363453785911921127017017123583828869656300351035087381155797, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_5
    · exact prime_97561
    · exact prime_7778262174697629363453785911921127017017123583828869656300351035087381155797
  · decide +kernel

private theorem case_273_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 273 ∣ p - 1 → 4 * 273 ∣ q - 1 →
      p * q ∣ 2 ^ 273 - 2 ^ ((273 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 2), (53, 1), (113, 1), (157, 1), (313, 1), (1249, 1), (1429, 1), (4733, 1), (503413, 1), (467811806281, 1), (556338525912325157, 1), (275700717951546566946854497, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_53
    · exact prime_113
    · exact prime_157
    · exact prime_313
    · exact prime_1249
    · exact prime_1429
    · exact prime_4733
    · exact prime_503413
    · exact prime_467811806281
    · exact prime_556338525912325157
    · exact prime_275700717951546566946854497
  · decide +kernel

private theorem case_273_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 273 ∣ p - 1 → 4 * 273 ∣ q - 1 →
      p * q ∣ 2 ^ 273 + 2 ^ ((273 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (1093, 2), (1613, 1), (3121, 1), (14449, 1), (21841, 1), (1948129, 1), (8861085190774909, 1), (3194753987813988499397428643895659569, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_1093
    · exact prime_1613
    · exact prime_3121
    · exact prime_14449
    · exact prime_21841
    · exact prime_1948129
    · exact prime_8861085190774909
    · exact prime_3194753987813988499397428643895659569
  · decide +kernel

private theorem case_277_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 277 ∣ p - 1 → 4 * 277 ∣ q - 1 →
      p * q ∣ 2 ^ 277 - 2 ^ ((277 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (1109, 1), (987879984327104437, 1), (44330544153812472562387530302993597418712010163095512613990869, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_1109
    · exact prime_987879984327104437
    · exact prime_44330544153812472562387530302993597418712010163095512613990869
  · decide +kernel

private theorem case_277_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 277 ∣ p - 1 → 4 * 277 ∣ q - 1 →
      p * q ∣ 2 ^ 277 + 2 ^ ((277 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(232681, 1), (98002601, 1), (1093620377, 1), (4343215646437, 1), (365883785511434081, 1), (6127581899703807800001946665349, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_232681
    · exact prime_98002601
    · exact prime_1093620377
    · exact prime_4343215646437
    · exact prime_365883785511434081
    · exact prime_6127581899703807800001946665349
  · decide +kernel

private theorem case_283_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 283 ∣ p - 1 → 4 * 283 ∣ q - 1 →
      p * q ∣ 2 ^ 283 - 2 ^ ((283 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061
  · decide +kernel

private theorem case_283_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 283 ∣ p - 1 → 4 * 283 ∣ q - 1 →
      p * q ∣ 2 ^ 283 + 2 ^ ((283 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(15541351137805832567355695254588151253139260287603415802670284661840802443732044480513, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact prime_15541351137805832567355695254588151253139260287603415802670284661840802443732044480513
  · decide +kernel

private theorem case_291_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 291 ∣ p - 1 → 4 * 291 ∣ q - 1 →
      p * q ∣ 2 ^ 291 - 2 ^ ((291 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (3881, 1), (5821, 1), (580837, 1), (856752889, 1), (3555339061, 1), (394563864677, 1), (50455592168903227107903715726570129520096917, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_3881
    · exact prime_5821
    · exact prime_580837
    · exact prime_856752889
    · exact prime_3555339061
    · exact prime_394563864677
    · exact prime_50455592168903227107903715726570129520096917
  · decide +kernel

private theorem case_291_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 291 ∣ p - 1 → 4 * 291 ∣ q - 1 →
      p * q ∣ 2 ^ 291 + 2 ^ ((291 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (389, 1), (4657, 1), (4959325597, 1), (17637260034881, 1), (7570390327211773, 1), (69186562412120809, 1), (3687531861438052950582913, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_389
    · exact prime_4657
    · exact prime_4959325597
    · exact prime_17637260034881
    · exact prime_7570390327211773
    · exact prime_69186562412120809
    · exact prime_3687531861438052950582913
  · decide +kernel

private theorem case_301_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 301 ∣ p - 1 → 4 * 301 ∣ q - 1 →
      p * q ∣ 2 ^ 301 - 2 ^ ((301 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (1759217765581, 1), (15971330269144846039246876225999124906492824909441141855981389550399714935349, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_1759217765581
    · exact prime_15971330269144846039246876225999124906492824909441141855981389550399714935349
  · decide +kernel

private theorem case_301_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 301 ∣ p - 1 → 4 * 301 ∣ q - 1 →
      p * q ∣ 2 ^ 301 + 2 ^ ((301 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(113, 1), (173, 1), (4817, 1), (18061, 1), (101653, 1), (500177, 1), (2789669, 1), (5956189, 1), (236344687097, 1), (26007561155890556369, 1), (461291203265457936024109, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_113
    · exact prime_173
    · exact prime_4817
    · exact prime_18061
    · exact prime_101653
    · exact prime_500177
    · exact prime_2789669
    · exact prime_5956189
    · exact prime_236344687097
    · exact prime_26007561155890556369
    · exact prime_461291203265457936024109
  · decide +kernel

private theorem case_307_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 307 ∣ p - 1 → 4 * 307 ∣ q - 1 →
      p * q ∣ 2 ^ 307 - 2 ^ ((307 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (93329, 1), (1021697, 1), (546889939021685433057736691102762671948973556024580503929914710243151433970315133, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_93329
    · exact prime_1021697
    · exact prime_546889939021685433057736691102762671948973556024580503929914710243151433970315133
  · decide +kernel

private theorem case_307_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 307 ∣ p - 1 → 4 * 307 ∣ q - 1 →
      p * q ∣ 2 ^ 307 + 2 ^ ((307 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(1229, 1), (7369, 1), (254197, 1), (201846361, 1), (302756422009117, 1), (17803984478124349, 1), (104098941490565575247641178172348560863433, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_1229
    · exact prime_7369
    · exact prime_254197
    · exact prime_201846361
    · exact prime_302756422009117
    · exact prime_17803984478124349
    · exact prime_104098941490565575247641178172348560863433
  · decide +kernel

private theorem case_309_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 309 ∣ p - 1 → 4 * 309 ∣ q - 1 →
      p * q ∣ 2 ^ 309 - 2 ^ ((309 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (17325013, 1), (539455909, 1), (117070097457656623005977, 1), (4091102936121805539709429, 1), (46599659711047809652593889369, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_17325013
    · exact prime_539455909
    · exact prime_117070097457656623005977
    · exact prime_4091102936121805539709429
    · exact prime_46599659711047809652593889369
  · decide +kernel

private theorem case_309_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 309 ∣ p - 1 → 4 * 309 ∣ q - 1 →
      p * q ∣ 2 ^ 309 + 2 ^ ((309 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (1237, 1), (41201, 1), (520379897, 1), (473000157711296729, 1), (6395375588121100883440814657083560825282870457413014051377, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_1237
    · exact prime_41201
    · exact prime_520379897
    · exact prime_473000157711296729
    · exact prime_6395375588121100883440814657083560825282870457413014051377
  · decide +kernel

private theorem case_313_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 313 ∣ p - 1 → 4 * 313 ∣ q - 1 →
      p * q ∣ 2 ^ 313 - 2 ^ ((313 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(42569, 1), (681089, 1), (6386453, 1), (5959358935984527488648293, 1), (15122794963477958801767628736641696877820044716621489, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_42569
    · exact prime_681089
    · exact prime_6386453
    · exact prime_5959358935984527488648293
    · exact prime_15122794963477958801767628736641696877820044716621489
  · decide +kernel

private theorem case_313_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 313 ∣ p - 1 → 4 * 313 ∣ q - 1 →
      p * q ∣ 2 ^ 313 + 2 ^ ((313 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (1933526201, 1), (307168226569, 1), (338431049916629, 1), (16604357881937225238424512575661123150885173218001655977113, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_1933526201
    · exact prime_307168226569
    · exact prime_338431049916629
    · exact prime_16604357881937225238424512575661123150885173218001655977113
  · decide +kernel

private theorem case_327_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 327 ∣ p - 1 → 4 * 327 ∣ q - 1 →
      p * q ∣ 2 ^ 327 - 2 ^ ((327 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (5233, 1), (5669, 1), (9157, 1), (666184021, 1), (171857646012809566969, 1), (676225826717693246267753651425201502096185217869204605841, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_5233
    · exact prime_5669
    · exact prime_9157
    · exact prime_666184021
    · exact prime_171857646012809566969
    · exact prime_676225826717693246267753651425201502096185217869204605841
  · decide +kernel

private theorem case_327_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 327 ∣ p - 1 → 4 * 327 ∣ q - 1 →
      p * q ∣ 2 ^ 327 + 2 ^ ((327 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (2617, 1), (285433069, 1), (1193312900149, 1), (74323515777853, 1), (1746518852140345553, 1), (7273513281851561317, 1), (64972933175228881583749, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_2617
    · exact prime_285433069
    · exact prime_1193312900149
    · exact prime_74323515777853
    · exact prime_1746518852140345553
    · exact prime_7273513281851561317
    · exact prime_64972933175228881583749
  · decide +kernel

private theorem case_331_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 331 ∣ p - 1 → 4 * 331 ∣ q - 1 →
      p * q ∣ 2 ^ 331 - 2 ^ ((331 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (589181, 1), (1484943149750594078473339925841207618951167421144378836638232405672667978963835563038783794577, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_5
    · exact prime_589181
    · exact prime_1484943149750594078473339925841207618951167421144378836638232405672667978963835563038783794577
  · decide +kernel

private theorem case_331_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 331 ∣ p - 1 → 4 * 331 ∣ q - 1 →
      p * q ∣ 2 ^ 331 + 2 ^ ((331 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(432655397, 1), (51861618869, 1), (1780051652040095043377, 1), (109523613891960622128918772611717566734022062134617569680233, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_432655397
    · exact prime_51861618869
    · exact prime_1780051652040095043377
    · exact prime_109523613891960622128918772611717566734022062134617569680233
  · decide +kernel

private theorem case_337_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 337 ∣ p - 1 → 4 * 337 ∣ q - 1 →
      p * q ∣ 2 ^ 337 - 2 ^ ((337 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(683437, 1), (30499849, 1), (13431124120336562918666975517036239789950504948468214261420946773108132277940224495937597, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_683437
    · exact prime_30499849
    · exact prime_13431124120336562918666975517036239789950504948468214261420946773108132277940224495937597
  · decide +kernel

private theorem case_337_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 337 ∣ p - 1 → 4 * 337 ∣ q - 1 →
      p * q ∣ 2 ^ 337 + 2 ^ ((337 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (5393, 1), (32353, 1), (2549069, 1), (1567788427285810782881, 1), (80301657687590797172184505227259097921678080254248376642081905777, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_5393
    · exact prime_32353
    · exact prime_2549069
    · exact prime_1567788427285810782881
    · exact prime_80301657687590797172184505227259097921678080254248376642081905777
  · decide +kernel

private theorem case_343_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 343 ∣ p - 1 → 4 * 343 ∣ q - 1 →
      p * q ∣ 2 ^ 343 - 2 ^ ((343 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(113, 1), (1516061, 1), (14183737, 1), (4981857697937, 1), (2876642249172016326160696843982089, 1), (514547592795563165706564951879355960859701, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_113
    · exact prime_1516061
    · exact prime_14183737
    · exact prime_4981857697937
    · exact prime_2876642249172016326160696843982089
    · exact prime_514547592795563165706564951879355960859701
  · decide +kernel

private theorem case_343_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 343 ∣ p - 1 → 4 * 343 ∣ q - 1 →
      p * q ∣ 2 ^ 343 + 2 ^ ((343 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (197, 1), (1373, 1), (106301189, 1), (19707683773, 1), (218077088253547751118150364218766113473203559083882843634003476434461277737777, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_197
    · exact prime_1373
    · exact prime_106301189
    · exact prime_19707683773
    · exact prime_218077088253547751118150364218766113473203559083882843634003476434461277737777
  · decide +kernel

private theorem case_349_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 349 ∣ p - 1 → 4 * 349 ∣ q - 1 →
      p * q ∣ 2 ^ 349 - 2 ^ ((349 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (8377, 1), (763613, 1), (27547678215997, 1), (157661163902833, 1), (114835914561123841, 1), (71886806411385266818871175012413599350287882353789, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_8377
    · exact prime_763613
    · exact prime_27547678215997
    · exact prime_157661163902833
    · exact prime_114835914561123841
    · exact prime_71886806411385266818871175012413599350287882353789
  · decide +kernel

private theorem case_349_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 349 ∣ p - 1 → 4 * 349 ∣ q - 1 →
      p * q ∣ 2 ^ 349 + 2 ^ ((349 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(196342372356257, 1), (11632293942370469, 1), (502098685634155897289177493194939124676750877902497950209192655217041100557, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_196342372356257
    · exact prime_11632293942370469
    · exact prime_502098685634155897289177493194939124676750877902497950209192655217041100557
  · decide +kernel

private theorem case_361_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 361 ∣ p - 1 → 4 * 361 ∣ q - 1 →
      p * q ∣ 2 ^ 361 - 2 ^ ((361 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(47653, 1), (525313, 1), (5996189356733355044555777, 1), (45631782073509981025650312961, 1), (685768086213879870822884038313998613512717997, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_47653
    · exact prime_525313
    · exact prime_5996189356733355044555777
    · exact prime_45631782073509981025650312961
    · exact prime_685768086213879870822884038313998613512717997
  · decide +kernel

private theorem case_361_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 361 ∣ p - 1 → 4 * 361 ∣ q - 1 →
      p * q ∣ 2 ^ 361 + 2 ^ ((361 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (229, 1), (457, 1), (269801013130578289260026585367485151878717233637, 1), (33270794494862287942126749490038623066541566189518417901, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_229
    · exact prime_457
    · exact prime_269801013130578289260026585367485151878717233637
    · exact prime_33270794494862287942126749490038623066541566189518417901
  · decide +kernel

private theorem case_367_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 367 ∣ p - 1 → 4 * 367 ∣ q - 1 →
      p * q ∣ 2 ^ 367 - 2 ^ ((367 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(300613450595050653169853516389035139504087366260264943426013315702268533480936328328948524855350568033150042113, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact prime_300613450595050653169853516389035139504087366260264943426013315702268533480936328328948524855350568033150042113
  · decide +kernel

private theorem case_367_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 367 ∣ p - 1 → 4 * 367 ∣ q - 1 →
      p * q ∣ 2 ^ 367 + 2 ^ ((367 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (92525303484856757, 1), (649797275497185142198020714431930609106230118173961398445319861407130604696640495961300489657, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_5
    · exact prime_92525303484856757
    · exact prime_649797275497185142198020714431930609106230118173961398445319861407130604696640495961300489657
  · decide +kernel

private def badPrimes : List ℕ := [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359]

private theorem badPrimes_prop : ∀ r ∈ badPrimes, r.Prime ∧ r ≠ 3 ∧ r % 3 ≠ 1 := by
  intro r hr
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem valid_m_mem : ∀ m : Fin 368,
    247 < m.val → m.val % 2 = 1 → ¬ 9 ∣ m.val → (∀ r ∈ badPrimes, ¬ r ∣ m.val) →
    m.val ∈ [259, 271, 273, 277, 283, 291, 301, 307, 309, 313, 327, 331, 337, 343, 349, 361, 367] := by
  decide +kernel

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro m p q n _ hm_odd hm9 hmr3 hm247 hm_le hp hq hlt hmod8 h4p h4q hbranch
  have hnbad : ∀ r ∈ OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.badPrimes, ¬ r ∣ m := by
    intro r hr hrm
    obtain ⟨hrp, hr3, hrmod⟩ := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.badPrimes_prop r hr
    rcases hmr3 r hrp hrm with h | h
    · exact hr3 h
    · exact hrmod h
  have hmem := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.valid_m_mem ⟨m, by omega⟩ hm247 hm_odd hm9 hnbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_259_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_259_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_271_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_271_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_273_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_273_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_277_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_277_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_283_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_283_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_291_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_291_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_301_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_301_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_307_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_307_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_309_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_309_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_313_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_313_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_327_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_327_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_331_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_331_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_337_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_337_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_343_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_343_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_349_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_349_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_361_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_361_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_367_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1.case_367_M p q n hp hq hlt hmod8 h4p h4q hM
