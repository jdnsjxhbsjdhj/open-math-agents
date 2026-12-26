import OMAReductions.R_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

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
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_163 : Nat.Prime 163 := by norm_num
private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_191 : Nat.Prime 191 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_223 : Nat.Prime 223 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_233 : Nat.Prime 233 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_467 : Nat.Prime 467 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_509 : Nat.Prime 509 := by norm_num
private theorem prime_521 : Nat.Prime 521 := by norm_num
private theorem prime_547 : Nat.Prime 547 := by norm_num
private theorem prime_577 : Nat.Prime 577 := by norm_num
private theorem prime_601 : Nat.Prime 601 := by norm_num
private theorem prime_617 : Nat.Prime 617 := by norm_num
private theorem prime_631 : Nat.Prime 631 := by norm_num
private theorem prime_643 : Nat.Prime 643 := by norm_num
private theorem prime_647 : Nat.Prime 647 := by norm_num
private theorem prime_677 : Nat.Prime 677 := by norm_num
private theorem prime_709 : Nat.Prime 709 := by norm_num
private theorem prime_733 : Nat.Prime 733 := by norm_num
private theorem prime_743 : Nat.Prime 743 := by norm_num
private theorem prime_773 : Nat.Prime 773 := by norm_num
private theorem prime_797 : Nat.Prime 797 := by norm_num
private theorem prime_821 : Nat.Prime 821 := by norm_num
private theorem prime_877 : Nat.Prime 877 := by norm_num
private theorem prime_919 : Nat.Prime 919 := by norm_num
private theorem prime_1033 : Nat.Prime 1033 := by norm_num
private theorem prime_1049 : Nat.Prime 1049 := by norm_num
private theorem prime_1103 : Nat.Prime 1103 := by norm_num
private theorem prime_1153 : Nat.Prime 1153 := by norm_num
private theorem prime_1181 : Nat.Prime 1181 := by norm_num
private theorem prime_1321 : Nat.Prime 1321 := by norm_num
private theorem prime_1327 : Nat.Prime 1327 := by norm_num
private theorem prime_1361 : Nat.Prime 1361 := by norm_num
private theorem prime_1409 : Nat.Prime 1409 := by norm_num
private theorem prime_1423 : Nat.Prime 1423 := by norm_num
private theorem prime_1447 : Nat.Prime 1447 := by norm_num
private theorem prime_1459 : Nat.Prime 1459 := by norm_num
private theorem prime_1481 : Nat.Prime 1481 := by norm_num
private theorem prime_1487 : Nat.Prime 1487 := by norm_num
private theorem prime_1499 : Nat.Prime 1499 := by norm_num
private theorem prime_1613 : Nat.Prime 1613 := by norm_num
private theorem prime_1667 : Nat.Prime 1667 := by norm_num
private theorem prime_1709 : Nat.Prime 1709 := by norm_num
private theorem prime_1741 : Nat.Prime 1741 := by norm_num
private theorem prime_1831 : Nat.Prime 1831 := by norm_num
private theorem prime_1931 : Nat.Prime 1931 := by norm_num
private theorem prime_1993 : Nat.Prime 1993 := by norm_num
private theorem prime_2089 : Nat.Prime 2089 := by norm_num
private theorem prime_2113 : Nat.Prime 2113 := by norm_num
private theorem prime_2371 : Nat.Prime 2371 := by norm_num
private theorem prime_2393 : Nat.Prime 2393 := by norm_num
private theorem prime_2609 : Nat.Prime 2609 := by norm_num
private theorem prime_2621 : Nat.Prime 2621 := by norm_num
private theorem prime_2671 : Nat.Prime 2671 := by norm_num
private theorem prime_2677 : Nat.Prime 2677 := by norm_num
private theorem prime_2749 : Nat.Prime 2749 := by norm_num
private theorem prime_2801 : Nat.Prime 2801 := by norm_num
private theorem prime_2851 : Nat.Prime 2851 := by norm_num
private theorem prime_2857 : Nat.Prime 2857 := by norm_num
private theorem prime_3019 : Nat.Prime 3019 := by norm_num
private theorem prime_3089 : Nat.Prime 3089 := by norm_num
private theorem prime_3191 : Nat.Prime 3191 := by norm_num
private theorem prime_3217 : Nat.Prime 3217 := by norm_num
private theorem prime_3607 : Nat.Prime 3607 := by norm_num
private theorem prime_3761 : Nat.Prime 3761 := by norm_num
private theorem prime_3767 : Nat.Prime 3767 := by norm_num
private theorem prime_3797 : Nat.Prime 3797 := by norm_num
private theorem prime_3929 : Nat.Prime 3929 := by norm_num
private theorem prime_4079 : Nat.Prime 4079 := by norm_num
private theorem prime_4591 : Nat.Prime 4591 := by norm_num
private theorem prime_4909 : Nat.Prime 4909 := by norm_num
private theorem prime_4987 : Nat.Prime 4987 := by norm_num
private theorem prime_5119 : Nat.Prime 5119 := by norm_num
private theorem prime_5189 : Nat.Prime 5189 := by norm_num
private theorem prime_5443 : Nat.Prime 5443 := by norm_num
private theorem prime_5503 : Nat.Prime 5503 := by norm_num
private theorem prime_5581 : Nat.Prime 5581 := by norm_num
private theorem prime_6199 : Nat.Prime 6199 := by norm_num
private theorem prime_6421 : Nat.Prime 6421 := by norm_num
private theorem prime_7321 : Nat.Prime 7321 := by norm_num
private theorem prime_8191 : Nat.Prime 8191 := by norm_num
private theorem prime_8647 : Nat.Prime 8647 := by norm_num
private theorem prime_8681 : Nat.Prime 8681 := by norm_num
private theorem prime_9413 : Nat.Prime 9413 := by norm_num
private theorem prime_9929 : Nat.Prime 9929 := by norm_num
private theorem prime_10289 : Nat.Prime 10289 := by
  apply pocklington_prime 14 10289 3 1 [(2, 4), (643, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_643
  · decide +kernel
  · decide +kernel

private theorem prime_10453 : Nat.Prime 10453 := by
  apply pocklington_prime 14 10453 5 67 [(2, 2), (3, 1), (13, 1)]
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

private theorem prime_11597 : Nat.Prime 11597 := by
  apply pocklington_prime 14 11597 3 1 [(2, 2), (13, 1), (223, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_223
  · decide +kernel
  · decide +kernel

private theorem prime_12161 : Nat.Prime 12161 := by
  apply pocklington_prime 14 12161 3 19 [(2, 7), (5, 1)]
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

private theorem prime_12503 : Nat.Prime 12503 := by
  apply pocklington_prime 14 12503 5 47 [(2, 1), (7, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_12973 : Nat.Prime 12973 := by
  apply pocklington_prime 14 12973 14 47 [(2, 2), (3, 1), (23, 1)]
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

private theorem prime_13331 : Nat.Prime 13331 := by
  apply pocklington_prime 14 13331 2 43 [(2, 1), (5, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_15073 : Nat.Prime 15073 := by
  apply pocklington_prime 14 15073 5 1 [(2, 5), (3, 1), (157, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_157
  · decide +kernel
  · decide +kernel

private theorem prime_15667 : Nat.Prime 15667 := by
  apply pocklington_prime 14 15667 2 1 [(2, 1), (3, 1), (7, 1), (373, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_373
  · decide +kernel
  · decide +kernel

private theorem prime_15727 : Nat.Prime 15727 := by
  apply pocklington_prime 14 15727 3 1 [(2, 1), (3, 1), (2621, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2621
  · decide +kernel
  · decide +kernel

private theorem prime_15901 : Nat.Prime 15901 := by
  apply pocklington_prime 14 15901 10 53 [(2, 2), (3, 1), (5, 2)]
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

private theorem prime_16673 : Nat.Prime 16673 := by
  apply pocklington_prime 15 16673 3 1 [(2, 5), (521, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_521
  · decide +kernel
  · decide +kernel

private theorem prime_17041 : Nat.Prime 17041 := by
  apply pocklington_prime 15 17041 7 71 [(2, 4), (3, 1), (5, 1)]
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

private theorem prime_19319 : Nat.Prime 19319 := by
  apply pocklington_prime 15 19319 11 1 [(2, 1), (13, 1), (743, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_743
  · decide +kernel
  · decide +kernel

private theorem prime_21773 : Nat.Prime 21773 := by
  apply pocklington_prime 15 21773 2 1 [(2, 2), (5443, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_5443
  · decide +kernel
  · decide +kernel

private theorem prime_22279 : Nat.Prime 22279 := by
  apply pocklington_prime 15 22279 3 79 [(2, 1), (3, 1), (47, 1)]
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

private theorem prime_23689 : Nat.Prime 23689 := by
  apply pocklington_prime 15 23689 11 47 [(2, 3), (3, 2), (7, 1)]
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

private theorem prime_25601 : Nat.Prime 25601 := by
  apply pocklington_prime 15 25601 3 1 [(2, 10), (5, 2)]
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

private theorem prime_27647 : Nat.Prime 27647 := by
  apply pocklington_prime 15 27647 5 1 [(2, 1), (23, 1), (601, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_601
  · decide +kernel
  · decide +kernel

private theorem prime_30137 : Nat.Prime 30137 := by
  apply pocklington_prime 15 30137 3 1 [(2, 3), (3767, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_3767
  · decide +kernel
  · decide +kernel

private theorem prime_30553 : Nat.Prime 30553 := by
  apply pocklington_prime 15 30553 5 67 [(2, 3), (3, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_30707 : Nat.Prime 30707 := by
  apply pocklington_prime 15 30707 2 1 [(2, 1), (13, 1), (1181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_1181
  · decide +kernel
  · decide +kernel

private theorem prime_31249 : Nat.Prime 31249 := by
  apply pocklington_prime 15 31249 23 31 [(2, 4), (3, 2), (7, 1)]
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

private theorem prime_33347 : Nat.Prime 33347 := by
  apply pocklington_prime 16 33347 2 1 [(2, 1), (16673, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_16673
  · decide +kernel
  · decide +kernel

private theorem prime_33613 : Nat.Prime 33613 := by
  apply pocklington_prime 16 33613 5 1 [(2, 2), (3, 1), (2801, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2801
  · decide +kernel
  · decide +kernel

private theorem prime_37423 : Nat.Prime 37423 := by
  apply pocklington_prime 16 37423 6 11 [(2, 1), (3, 5), (7, 1)]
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

private theorem prime_37717 : Nat.Prime 37717 := by
  apply pocklington_prime 16 37717 5 1 [(2, 2), (3, 1), (7, 1), (449, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_449
  · decide +kernel
  · decide +kernel

private theorem prime_38639 : Nat.Prime 38639 := by
  apply pocklington_prime 16 38639 29 1 [(2, 1), (19319, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_19319
  · decide +kernel
  · decide +kernel

private theorem prime_49477 : Nat.Prime 49477 := by
  apply pocklington_prime 16 49477 11 31 [(2, 2), (3, 1), (7, 1), (19, 1)]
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

private theorem prime_50207 : Nat.Prime 50207 := by
  apply pocklington_prime 16 50207 5 1 [(2, 1), (13, 1), (1931, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_1931
  · decide +kernel
  · decide +kernel

private theorem prime_52543 : Nat.Prime 52543 := by
  apply pocklington_prime 16 52543 3 139 [(2, 1), (3, 3), (7, 1)]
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

private theorem prime_54163 : Nat.Prime 54163 := by
  apply pocklington_prime 16 54163 2 59 [(2, 1), (3, 3), (17, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_59797 : Nat.Prime 59797 := by
  apply pocklington_prime 16 59797 2 151 [(2, 2), (3, 2), (11, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_60293 : Nat.Prime 60293 := by
  apply pocklington_prime 16 60293 2 1 [(2, 2), (15073, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_15073
  · decide +kernel
  · decide +kernel

private theorem prime_61681 : Nat.Prime 61681 := by
  apply pocklington_prime 16 61681 29 1 [(2, 4), (3, 1), (5, 1), (257, 1)]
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

private theorem prime_62219 : Nat.Prime 62219 := by
  apply pocklington_prime 16 62219 2 1 [(2, 1), (13, 1), (2393, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_2393
  · decide +kernel
  · decide +kernel

private theorem prime_65831 : Nat.Prime 65831 := by
  apply pocklington_prime 17 65831 31 227 [(2, 1), (5, 1), (29, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_67763 : Nat.Prime 67763 := by
  apply pocklington_prime 17 67763 2 1 [(2, 1), (17, 1), (1993, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_1993
  · decide +kernel
  · decide +kernel

private theorem prime_77279 : Nat.Prime 77279 := by
  apply pocklington_prime 17 77279 11 1 [(2, 1), (38639, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_38639
  · decide +kernel
  · decide +kernel

private theorem prime_83761 : Nat.Prime 83761 := by
  apply pocklington_prime 17 83761 11 1 [(2, 4), (3, 1), (5, 1), (349, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_349
  · decide +kernel
  · decide +kernel

private theorem prime_94547 : Nat.Prime 94547 := by
  apply pocklington_prime 17 94547 2 1 [(2, 1), (41, 1), (1153, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_1153
  · decide +kernel
  · decide +kernel

private theorem prime_104729 : Nat.Prime 104729 := by
  apply pocklington_prime 17 104729 12 53 [(2, 3), (13, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_132661 : Nat.Prime 132661 := by
  apply pocklington_prime 18 132661 6 67 [(2, 2), (3, 2), (5, 1), (11, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_133379 : Nat.Prime 133379 := by
  apply pocklington_prime 18 133379 2 1 [(2, 1), (7, 2), (1361, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_1361
  · decide +kernel
  · decide +kernel

private theorem prime_135059 : Nat.Prime 135059 := by
  apply pocklington_prime 18 135059 2 1 [(2, 1), (7, 1), (11, 1), (877, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_877
  · decide +kernel
  · decide +kernel

private theorem prime_144709 : Nat.Prime 144709 := by
  apply pocklington_prime 18 144709 7 1 [(2, 2), (3, 1), (31, 1), (389, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_389
  · decide +kernel
  · decide +kernel

private theorem prime_148997 : Nat.Prime 148997 := by
  apply pocklington_prime 18 148997 3 1 [(2, 2), (193, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_193
  · decide +kernel
  · decide +kernel

private theorem prime_151681 : Nat.Prime 151681 := by
  apply pocklington_prime 18 151681 11 79 [(2, 7), (3, 1), (5, 1)]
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

private theorem prime_192961 : Nat.Prime 192961 := by
  apply pocklington_prime 18 192961 11 67 [(2, 6), (3, 2), (5, 1)]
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

private theorem prime_216653 : Nat.Prime 216653 := by
  apply pocklington_prime 18 216653 2 1 [(2, 2), (54163, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_54163
  · decide +kernel
  · decide +kernel

private theorem prime_230959 : Nat.Prime 230959 := by
  apply pocklington_prime 18 230959 14 47 [(2, 1), (3, 3), (7, 1), (13, 1)]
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

private theorem prime_374903 : Nat.Prime 374903 := by
  apply pocklington_prime 19 374903 7 1 [(2, 1), (11, 1), (17041, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_17041
  · decide +kernel
  · decide +kernel

private theorem prime_384773 : Nat.Prime 384773 := by
  apply pocklington_prime 19 384773 3 107 [(2, 2), (29, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_391679 : Nat.Prime 391679 := by
  apply pocklington_prime 19 391679 7 277 [(2, 1), (7, 1), (101, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_101
  · decide +kernel
  · decide +kernel

private theorem prime_425521 : Nat.Prime 425521 := by
  apply pocklington_prime 19 425521 7 197 [(2, 4), (3, 3), (5, 1)]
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

private theorem prime_515737 : Nat.Prime 515737 := by
  apply pocklington_prime 19 515737 5 29 [(2, 3), (3, 2), (13, 1), (19, 1)]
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

private theorem prime_517129 : Nat.Prime 517129 := by
  apply pocklington_prime 19 517129 11 1 [(2, 3), (3, 1), (29, 1), (743, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_743
  · decide +kernel
  · decide +kernel

private theorem prime_525313 : Nat.Prime 525313 := by
  apply pocklington_prime 20 525313 5 19 [(2, 10), (3, 3)]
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

private theorem prime_534301 : Nat.Prime 534301 := by
  apply pocklington_prime 20 534301 2 137 [(2, 2), (3, 1), (5, 2), (13, 1)]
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

private theorem prime_763649 : Nat.Prime 763649 := by
  apply pocklington_prime 20 763649 3 157 [(2, 8), (19, 1)]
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

private theorem prime_847657 : Nat.Prime 847657 := by
  apply pocklington_prime 20 847657 5 193 [(2, 3), (3, 2), (61, 1)]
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

private theorem prime_1013533 : Nat.Prime 1013533 := by
  apply pocklington_prime 20 1013533 5 89 [(2, 2), (3, 1), (13, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_1038803 : Nat.Prime 1038803 := by
  apply pocklington_prime 20 1038803 2 1 [(2, 1), (17, 1), (30553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_30553
  · decide +kernel
  · decide +kernel

private theorem prime_1178701 : Nat.Prime 1178701 := by
  apply pocklington_prime 21 1178701 10 1 [(2, 2), (3, 1), (5, 2), (3929, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_3929
  · decide +kernel
  · decide +kernel

private theorem prime_1316621 : Nat.Prime 1316621 := by
  apply pocklington_prime 21 1316621 3 1 [(2, 2), (5, 1), (65831, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_65831
  · decide +kernel
  · decide +kernel

private theorem prime_1323169 : Nat.Prime 1323169 := by
  apply pocklington_prime 21 1323169 29 179 [(2, 5), (3, 1), (7, 1), (11, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_1527299 : Nat.Prime 1527299 := by
  apply pocklington_prime 21 1527299 2 1 [(2, 1), (763649, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_763649
  · decide +kernel
  · decide +kernel

private theorem prime_1802897 : Nat.Prime 1802897 := by
  apply pocklington_prime 21 1802897 3 401 [(2, 4), (281, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_281
  · decide +kernel
  · decide +kernel

private theorem prime_1999651 : Nat.Prime 1999651 := by
  apply pocklington_prime 21 1999651 2 1 [(2, 1), (3, 1), (5, 2), (13331, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13331
  · decide +kernel
  · decide +kernel

private theorem prime_2072617 : Nat.Prime 2072617 := by
  apply pocklington_prime 21 2072617 5 73 [(2, 3), (3, 1), (7, 1), (13, 2)]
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

private theorem prime_2174593 : Nat.Prime 2174593 := by
  apply pocklington_prime 22 2174593 5 809 [(2, 7), (3, 1), (7, 1)]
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

private theorem prime_2226767 : Nat.Prime 2226767 := by
  apply pocklington_prime 22 2226767 5 1 [(2, 1), (47, 1), (23689, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_47
    · exact prime_23689
  · decide +kernel
  · decide +kernel

private theorem prime_2638949 : Nat.Prime 2638949 := by
  apply pocklington_prime 22 2638949 3 1 [(2, 2), (13, 1), (19, 1), (2671, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_19
    · exact prime_2671
  · decide +kernel
  · decide +kernel

private theorem prime_2640397 : Nat.Prime 2640397 := by
  apply pocklington_prime 22 2640397 13 241 [(2, 2), (3, 1), (11, 1), (83, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_83
  · decide +kernel
  · decide +kernel

private theorem prime_2768417 : Nat.Prime 2768417 := by
  apply pocklington_prime 22 2768417 3 727 [(2, 5), (7, 1), (17, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_3456749 : Nat.Prime 3456749 := by
  apply pocklington_prime 22 3456749 3 457 [(2, 2), (31, 1), (61, 1)]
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

private theorem prime_4258477 : Nat.Prime 4258477 := by
  apply pocklington_prime 23 4258477 13 1 [(2, 2), (3, 2), (29, 1), (4079, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_4079
  · decide +kernel
  · decide +kernel

private theorem prime_4314913 : Nat.Prime 4314913 := by
  apply pocklington_prime 23 4314913 5 1 [(2, 5), (3, 1), (7, 1), (6421, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_6421
  · decide +kernel
  · decide +kernel

private theorem prime_4981441 : Nat.Prime 4981441 := by
  apply pocklington_prime 23 4981441 7 1 [(2, 6), (3, 1), (5, 1), (5189, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5189
  · decide +kernel
  · decide +kernel

private theorem prime_5024717 : Nat.Prime 5024717 := by
  apply pocklington_prime 23 5024717 2 1 [(2, 2), (79, 1), (15901, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_79
    · exact prime_15901
  · decide +kernel
  · decide +kernel

private theorem prime_5080081 : Nat.Prime 5080081 := by
  apply pocklington_prime 23 5080081 7 347 [(2, 4), (3, 1), (5, 1), (61, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_61
  · decide +kernel
  · decide +kernel

private theorem prime_5523481 : Nat.Prime 5523481 := by
  apply pocklington_prime 23 5523481 7 229 [(2, 3), (3, 2), (5, 1), (67, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_6466853 : Nat.Prime 6466853 := by
  apply pocklington_prime 23 6466853 2 1 [(2, 2), (7, 1), (230959, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_230959
  · decide +kernel
  · decide +kernel

private theorem prime_6530333 : Nat.Prime 6530333 := by
  apply pocklington_prime 23 6530333 3 1 [(2, 2), (223, 1), (7321, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_223
    · exact prime_7321
  · decide +kernel
  · decide +kernel

private theorem prime_7221449 : Nat.Prime 7221449 := by
  apply pocklington_prime 23 7221449 3 1 [(2, 3), (13, 1), (23, 1), (3019, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_23
    · exact prime_3019
  · decide +kernel
  · decide +kernel

private theorem prime_9118819 : Nat.Prime 9118819 := by
  apply pocklington_prime 24 9118819 3 647 [(2, 1), (3, 5), (29, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_13360603 : Nat.Prime 13360603 := by
  apply pocklington_prime 24 13360603 5 1 [(2, 1), (3, 1), (2226767, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2226767
  · decide +kernel
  · decide +kernel

private theorem prime_14205823 : Nat.Prime 14205823 := by
  apply pocklington_prime 24 14205823 3 1 [(2, 1), (3, 1), (71, 1), (33347, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_71
    · exact prime_33347
  · decide +kernel
  · decide +kernel

private theorem prime_15152453 : Nat.Prime 15152453 := by
  apply pocklington_prime 24 15152453 11 197 [(2, 2), (7, 1), (41, 1), (67, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_41
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_15594629 : Nat.Prime 15594629 := by
  apply pocklington_prime 24 15594629 10 2311 [(2, 2), (7, 1), (241, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_241
  · decide +kernel
  · decide +kernel

private theorem prime_17033909 : Nat.Prime 17033909 := by
  apply pocklington_prime 25 17033909 2 1 [(2, 2), (4258477, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_4258477
  · decide +kernel
  · decide +kernel

private theorem prime_18379321 : Nat.Prime 18379321 := by
  apply pocklington_prime 25 18379321 23 1487 [(2, 3), (3, 1), (5, 1), (103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_103
  · decide +kernel
  · decide +kernel

private theorem prime_30299089 : Nat.Prime 30299089 := by
  apply pocklington_prime 25 30299089 13 1 [(2, 4), (3, 1), (73, 1), (8647, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_73
    · exact prime_8647
  · decide +kernel
  · decide +kernel

private theorem prime_33003629 : Nat.Prime 33003629 := by
  apply pocklington_prime 25 33003629 2 1 [(2, 2), (7, 1), (1178701, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_1178701
  · decide +kernel
  · decide +kernel

private theorem prime_36558773 : Nat.Prime 36558773 := by
  apply pocklington_prime 26 36558773 2 1 [(2, 2), (17, 1), (43, 1), (12503, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_43
    · exact prime_12503
  · decide +kernel
  · decide +kernel

private theorem prime_42875177 : Nat.Prime 42875177 := by
  apply pocklington_prime 26 42875177 3 1951 [(2, 3), (41, 1), (67, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_47442821 : Nat.Prime 47442821 := by
  apply pocklington_prime 26 47442821 2 1667 [(2, 2), (5, 1), (1423, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1423
  · decide +kernel
  · decide +kernel

private theorem prime_53430101 : Nat.Prime 53430101 := by
  apply pocklington_prime 26 53430101 2 1 [(2, 2), (5, 2), (534301, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_534301
  · decide +kernel
  · decide +kernel

private theorem prime_59043433 : Nat.Prime 59043433 := by
  apply pocklington_prime 26 59043433 10 1 [(2, 3), (3, 1), (7, 2), (50207, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_50207
  · decide +kernel
  · decide +kernel

private theorem prime_59898367 : Nat.Prime 59898367 := by
  apply pocklington_prime 26 59898367 3 1 [(2, 1), (3, 4), (11, 1), (33613, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_33613
  · decide +kernel
  · decide +kernel

private theorem prime_76416449 : Nat.Prime 76416449 := by
  apply pocklington_prime 27 76416449 3 251 [(2, 6), (67, 1), (71, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_67
    · exact prime_71
  · decide +kernel
  · decide +kernel

private theorem prime_86896987 : Nat.Prime 86896987 := by
  apply pocklington_prime 27 86896987 2 1 [(2, 1), (3, 1), (11, 1), (1316621, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_1316621
  · decide +kernel
  · decide +kernel

private theorem prime_95110361 : Nat.Prime 95110361 := by
  apply pocklington_prime 27 95110361 3 211 [(2, 3), (5, 1), (59, 1), (191, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_59
    · exact prime_191
  · decide +kernel
  · decide +kernel

private theorem prime_95768689 : Nat.Prime 95768689 := by
  apply pocklington_prime 27 95768689 31 389 [(2, 4), (3, 1), (23, 1), (223, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_223
  · decide +kernel
  · decide +kernel

private theorem prime_100497979 : Nat.Prime 100497979 := by
  apply pocklington_prime 27 100497979 2 1567 [(2, 1), (3, 2), (7, 1), (509, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_509
  · decide +kernel
  · decide +kernel

private theorem prime_152832899 : Nat.Prime 152832899 := by
  apply pocklington_prime 28 152832899 2 1 [(2, 1), (76416449, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_76416449
  · decide +kernel
  · decide +kernel

private theorem prime_173954993 : Nat.Prime 173954993 := by
  apply pocklington_prime 28 173954993 3 1 [(2, 4), (29, 1), (374903, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_374903
  · decide +kernel
  · decide +kernel

private theorem prime_180201997 : Nat.Prime 180201997 := by
  apply pocklington_prime 28 180201997 7 1097 [(2, 2), (3, 5), (13, 2)]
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

private theorem prime_214473433 : Nat.Prime 214473433 := by
  apply pocklington_prime 28 214473433 5 1 [(2, 3), (3, 1), (67, 1), (133379, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_67
    · exact prime_133379
  · decide +kernel
  · decide +kernel

private theorem prime_236173733 : Nat.Prime 236173733 := by
  apply pocklington_prime 28 236173733 2 1 [(2, 2), (59043433, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_59043433
  · decide +kernel
  · decide +kernel

private theorem prime_286709629 : Nat.Prime 286709629 := by
  apply pocklington_prime 29 286709629 6 1 [(2, 2), (3, 1), (23, 1), (1038803, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_1038803
  · decide +kernel
  · decide +kernel

private theorem prime_347587949 : Nat.Prime 347587949 := by
  apply pocklington_prime 29 347587949 2 1 [(2, 2), (86896987, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_86896987
  · decide +kernel
  · decide +kernel

private theorem prime_414938191 : Nat.Prime 414938191 := by
  apply pocklington_prime 29 414938191 6 9227 [(2, 1), (3, 1), (5, 1), (1499, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1499
  · decide +kernel
  · decide +kernel

private theorem prime_428483201 : Nat.Prime 428483201 := by
  apply pocklington_prime 29 428483201 3 457 [(2, 7), (5, 2), (293, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_293
  · decide +kernel
  · decide +kernel

private theorem prime_602633653 : Nat.Prime 602633653 := by
  apply pocklington_prime 30 602633653 11 5927 [(2, 2), (3, 1), (37, 1), (229, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_229
  · decide +kernel
  · decide +kernel

private theorem prime_743638477 : Nat.Prime 743638477 := by
  apply pocklington_prime 30 743638477 2 3307 [(2, 2), (3, 1), (7, 1), (2677, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_2677
  · decide +kernel
  · decide +kernel

private theorem prime_1043729959 : Nat.Prime 1043729959 := by
  apply pocklington_prime 30 1043729959 3 1 [(2, 1), (3, 1), (173954993, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_173954993
  · decide +kernel
  · decide +kernel

private theorem prime_1068602021 : Nat.Prime 1068602021 := by
  apply pocklington_prime 30 1068602021 2 1 [(2, 2), (5, 1), (53430101, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_53430101
  · decide +kernel
  · decide +kernel

private theorem prime_1093308299 : Nat.Prime 1093308299 := by
  apply pocklington_prime 31 1093308299 2 5399 [(2, 1), (19, 1), (73, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_1222663193 : Nat.Prime 1222663193 := by
  apply pocklington_prime 31 1222663193 3 1 [(2, 3), (152832899, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_152832899
  · decide +kernel
  · decide +kernel

private theorem prime_1470213697 : Nat.Prime 1470213697 := by
  apply pocklington_prime 31 1470213697 10 563 [(2, 6), (3, 1), (7, 1), (29, 1), (67, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_29
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_2559066073 : Nat.Prime 2559066073 := by
  apply pocklington_prime 32 2559066073 15 1 [(2, 3), (3, 1), (19, 1), (67, 1), (83761, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_67
    · exact prime_83761
  · decide +kernel
  · decide +kernel

private theorem prime_2755324883 : Nat.Prime 2755324883 := by
  apply pocklington_prime 32 2755324883 2 1 [(2, 1), (23, 1), (59898367, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_59898367
  · decide +kernel
  · decide +kernel

private theorem prime_5074623361 : Nat.Prime 5074623361 := by
  apply pocklington_prime 33 5074623361 7 521 [(2, 7), (3, 2), (5, 1), (19, 1), (89, 1)]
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
    · exact prime_89
  · decide +kernel
  · decide +kernel

private theorem prime_5272041487 : Nat.Prime 5272041487 := by
  apply pocklington_prime 33 5272041487 6 1 [(2, 1), (3, 1), (29, 1), (30299089, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_30299089
  · decide +kernel
  · decide +kernel

private theorem prime_6012271351 : Nat.Prime 6012271351 := by
  apply pocklington_prime 33 6012271351 6 1 [(2, 1), (3, 2), (5, 2), (13360603, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13360603
  · decide +kernel
  · decide +kernel

private theorem prime_15569577209 : Nat.Prime 15569577209 := by
  apply pocklington_prime 34 15569577209 3 1 [(2, 3), (19, 1), (37, 1), (2768417, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_37
    · exact prime_2768417
  · decide +kernel
  · decide +kernel

private theorem prime_33074236421 : Nat.Prime 33074236421 := by
  apply pocklington_prime 35 33074236421 10 1 [(2, 2), (5, 1), (229, 1), (7221449, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_229
    · exact prime_7221449
  · decide +kernel
  · decide +kernel

private theorem prime_33863411093 : Nat.Prime 33863411093 := by
  apply pocklington_prime 35 33863411093 2 1 [(2, 2), (7, 1), (71, 1), (17033909, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_71
    · exact prime_17033909
  · decide +kernel
  · decide +kernel

private theorem prime_40824702271 : Nat.Prime 40824702271 := by
  apply pocklington_prime 36 40824702271 3 1 [(2, 1), (3, 5), (5, 1), (11, 1), (1527299, 1)]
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
    · exact prime_1527299
  · decide +kernel
  · decide +kernel

private theorem prime_43558990771 : Nat.Prime 43558990771 := by
  apply pocklington_prime 36 43558990771 15 1 [(2, 1), (3, 1), (5, 1), (79, 1), (18379321, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_79
    · exact prime_18379321
  · decide +kernel
  · decide +kernel

private theorem prime_71848008781 : Nat.Prime 71848008781 := by
  apply pocklington_prime 37 71848008781 6 617 [(2, 2), (3, 1), (5, 1), (67, 1), (83, 1), (349, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_67
    · exact prime_83
    · exact prime_349
  · decide +kernel
  · decide +kernel

private theorem prime_84948746297 : Nat.Prime 84948746297 := by
  apply pocklington_prime 37 84948746297 3 19961 [(2, 3), (23, 1), (101, 1), (229, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_101
    · exact prime_229
  · decide +kernel
  · decide +kernel

private theorem prime_175132692529 : Nat.Prime 175132692529 := by
  apply pocklington_prime 38 175132692529 26 94379 [(2, 4), (3, 1), (67, 1), (577, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_67
    · exact prime_577
  · decide +kernel
  · decide +kernel

private theorem prime_230972582749 : Nat.Prime 230972582749 := by
  apply pocklington_prime 38 230972582749 6 75731 [(2, 2), (3, 1), (41, 1), (6199, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_6199
  · decide +kernel
  · decide +kernel

private theorem prime_283880827067 : Nat.Prime 283880827067 := by
  apply pocklington_prime 39 283880827067 2 1 [(2, 1), (601, 1), (236173733, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_601
    · exact prime_236173733
  · decide +kernel
  · decide +kernel

private theorem prime_364204675897 : Nat.Prime 364204675897 := by
  apply pocklington_prime 39 364204675897 5 1 [(2, 3), (3, 1), (151, 1), (100497979, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_151
    · exact prime_100497979
  · decide +kernel
  · decide +kernel

private theorem prime_368140581013 : Nat.Prime 368140581013 := by
  apply pocklington_prime 39 368140581013 6 38767 [(2, 2), (3, 1), (61, 1), (12973, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_61
    · exact prime_12973
  · decide +kernel
  · decide +kernel

private theorem prime_371335727233 : Nat.Prime 371335727233 := by
  apply pocklington_prime 39 371335727233 5 911 [(2, 7), (3, 2), (37, 1), (73, 1), (131, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_73
    · exact prime_131
  · decide +kernel
  · decide +kernel

private theorem prime_391960891339 : Nat.Prime 391960891339 := by
  apply pocklington_prime 39 391960891339 2 1 [(2, 1), (3, 1), (43, 1), (733, 1), (2072617, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_733
    · exact prime_2072617
  · decide +kernel
  · decide +kernel

private theorem prime_534461301013 : Nat.Prime 534461301013 := by
  apply pocklington_prime 39 534461301013 2 1 [(2, 2), (3, 1), (52543, 1), (847657, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_52543
    · exact prime_847657
  · decide +kernel
  · decide +kernel

private theorem prime_667055378149 : Nat.Prime 667055378149 := by
  apply pocklington_prime 40 667055378149 6 3461 [(2, 2), (3, 1), (61, 1), (251, 1), (1049, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_61
    · exact prime_251
    · exact prime_1049
  · decide +kernel
  · decide +kernel

private theorem prime_704710824913 : Nat.Prime 704710824913 := by
  apply pocklington_prime 40 704710824913 5 8629 [(2, 4), (3, 2), (17, 1), (73, 1), (457, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_73
    · exact prime_457
  · decide +kernel
  · decide +kernel

private theorem prime_1259036730797 : Nat.Prime 1259036730797 := by
  apply pocklington_prime 41 1259036730797 3 52757 [(2, 2), (13, 2), (43, 1), (821, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_43
    · exact prime_821
  · decide +kernel
  · decide +kernel

private theorem prime_2321986099021 : Nat.Prime 2321986099021 := by
  apply pocklington_prime 42 2321986099021 10 9679 [(2, 2), (3, 1), (5, 1), (7, 1), (179, 1), (3191, 1)]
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
    · exact prime_179
    · exact prime_3191
  · decide +kernel
  · decide +kernel

private theorem prime_4019204573921 : Nat.Prime 4019204573921 := by
  apply pocklington_prime 42 4019204573921 3 185993 [(2, 5), (5, 1), (135059, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_135059
  · decide +kernel
  · decide +kernel

private theorem prime_4209508589941 : Nat.Prime 4209508589941 := by
  apply pocklington_prime 42 4209508589941 10 34913 [(2, 2), (3, 2), (5, 1), (61, 1), (79, 1), (139, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_61
    · exact prime_79
    · exact prime_139
  · decide +kernel
  · decide +kernel

private theorem prime_6211454306149 : Nat.Prime 6211454306149 := by
  apply pocklington_prime 43 6211454306149 6 33521 [(2, 2), (3, 2), (7, 1), (13, 2), (19, 1), (229, 1)]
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
    · exact prime_19
    · exact prime_229
  · decide +kernel
  · decide +kernel

private theorem prime_6467232316973 : Nat.Prime 6467232316973 := by
  apply pocklington_prime 43 6467232316973 2 1 [(2, 2), (7, 1), (230972582749, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_230972582749
  · decide +kernel
  · decide +kernel

private theorem prime_9739278030221 : Nat.Prime 9739278030221 := by
  apply pocklington_prime 44 9739278030221 3 10607 [(2, 2), (5, 1), (17, 2), (67, 1), (2371, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_67
    · exact prime_2371
  · decide +kernel
  · decide +kernel

private theorem prime_10358269974023 : Nat.Prime 10358269974023 := by
  apply pocklington_prime 44 10358269974023 5 598501 [(2, 1), (313, 1), (27647, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_313
    · exact prime_27647
  · decide +kernel
  · decide +kernel

private theorem prime_12836737570021 : Nat.Prime 12836737570021 := by
  apply pocklington_prime 44 12836737570021 6 575251 [(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (61, 1), (67, 1)]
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
    · exact prime_13
    · exact prime_61
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_18455044087121 : Nat.Prime 18455044087121 := by
  apply pocklington_prime 45 18455044087121 3 1 [(2, 4), (5, 1), (211, 1), (1093308299, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_211
    · exact prime_1093308299
  · decide +kernel
  · decide +kernel

private theorem prime_23219860990211 : Nat.Prime 23219860990211 := by
  apply pocklington_prime 45 23219860990211 2 1 [(2, 1), (5, 1), (2321986099021, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_2321986099021
  · decide +kernel
  · decide +kernel

private theorem prime_28739737348957 : Nat.Prime 28739737348957 := by
  apply pocklington_prime 45 28739737348957 5 1 [(2, 2), (3, 3), (181, 1), (1470213697, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_181
    · exact prime_1470213697
  · decide +kernel
  · decide +kernel

private theorem prime_29179202164993 : Nat.Prime 29179202164993 := by
  apply pocklington_prime 45 29179202164993 5 101501 [(2, 8), (3, 3), (11, 1), (19, 1), (199, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_19
    · exact prime_199
  · decide +kernel
  · decide +kernel

private theorem prime_35510974636607 : Nat.Prime 35510974636607 := by
  apply pocklington_prime 46 35510974636607 5 1909463 [(2, 1), (7, 2), (109, 1), (1741, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_109
    · exact prime_1741
  · decide +kernel
  · decide +kernel

private theorem prime_41477353684777 : Nat.Prime 41477353684777 := by
  apply pocklington_prime 46 41477353684777 7 1 [(2, 3), (3, 2), (37, 1), (15569577209, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_15569577209
  · decide +kernel
  · decide +kernel

private theorem prime_44090161243087 : Nat.Prime 44090161243087 := by
  apply pocklington_prime 46 44090161243087 3 1 [(2, 1), (3, 1), (7, 1), (31, 1), (33863411093, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_31
    · exact prime_33863411093
  · decide +kernel
  · decide +kernel

private theorem prime_68726411321627 : Nat.Prime 68726411321627 := by
  apply pocklington_prime 46 68726411321627 2 1556671 [(2, 1), (1409, 1), (15667, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_1409
    · exact prime_15667
  · decide +kernel
  · decide +kernel

private theorem prime_76119208744309 : Nat.Prime 76119208744309 := by
  apply pocklington_prime 47 76119208744309 6 97171 [(2, 2), (3, 1), (59, 1), (241, 1), (4591, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_59
    · exact prime_241
    · exact prime_4591
  · decide +kernel
  · decide +kernel

private theorem prime_76554648784441 : Nat.Prime 76554648784441 := by
  apply pocklington_prime 47 76554648784441 23 1 [(2, 3), (3, 2), (5, 1), (199, 1), (1068602021, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_199
    · exact prime_1068602021
  · decide +kernel
  · decide +kernel

private theorem prime_165909414739109 : Nat.Prime 165909414739109 := by
  apply pocklington_prime 48 165909414739109 2 1 [(2, 2), (41477353684777, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_41477353684777
  · decide +kernel
  · decide +kernel

private theorem prime_178925762979037 : Nat.Prime 178925762979037 := by
  apply pocklington_prime 48 178925762979037 6 1 [(2, 2), (3, 2), (79, 1), (181, 1), (347587949, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_79
    · exact prime_181
    · exact prime_347587949
  · decide +kernel
  · decide +kernel

private theorem prime_312753553735781 : Nat.Prime 312753553735781 := by
  apply pocklington_prime 49 312753553735781 2 1 [(2, 2), (5, 1), (359, 1), (43558990771, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_359
    · exact prime_43558990771
  · decide +kernel
  · decide +kernel

private theorem prime_531455155350809 : Nat.Prime 531455155350809 := by
  apply pocklington_prime 49 531455155350809 3 1 [(2, 3), (13, 1), (19, 1), (53, 1), (5074623361, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_19
    · exact prime_53
    · exact prime_5074623361
  · decide +kernel
  · decide +kernel

private theorem prime_615946323850313 : Nat.Prime 615946323850313 := by
  apply pocklington_prime 50 615946323850313 3 1 [(2, 3), (7, 1), (13, 2), (227, 1), (286709629, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_227
    · exact prime_286709629
  · decide +kernel
  · decide +kernel

private theorem prime_649301712182209 : Nat.Prime 649301712182209 := by
  apply pocklington_prime 50 649301712182209 13 109097 [(2, 6), (3, 4), (73, 1), (15727, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_73
    · exact prime_15727
  · decide +kernel
  · decide +kernel

private theorem prime_797060382154241 : Nat.Prime 797060382154241 := by
  apply pocklington_prime 50 797060382154241 3 1 [(2, 9), (5, 1), (113, 1), (2755324883, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_113
    · exact prime_2755324883
  · decide +kernel
  · decide +kernel

private theorem prime_2386147065182149 : Nat.Prime 2386147065182149 := by
  apply pocklington_prime 52 2386147065182149 2 1 [(2, 2), (3, 1), (37717, 1), (5272041487, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37717
    · exact prime_5272041487
  · decide +kernel
  · decide +kernel

private theorem prime_3830538323149121 : Nat.Prime 3830538323149121 := by
  apply pocklington_prime 52 3830538323149121 7 1 [(2, 6), (5, 1), (11, 1), (181, 1), (6012271351, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_181
    · exact prime_6012271351
  · decide +kernel
  · decide +kernel

private theorem prime_9936414793317413 : Nat.Prime 9936414793317413 := by
  apply pocklington_prime 54 9936414793317413 2 1046659 [(2, 2), (31, 1), (241, 1), (491, 1), (647, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_241
    · exact prime_491
    · exact prime_647
  · decide +kernel
  · decide +kernel

private theorem prime_19125556519918081 : Nat.Prime 19125556519918081 := by
  apply pocklington_prime 55 19125556519918081 11 1 [(2, 9), (3, 1), (5, 1), (61, 1), (40824702271, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_61
    · exact prime_40824702271
  · decide +kernel
  · decide +kernel

private theorem prime_25405167164356129 : Nat.Prime 25405167164356129 := by
  apply pocklington_prime 55 25405167164356129 7 88873 [(2, 5), (3, 1), (379, 1), (2089, 1), (3761, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_379
    · exact prime_2089
    · exact prime_3761
  · decide +kernel
  · decide +kernel

private theorem prime_43702375879584619 : Nat.Prime 43702375879584619 := by
  apply pocklington_prime 56 43702375879584619 2 1 [(2, 1), (3, 1), (7, 1), (2857, 1), (364204675897, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_2857
    · exact prime_364204675897
  · decide +kernel
  · decide +kernel

private theorem prime_52016435676012089 : Nat.Prime 52016435676012089 := by
  apply pocklington_prime 56 52016435676012089 3 39708497 [(2, 3), (17, 1), (47, 1), (223, 1), (919, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_47
    · exact prime_223
    · exact prime_919
  · decide +kernel
  · decide +kernel

private theorem prime_65908223878652851 : Nat.Prime 65908223878652851 := by
  apply pocklington_prime 56 65908223878652851 11 1 [(2, 1), (3, 1), (5, 2), (19, 1), (59, 1), (391960891339, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_59
    · exact prime_391960891339
  · decide +kernel
  · decide +kernel

private theorem prime_70875941522114957 : Nat.Prime 70875941522114957 := by
  apply pocklington_prime 56 70875941522114957 2 1 [(2, 2), (37, 1), (391679, 1), (1222663193, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_391679
    · exact prime_1222663193
  · decide +kernel
  · decide +kernel

private theorem prime_115978843163158463 : Nat.Prime 115978843163158463 := by
  apply pocklington_prime 57 115978843163158463 5 1 [(2, 1), (23, 1), (71, 1), (35510974636607, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_71
    · exact prime_35510974636607
  · decide +kernel
  · decide +kernel

private theorem prime_190635058729632311 : Nat.Prime 190635058729632311 := by
  apply pocklington_prime 58 190635058729632311 7 1 [(2, 1), (5, 1), (821, 1), (23219860990211, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_821
    · exact prime_23219860990211
  · decide +kernel
  · decide +kernel

private theorem prime_395449343271917107 : Nat.Prime 395449343271917107 := by
  apply pocklington_prime 59 395449343271917107 3 1 [(2, 1), (3, 1), (65908223878652851, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_65908223878652851
  · decide +kernel
  · decide +kernel

private theorem prime_1958784140729258329 : Nat.Prime 1958784140729258329 := by
  apply pocklington_prime 61 1958784140729258329 13 4993837 [(2, 3), (3, 1), (17, 1), (223, 1), (419, 1), (10289, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_223
    · exact prime_419
    · exact prime_10289
  · decide +kernel
  · decide +kernel

private theorem prime_6912010464887165201 : Nat.Prime 6912010464887165201 := by
  apply pocklington_prime 63 6912010464887165201 13 2458949 [(2, 4), (5, 2), (17, 1), (31, 1), (223, 1), (59797, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_31
    · exact prime_223
    · exact prime_59797
  · decide +kernel
  · decide +kernel

private theorem prime_14402030644704405877 : Nat.Prime 14402030644704405877 := by
  apply pocklington_prime 64 14402030644704405877 6 3007481 [(2, 2), (3, 1), (17, 1), (29, 3), (193, 1), (4987, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_29
    · exact prime_193
    · exact prime_4987
  · decide +kernel
  · decide +kernel

private theorem prime_18890331057055511701 : Nat.Prime 18890331057055511701 := by
  apply pocklington_prime 65 18890331057055511701 10 1 [(2, 2), (3, 1), (5, 2), (79, 1), (797060382154241, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_79
    · exact prime_797060382154241
  · decide +kernel
  · decide +kernel

private theorem prime_95016376135553173181 : Nat.Prime 95016376135553173181 := by
  apply pocklington_prime 67 95016376135553173181 3 1 [(2, 2), (5, 1), (11, 1), (181, 1), (2386147065182149, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_181
    · exact prime_2386147065182149
  · decide +kernel
  · decide +kernel

private theorem prime_381364611866507317969 : Nat.Prime 381364611866507317969 := by
  apply pocklington_prime 69 381364611866507317969 11 916978591 [(2, 4), (3, 2), (79, 1), (36558773, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_79
    · exact prime_36558773
  · decide +kernel
  · decide +kernel

private theorem prime_635283689603233836449 : Nat.Prime 635283689603233836449 := by
  apply pocklington_prime 70 635283689603233836449 3 13074403 [(2, 5), (173, 1), (193, 1), (1481, 1), (30707, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_173
    · exact prime_193
    · exact prime_1481
    · exact prime_30707
  · decide +kernel
  · decide +kernel

private theorem prime_9444732965601851473921 : Nat.Prime 9444732965601851473921 := by
  apply pocklington_prime 73 9444732965601851473921 23 109 [(2, 37), (3, 3), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_37
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_17301770188172462876071 : Nat.Prime 17301770188172462876071 := by
  apply pocklington_prime 74 17301770188172462876071 3 70504160627 [(2, 1), (3, 1), (5, 1), (11, 1), (743638477, 1)]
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
    · exact prime_743638477
  · decide +kernel
  · decide +kernel

private theorem prime_20547011704566598999373 : Nat.Prime 20547011704566598999373 := by
  apply pocklington_prime 75 20547011704566598999373 2 28706033 [(2, 2), (163, 1), (77279, 1), (14205823, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_163
    · exact prime_77279
    · exact prime_14205823
  · decide +kernel
  · decide +kernel

private theorem prime_44185520789894155033573 : Nat.Prime 44185520789894155033573 := by
  apply pocklington_prime 76 44185520789894155033573 5 198593 [(2, 2), (3, 1), (7, 2), (229, 1), (467, 1), (37423, 1), (94547, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_229
    · exact prime_467
    · exact prime_37423
    · exact prime_94547
  · decide +kernel
  · decide +kernel

private theorem prime_80054765051966899141081 : Nat.Prime 80054765051966899141081 := by
  apply pocklington_prime 77 80054765051966899141081 11 1 [(2, 3), (3, 1), (5, 1), (7, 1), (241, 1), (395449343271917107, 1)]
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
    · exact prime_241
    · exact prime_395449343271917107
  · decide +kernel
  · decide +kernel

private theorem prime_142406868765525436670617 : Nat.Prime 142406868765525436670617 := by
  apply pocklington_prime 77 142406868765525436670617 5 1 [(2, 3), (3, 3), (67, 1), (73, 1), (431, 1), (312753553735781, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_67
    · exact prime_73
    · exact prime_431
    · exact prime_312753553735781
  · decide +kernel
  · decide +kernel

private theorem prime_205029756450041352518809 : Nat.Prime 205029756450041352518809 := by
  apply pocklington_prime 78 205029756450041352518809 33 158764691 [(2, 3), (3, 3), (7, 1), (53, 1), (349, 1), (3797, 1), (12161, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_53
    · exact prime_349
    · exact prime_3797
    · exact prime_12161
  · decide +kernel
  · decide +kernel

private theorem prime_414194958733796530899181 : Nat.Prime 414194958733796530899181 := by
  apply pocklington_prime 79 414194958733796530899181 7 9345738209 [(2, 2), (3, 1), (5, 1), (11, 1), (13, 1), (61, 1), (199, 1), (425521, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_61
    · exact prime_199
    · exact prime_425521
  · decide +kernel
  · decide +kernel

private theorem prime_604462909806215075725313 : Nat.Prime 604462909806215075725313 := by
  apply pocklington_prime 79 604462909806215075725313 3 121369 [(2, 40), (7, 1), (79, 1), (8191, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_79
    · exact prime_8191
  · decide +kernel
  · decide +kernel

private theorem prime_776729668507005203702993 : Nat.Prime 776729668507005203702993 := by
  apply pocklington_prime 80 776729668507005203702993 3 1 [(2, 4), (7, 1), (31, 1), (5119, 1), (43702375879584619, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_31
    · exact prime_5119
    · exact prime_43702375879584619
  · decide +kernel
  · decide +kernel

private theorem prime_2050297564500413525188091 : Nat.Prime 2050297564500413525188091 := by
  apply pocklington_prime 81 2050297564500413525188091 7 1 [(2, 1), (5, 1), (205029756450041352518809, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_205029756450041352518809
  · decide +kernel
  · decide +kernel

private theorem prime_4863770008586469148804717 : Nat.Prime 4863770008586469148804717 := by
  apply pocklington_prime 83 4863770008586469148804717 2 1 [(2, 2), (3, 1), (1321, 1), (47442821, 1), (6467232316973, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1321
    · exact prime_47442821
    · exact prime_6467232316973
  · decide +kernel
  · decide +kernel

private theorem prime_65609522064013232806018913 : Nat.Prime 65609522064013232806018913 := by
  apply pocklington_prime 86 65609522064013232806018913 3 1 [(2, 5), (2050297564500413525188091, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_2050297564500413525188091
  · decide +kernel
  · decide +kernel

private theorem prime_139335546032913681584758997 : Nat.Prime 139335546032913681584758997 := by
  apply pocklington_prime 87 139335546032913681584758997 12 1 [(2, 2), (7, 1), (17, 1), (31, 1), (47, 1), (97, 1), (30137, 1), (68726411321627, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_17
    · exact prime_31
    · exact prime_47
    · exact prime_97
    · exact prime_30137
    · exact prime_68726411321627
  · decide +kernel
  · decide +kernel

private theorem prime_408946876729703992293841657 : Nat.Prime 408946876729703992293841657 := by
  apply pocklington_prime 89 408946876729703992293841657 5 1 [(2, 3), (3, 2), (11, 2), (13, 2), (31, 1), (47, 1), (190635058729632311, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_13
    · exact prime_31
    · exact prime_47
    · exact prime_190635058729632311
  · decide +kernel
  · decide +kernel

private theorem prime_979593335915791354913977669 : Nat.Prime 979593335915791354913977669 := by
  apply pocklington_prime 90 979593335915791354913977669 6 1 [(2, 2), (3, 2), (7, 1), (11, 1), (229, 1), (21773, 1), (70875941522114957, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_229
    · exact prime_21773
    · exact prime_70875941522114957
  · decide +kernel
  · decide +kernel

private theorem prime_1487840558911519281039078769 : Nat.Prime 1487840558911519281039078769 := by
  apply pocklington_prime 91 1487840558911519281039078769 11 1 [(2, 4), (3, 3), (13, 1), (79, 1), (547, 1), (617, 1), (9936414793317413, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_79
    · exact prime_547
    · exact prime_617
    · exact prime_9936414793317413
  · decide +kernel
  · decide +kernel

private theorem prime_4008113074446158342799508343 : Nat.Prime 4008113074446158342799508343 := by
  apply pocklington_prime 92 4008113074446158342799508343 5 1 [(2, 1), (31, 1), (33003629, 1), (1958784140729258329, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_33003629
    · exact prime_1958784140729258329
  · decide +kernel
  · decide +kernel

private theorem prime_215656329382891550920192462661 : Nat.Prime 215656329382891550920192462661 := by
  apply pocklington_prime 98 215656329382891550920192462661 3 1 [(2, 2), (5, 1), (13, 2), (797, 1), (80054765051966899141081, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_797
    · exact prime_80054765051966899141081
  · decide +kernel
  · decide +kernel

private theorem prime_378791300027089635677652285973 : Nat.Prime 378791300027089635677652285973 := by
  apply pocklington_prime 99 378791300027089635677652285973 6 2541202380077 [(2, 2), (3, 3), (47, 1), (107, 1), (193, 1), (283, 1), (5024717, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_47
    · exact prime_107
    · exact prime_193
    · exact prime_283
    · exact prime_5024717
  · decide +kernel
  · decide +kernel

private theorem prime_3387313230643507469385836187821 : Nat.Prime 3387313230643507469385836187821 := by
  apply pocklington_prime 102 3387313230643507469385836187821 3 1 [(2, 2), (5, 1), (29, 1), (227, 1), (1487, 1), (17301770188172462876071, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_29
    · exact prime_227
    · exact prime_1487
    · exact prime_17301770188172462876071
  · decide +kernel
  · decide +kernel

private theorem prime_15704900959651293774270521395753 : Nat.Prime 15704900959651293774270521395753 := by
  apply pocklington_prime 104 15704900959651293774270521395753 7 1 [(2, 3), (3, 1), (23, 1), (67, 1), (1831, 1), (1999651, 1), (115978843163158463, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_67
    · exact prime_1831
    · exact prime_1999651
    · exact prime_115978843163158463
  · decide +kernel
  · decide +kernel

private theorem prime_18478609113710122023550126425157 : Nat.Prime 18478609113710122023550126425157 := by
  apply pocklington_prime 104 18478609113710122023550126425157 5 911038126645819 [(2, 2), (3, 2), (29, 1), (37, 1), (73, 1), (1667, 1), (4314913, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_37
    · exact prime_73
    · exact prime_1667
    · exact prime_4314913
  · decide +kernel
  · decide +kernel

private theorem prime_31493903901362243745084560283751 : Nat.Prime 31493903901362243745084560283751 := by
  apply pocklington_prime 105 31493903901362243745084560283751 3 5237906129516831 [(2, 1), (3, 2), (5, 4), (534461301013, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_534461301013
  · decide +kernel
  · decide +kernel

private theorem prime_316385133864526853932609995412471 : Nat.Prime 316385133864526853932609995412471 := by
  apply pocklington_prime 108 316385133864526853932609995412471 15 1 [(2, 1), (3, 1), (5, 1), (19, 1), (4909, 1), (5503, 1), (20547011704566598999373, 1)]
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
    · exact prime_4909
    · exact prime_5503
    · exact prime_20547011704566598999373
  · decide +kernel
  · decide +kernel

private theorem prime_21535805979875847804128272826013997 : Nat.Prime 21535805979875847804128272826013997 := by
  apply pocklington_prime 115 21535805979875847804128272826013997 5 2633573185269967 [(2, 2), (3, 7), (13, 1), (181, 1), (229, 1), (25601, 1), (67763, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_181
    · exact prime_229
    · exact prime_25601
    · exact prime_67763
  · decide +kernel
  · decide +kernel

private theorem prime_25564774360363212740382247547878573 : Nat.Prime 25564774360363212740382247547878573 := by
  apply pocklington_prime 115 25564774360363212740382247547878573 5 1 [(2, 2), (3, 1), (13, 3), (193, 1), (1033, 1), (4863770008586469148804717, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_193
    · exact prime_1033
    · exact prime_4863770008586469148804717
  · decide +kernel
  · decide +kernel

private theorem prime_5150313398606574060240971858429891941 : Nat.Prime 5150313398606574060240971858429891941 := by
  apply pocklington_prime 122 5150313398606574060240971858429891941 6 27500448387413 [(2, 2), (3, 2), (5, 1), (223, 1), (283, 1), (709, 1), (22279, 1), (1043729959, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_223
    · exact prime_283
    · exact prime_709
    · exact prime_22279
    · exact prime_1043729959
  · decide +kernel
  · decide +kernel

private theorem prime_160424431077002264062096989541127529709 : Nat.Prime 160424431077002264062096989541127529709 := by
  apply pocklington_prime 127 160424431077002264062096989541127529709 2 1215941700789816239 [(2, 2), (3, 2), (419, 1), (1327, 1), (1323169, 1), (4981441, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_419
    · exact prime_1327
    · exact prime_1323169
    · exact prime_4981441
  · decide +kernel
  · decide +kernel

private theorem prime_1824266557538578174916103390028454586929 : Nat.Prime 1824266557538578174916103390028454586929 := by
  apply pocklington_prime 131 1824266557538578174916103390028454586929 3 1 [(2, 4), (13, 1), (19, 1), (1459, 1), (316385133864526853932609995412471, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_19
    · exact prime_1459
    · exact prime_316385133864526853932609995412471
  · decide +kernel
  · decide +kernel

private theorem prime_2051578171773176819980341786115542776977 : Nat.Prime 2051578171773176819980341786115542776977 := by
  apply pocklington_prime 131 2051578171773176819980341786115542776977 5 135905378291239 [(2, 4), (3, 1), (1103, 1), (6466853, 1), (44090161243087, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1103
    · exact prime_6466853
    · exact prime_44090161243087
  · decide +kernel
  · decide +kernel

private theorem prime_2314366535572034612234544533098154743897 : Nat.Prime 2314366535572034612234544533098154743897 := by
  apply pocklington_prime 131 2314366535572034612234544533098154743897 10 1 [(2, 3), (3, 1), (17, 1), (229, 1), (2609, 1), (144709, 1), (65609522064013232806018913, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_229
    · exact prime_2609
    · exact prime_144709
    · exact prime_65609522064013232806018913
  · decide +kernel
  · decide +kernel

private theorem prime_106646454159157789533685339377679881781493 : Nat.Prime 106646454159157789533685339377679881781493 := by
  apply pocklington_prime 137 106646454159157789533685339377679881781493 3 20302535576419396913 [(2, 2), (7, 1), (19, 1), (181, 1), (2113, 1), (62219, 1), (414938191, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_19
    · exact prime_181
    · exact prime_2113
    · exact prime_62219
    · exact prime_414938191
  · decide +kernel
  · decide +kernel

private theorem prime_2408840984250243046611173150925486103064449 : Nat.Prime 2408840984250243046611173150925486103064449 := by
  apply pocklington_prime 141 2408840984250243046611173150925486103064449 11 1 [(2, 7), (3, 2), (79, 1), (233, 1), (3607, 1), (31493903901362243745084560283751, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_79
    · exact prime_233
    · exact prime_3607
    · exact prime_31493903901362243745084560283751
  · decide +kernel
  · decide +kernel

private theorem prime_2705981985587527191852752325795076108854553 : Nat.Prime 2705981985587527191852752325795076108854553 := by
  apply pocklington_prime 141 2705981985587527191852752325795076108854553 5 103604561604653 [(2, 3), (3, 1), (223, 1), (216653, 1), (2174593, 1), (10358269974023, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_223
    · exact prime_216653
    · exact prime_2174593
    · exact prime_10358269974023
  · decide +kernel
  · decide +kernel

private theorem prime_225486428396474227112409054380791819318562873 : Nat.Prime 225486428396474227112409054380791819318562873 := by
  apply pocklington_prime 148 225486428396474227112409054380791819318562873 3 1 [(2, 3), (241, 1), (29179202164993, 1), (4008113074446158342799508343, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_241
    · exact prime_29179202164993
    · exact prime_4008113074446158342799508343
  · decide +kernel
  · decide +kernel

private theorem prime_257041969786299801620663646656146078006601759 : Nat.Prime 257041969786299801620663646656146078006601759 := by
  apply pocklington_prime 148 257041969786299801620663646656146078006601759 13 1 [(2, 1), (281, 1), (2851, 1), (160424431077002264062096989541127529709, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_281
    · exact prime_2851
    · exact prime_160424431077002264062096989541127529709
  · decide +kernel
  · decide +kernel

private theorem prime_2099073106303095025303885460879717918033130293 : Nat.Prime 2099073106303095025303885460879717918033130293 := by
  apply pocklington_prime 151 2099073106303095025303885460879717918033130293 3 1 [(2, 2), (59, 1), (199, 1), (1447, 1), (9118819, 1), (3387313230643507469385836187821, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_59
    · exact prime_199
    · exact prime_1447
    · exact prime_9118819
    · exact prime_3387313230643507469385836187821
  · decide +kernel
  · decide +kernel

private theorem prime_178325724886188112393573476458482965256782477560753 : Nat.Prime 178325724886188112393573476458482965256782477560753 := by
  apply pocklington_prime 167 178325724886188112393573476458482965256782477560753 3 348083747019367170367 [(2, 4), (7, 1), (19, 1), (211, 1), (283880827067, 1), (4019204573921, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_19
    · exact prime_211
    · exact prime_283880827067
    · exact prime_4019204573921
  · decide +kernel
  · decide +kernel

private theorem prime_867988564747274927163124868127898657976489313137639569 : Nat.Prime 867988564747274927163124868127898657976489313137639569 := by
  apply pocklington_prime 180 867988564747274927163124868127898657976489313137639569 11 1 [(2, 4), (3, 1), (7, 1), (19, 1), (31, 1), (113, 1), (151, 1), (257041969786299801620663646656146078006601759, 1)]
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
    · exact prime_31
    · exact prime_113
    · exact prime_151
    · exact prime_257041969786299801620663646656146078006601759
  · decide +kernel
  · decide +kernel

private theorem prime_6920400848110359047653995057624941367485834954585997077 : Nat.Prime 6920400848110359047653995057624941367485834954585997077 := by
  apply pocklington_prime 183 6920400848110359047653995057624941367485834954585997077 3 2028509793035342821 [(2, 2), (7, 1), (137, 1), (211, 1), (165909414739109, 1), (25405167164356129, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_137
    · exact prime_211
    · exact prime_165909414739109
    · exact prime_25405167164356129
  · decide +kernel
  · decide +kernel

private theorem prime_1008116715344410461444141839610180239223178503751442552629 : Nat.Prime 1008116715344410461444141839610180239223178503751442552629 := by
  apply pocklington_prime 190 1008116715344410461444141839610180239223178503751442552629 6 1 [(2, 2), (3, 2), (199, 1), (631, 1), (60293, 1), (1802897, 1), (2051578171773176819980341786115542776977, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_199
    · exact prime_631
    · exact prime_60293
    · exact prime_1802897
    · exact prime_2051578171773176819980341786115542776977
  · decide +kernel
  · decide +kernel

private theorem prime_100319871877063413185018007465640733935158188658416446422313 : Nat.Prime 100319871877063413185018007465640733935158188658416446422313 := by
  apply pocklington_prime 196 100319871877063413185018007465640733935158188658416446422313 5 1 [(2, 3), (3, 2), (11, 1), (13, 1), (19, 1), (517129, 1), (428483201, 1), (2314366535572034612234544533098154743897, 1)]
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
    · exact prime_19
    · exact prime_517129
    · exact prime_428483201
    · exact prime_2314366535572034612234544533098154743897
  · decide +kernel
  · decide +kernel

private theorem prime_3533694129556768659166595001485837028996511802181406170435598282024550401 : Nat.Prime 3533694129556768659166595001485837028996511802181406170435598282024550401 := by
  apply pocklington_prime 241 3533694129556768659166595001485837028996511802181406170435598282024550401 37 4562284561 [(2, 121), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (31, 1), (41, 1), (61, 1), (151, 1), (241, 1), (331, 1), (1321, 1), (61681, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_17
    · exact prime_31
    · exact prime_41
    · exact prime_61
    · exact prime_151
    · exact prime_241
    · exact prime_331
    · exact prime_1321
    · exact prime_61681
  · decide +kernel
  · decide +kernel

private theorem case_169_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 169 ∣ p - 1 → 4 * 169 ∣ q - 1 →
      p * q ∣ 2 ^ 169 - 2 ^ ((169 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(53, 1), (157, 1), (677, 1), (615946323850313, 1), (215656329382891550920192462661, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_53
    · exact prime_157
    · exact prime_677
    · exact prime_615946323850313
    · exact prime_215656329382891550920192462661
  · decide +kernel

private theorem case_169_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 169 ∣ p - 1 → 4 * 169 ∣ q - 1 →
      p * q ∣ 2 ^ 169 + 2 ^ ((169 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (1613, 1), (180201997, 1), (1259036730797, 1), (408946876729703992293841657, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_1613
    · exact prime_180201997
    · exact prime_1259036730797
    · exact prime_408946876729703992293841657
  · decide +kernel

private theorem case_181_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 181 ∣ p - 1 → 4 * 181 ∣ q - 1 →
      p * q ∣ 2 ^ 181 - 2 ^ ((181 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (9413, 1), (178925762979037, 1), (3830538323149121, 1), (95016376135553173181, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_9413
    · exact prime_178925762979037
    · exact prime_3830538323149121
    · exact prime_95016376135553173181
  · decide +kernel

private theorem case_181_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 181 ∣ p - 1 → 4 * 181 ∣ q - 1 →
      p * q ∣ 2 ^ 181 + 2 ^ ((181 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(28739737348957, 1), (106646454159157789533685339377679881781493, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_28739737348957
    · exact prime_106646454159157789533685339377679881781493
  · decide +kernel

private theorem case_183_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 183 ∣ p - 1 → 4 * 183 ∣ q - 1 →
      p * q ∣ 2 ^ 183 - 2 ^ ((183 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (3456749, 1), (5080081, 1), (667055378149, 1), (4209508589941, 1), (19125556519918081, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_3456749
    · exact prime_5080081
    · exact prime_667055378149
    · exact prime_4209508589941
    · exact prime_19125556519918081
  · decide +kernel

private theorem case_183_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 183 ∣ p - 1 → 4 * 183 ∣ q - 1 →
      p * q ∣ 2 ^ 183 + 2 ^ ((183 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (733, 1), (1709, 1), (368140581013, 1), (12836737570021, 1), (414194958733796530899181, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_733
    · exact prime_1709
    · exact prime_368140581013
    · exact prime_12836737570021
    · exact prime_414194958733796530899181
  · decide +kernel

private theorem case_193_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 193 ∣ p - 1 → 4 * 193 ∣ q - 1 →
      p * q ∣ 2 ^ 193 - 2 ^ ((193 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(773, 1), (635283689603233836449, 1), (25564774360363212740382247547878573, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_773
    · exact prime_635283689603233836449
    · exact prime_25564774360363212740382247547878573
  · decide +kernel

private theorem case_193_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 193 ∣ p - 1 → 4 * 193 ∣ q - 1 →
      p * q ∣ 2 ^ 193 + 2 ^ ((193 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (3089, 1), (148997, 1), (14402030644704405877, 1), (378791300027089635677652285973, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_3089
    · exact prime_148997
    · exact prime_14402030644704405877
    · exact prime_378791300027089635677652285973
  · decide +kernel

private theorem case_199_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 199 ∣ p - 1 → 4 * 199 ∣ q - 1 →
      p * q ∣ 2 ^ 199 - 2 ^ ((199 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(797, 1), (1008116715344410461444141839610180239223178503751442552629, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_797
    · exact prime_1008116715344410461444141839610180239223178503751442552629
  · decide +kernel

private theorem case_199_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 199 ∣ p - 1 → 4 * 199 ∣ q - 1 →
      p * q ∣ 2 ^ 199 + 2 ^ ((199 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (76554648784441, 1), (2099073106303095025303885460879717918033130293, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_5
    · exact prime_76554648784441
    · exact prime_2099073106303095025303885460879717918033130293
  · decide +kernel

private theorem case_201_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 201 ∣ p - 1 → 4 * 201 ∣ q - 1 →
      p * q ∣ 2 ^ 201 - 2 ^ ((201 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (3217, 1), (192961, 1), (15152453, 1), (214473433, 1), (71848008781, 1), (175132692529, 1), (9739278030221, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_3217
    · exact prime_192961
    · exact prime_15152453
    · exact prime_214473433
    · exact prime_71848008781
    · exact prime_175132692529
    · exact prime_9739278030221
  · decide +kernel

private theorem case_201_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 201 ∣ p - 1 → 4 * 201 ∣ q - 1 →
      p * q ∣ 2 ^ 201 + 2 ^ ((201 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (269, 1), (10453, 1), (132661, 1), (42875177, 1), (2559066073, 1), (15704900959651293774270521395753, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_269
    · exact prime_10453
    · exact prime_132661
    · exact prime_42875177
    · exact prime_2559066073
    · exact prime_15704900959651293774270521395753
  · decide +kernel

private theorem case_211_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 211 ∣ p - 1 → 4 * 211 ∣ q - 1 →
      p * q ∣ 2 ^ 211 - 2 ^ ((211 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (95110361, 1), (6920400848110359047653995057624941367485834954585997077, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_5
    · exact prime_95110361
    · exact prime_6920400848110359047653995057624941367485834954585997077
  · decide +kernel

private theorem case_211_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 211 ∣ p - 1 → 4 * 211 ∣ q - 1 →
      p * q ∣ 2 ^ 211 + 2 ^ ((211 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(18455044087121, 1), (178325724886188112393573476458482965256782477560753, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_18455044087121
    · exact prime_178325724886188112393573476458482965256782477560753
  · decide +kernel

private theorem case_217_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 217 ∣ p - 1 → 4 * 217 ∣ q - 1 →
      p * q ∣ 2 ^ 217 - 2 ^ ((217 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(113, 1), (5581, 1), (384773, 1), (867988564747274927163124868127898657976489313137639569, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_113
    · exact prime_5581
    · exact prime_384773
    · exact prime_867988564747274927163124868127898657976489313137639569
  · decide +kernel

private theorem case_217_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 217 ∣ p - 1 → 4 * 217 ∣ q - 1 →
      p * q ∣ 2 ^ 217 + 2 ^ ((217 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (8681, 1), (31249, 1), (49477, 1), (776729668507005203702993, 1), (139335546032913681584758997, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_8681
    · exact prime_31249
    · exact prime_49477
    · exact prime_776729668507005203702993
    · exact prime_139335546032913681584758997
  · decide +kernel

private theorem case_219_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 219 ∣ p - 1 → 4 * 219 ∣ q - 1 →
      p * q ∣ 2 ^ 219 - 2 ^ ((219 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (293, 1), (877, 1), (9929, 1), (1013533, 1), (704710824913, 1), (649301712182209, 1), (142406868765525436670617, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_293
    · exact prime_877
    · exact prime_9929
    · exact prime_1013533
    · exact prime_704710824913
    · exact prime_649301712182209
    · exact prime_142406868765525436670617
  · decide +kernel

private theorem case_219_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 219 ∣ p - 1 → 4 * 219 ∣ q - 1 →
      p * q ∣ 2 ^ 219 + 2 ^ ((219 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (371335727233, 1), (9444732965601851473921, 1), (18478609113710122023550126425157, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_371335727233
    · exact prime_9444732965601851473921
    · exact prime_18478609113710122023550126425157
  · decide +kernel

private theorem case_223_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 223 ∣ p - 1 → 4 * 223 ∣ q - 1 →
      p * q ∣ 2 ^ 223 - 2 ^ ((223 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(95768689, 1), (52016435676012089, 1), (2705981985587527191852752325795076108854553, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_95768689
    · exact prime_52016435676012089
    · exact prime_2705981985587527191852752325795076108854553
  · decide +kernel

private theorem case_223_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 223 ∣ p - 1 → 4 * 223 ∣ q - 1 →
      p * q ∣ 2 ^ 223 + 2 ^ ((223 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (11597, 1), (6530333, 1), (6912010464887165201, 1), (5150313398606574060240971858429891941, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_11597
    · exact prime_6530333
    · exact prime_6912010464887165201
    · exact prime_5150313398606574060240971858429891941
  · decide +kernel

private theorem case_229_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 229 ∣ p - 1 → 4 * 229 ∣ q - 1 →
      p * q ∣ 2 ^ 229 - 2 ^ ((229 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (2749, 1), (5523481, 1), (84948746297, 1), (6211454306149, 1), (21535805979875847804128272826013997, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_2749
    · exact prime_5523481
    · exact prime_84948746297
    · exact prime_6211454306149
    · exact prime_21535805979875847804128272826013997
  · decide +kernel

private theorem case_229_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 229 ∣ p - 1 → 4 * 229 ∣ q - 1 →
      p * q ∣ 2 ^ 229 + 2 ^ ((229 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(602633653, 1), (33074236421, 1), (44185520789894155033573, 1), (979593335915791354913977669, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_602633653
    · exact prime_33074236421
    · exact prime_44185520789894155033573
    · exact prime_979593335915791354913977669
  · decide +kernel

private theorem case_237_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 237 ∣ p - 1 → 4 * 237 ∣ q - 1 →
      p * q ∣ 2 ^ 237 - 2 ^ ((237 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (317, 1), (151681, 1), (381364611866507317969, 1), (2408840984250243046611173150925486103064449, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_317
    · exact prime_151681
    · exact prime_381364611866507317969
    · exact prime_2408840984250243046611173150925486103064449
  · decide +kernel

private theorem case_237_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 237 ∣ p - 1 → 4 * 237 ∣ q - 1 →
      p * q ∣ 2 ^ 237 + 2 ^ ((237 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (18890331057055511701, 1), (604462909806215075725313, 1), (1487840558911519281039078769, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_18890331057055511701
    · exact prime_604462909806215075725313
    · exact prime_1487840558911519281039078769
  · decide +kernel

private theorem case_241_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 241 ∣ p - 1 → 4 * 241 ∣ q - 1 →
      p * q ∣ 2 ^ 241 - 2 ^ ((241 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(3533694129556768659166595001485837028996511802181406170435598282024550401, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact prime_3533694129556768659166595001485837028996511802181406170435598282024550401
  · decide +kernel

private theorem case_241_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 241 ∣ p - 1 → 4 * 241 ∣ q - 1 →
      p * q ∣ 2 ^ 241 + 2 ^ ((241 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (2640397, 1), (15594629, 1), (76119208744309, 1), (225486428396474227112409054380791819318562873, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_2640397
    · exact prime_15594629
    · exact prime_76119208744309
    · exact prime_225486428396474227112409054380791819318562873
  · decide +kernel

private theorem case_247_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 247 ∣ p - 1 → 4 * 247 ∣ q - 1 →
      p * q ∣ 2 ^ 247 - 2 ^ ((247 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(53, 1), (157, 1), (515737, 1), (525313, 1), (100319871877063413185018007465640733935158188658416446422313, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_53
    · exact prime_157
    · exact prime_515737
    · exact prime_525313
    · exact prime_100319871877063413185018007465640733935158188658416446422313
  · decide +kernel

private theorem case_247_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 247 ∣ p - 1 → 4 * 247 ∣ q - 1 →
      p * q ∣ 2 ^ 247 + 2 ^ ((247 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (229, 1), (457, 1), (1613, 1), (104729, 1), (2638949, 1), (531455155350809, 1), (1824266557538578174916103390028454586929, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_229
    · exact prime_457
    · exact prime_1613
    · exact prime_104729
    · exact prime_2638949
    · exact prime_531455155350809
    · exact prime_1824266557538578174916103390028454586929
  · decide +kernel

private def badPrimes : List ℕ := [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239]

private theorem badPrimes_prop : ∀ r ∈ badPrimes, r.Prime ∧ r ≠ 3 ∧ r % 3 ≠ 1 := by
  intro r hr
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem valid_m_mem : ∀ m : Fin 248,
    163 < m.val → m.val % 2 = 1 → ¬ 9 ∣ m.val → (∀ r ∈ badPrimes, ¬ r ∣ m.val) →
    m.val ∈ [169, 181, 183, 193, 199, 201, 211, 217, 219, 223, 229, 237, 241, 247] := by
  decide +kernel

end OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m p q n _ hm_odd hm9 hmr3 hm163 hm_le hp hq hlt hmod8 h4p h4q hbranch
  have hnbad : ∀ r ∈ OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.badPrimes, ¬ r ∣ m := by
    intro r hr hrm
    obtain ⟨hrp, hr3, hrmod⟩ := OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.badPrimes_prop r hr
    rcases hmr3 r hrp hrm with h | h
    · exact hr3 h
    · exact hrmod h
  have hmem := OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.valid_m_mem ⟨m, by omega⟩ hm163 hm_odd hm9 hnbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_169_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_169_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_181_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_181_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_183_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_183_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_193_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_193_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_199_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_199_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_201_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_201_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_211_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_211_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_217_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_217_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_219_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_219_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_223_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_223_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_229_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_229_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_237_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_237_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_241_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_241_M p q n hp hq hlt hmod8 h4p h4q hM
  · rcases hbranch with hL | hM
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_247_L p q n hp hq hlt hmod8 h4p h4q hL
    · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.case_247_M p q n hp hq hlt hmod8 h4p h4q hM
