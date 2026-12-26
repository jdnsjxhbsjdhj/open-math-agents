import OMAReductions.R_mo_239499_R2_H1_R2_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_239499_R2_H1_R2_H2_R1_H3_R1_H1

private def powMod (a e m : ℕ) : ℕ :=
  if _ : e = 0 then 1 % m
  else
    let half := powMod a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * a) % m
termination_by e
decreasing_by omega

private theorem powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powMod]
    split_ifs with h0 hev
    · simp [h0]
    · have hlt : e / 2 < e := by omega
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add]
      simp only [Nat.mul_mod, Nat.mod_mod]
    · have hlt : e / 2 < e := by omega
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [he, pow_add, pow_add, pow_one]
      simp only [Nat.mul_mod, Nat.mod_mod]

private theorem coprime_prod_of_forall {L : List (ℕ × ℕ)} {t : ℕ}
    (h : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t) :
    Nat.Coprime (L.map (fun x => x.1 ^ x.2)).prod t := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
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

private theorem pocklington_prime {N a R : ℕ} {L : List (ℕ × ℕ)}
    (hN2 : 2 ≤ N)
    (hF : (L.map (fun x => x.1 ^ x.2)).prod * R = N - 1)
    (hsq : N < (L.map (fun x => x.1 ^ x.2)).prod ^ 2)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hferm : powMod a (N - 1) N = 1)
    (hgcd : ∀ x ∈ L, Nat.gcd (powMod a ((N - 1) / x.1) N - 1) N = 1) :
    N.Prime := by
  set F := (L.map (fun x => x.1 ^ x.2)).prod
  by_contra hnotprime
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  let _ : Fact p.Prime := ⟨hp⟩
  have hferm' : a ^ (N - 1) % N = 1 := by rw [← powMod_eq]; exact hferm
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
    set v := a ^ ((N - 1) / x.1) % N
    have hgcdx : Nat.gcd (v - 1) N = 1 := by
      have := hgcd x hx
      rwa [powMod_eq] at this
    have hvpos : 1 ≤ v := by
      by_contra hv0
      have hvz : v = 0 := by omega
      rw [hvz] at hgcdx
      simp at hgcdx
      omega
    have hvzmod : (v : ZMod p) = 1 := by
      have h1 := zmod_cast_mod_of_dvd (x := a ^ ((N - 1) / x.1)) hpN
      push_cast at h1
      rw [hpow1] at h1
      exact h1
    have hpv1 : p ∣ v - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      rw [Nat.cast_sub hvpos]
      push_cast
      rw [hvzmod, sub_self]
    have hp1 : p ∣ 1 := hgcdx ▸ Nat.dvd_gcd hpv1 hpN
    exact hp.not_dvd_one hp1
  have hcop : Nat.Coprime F t := coprime_prod_of_forall hnotdvd
  have hFd : F ∣ d := hcop.dvd_of_dvd_mul_right ⟨R, by rw [← ht, hF]⟩
  have hdpos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, zero_mul] at ht
    omega
  have hFp : F < p := by
    have h1 : F ≤ d := Nat.le_of_dvd hdpos hFd
    have h2 : d ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hdp
    have := hp.two_le
    omega
  have hpsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnotprime
  nlinarith

private def smallPrimes101 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def isPrimeLt10001 (r : ℕ) : Bool :=
  decide (2 ≤ r) && smallPrimes101.all (fun q => r == q || r % q != 0)

private theorem smallPrimes101_cover :
    ∀ j : Fin 101, j.val.Prime → j.val ∈ smallPrimes101 := by decide +kernel

private theorem isPrimeLt10001_sound {r : ℕ} (hlt : r < 10001) (h : isPrimeLt10001 r = true) :
    r.Prime := by
  unfold isPrimeLt10001 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨hge2, hall⟩
  by_contra hnp
  set p := r.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpr : p ∣ r := Nat.minFac_dvd r
  have hpsq : p ^ 2 ≤ r := Nat.minFac_sq_le_self (by omega) hnp
  have hp101 : p < 101 := by nlinarith
  have hmem : p ∈ smallPrimes101 := smallPrimes101_cover ⟨p, hp101⟩ hp
  rcases hall p hmem with heq | hndvd
  · exact hnp (heq ▸ hp)
  · exact hndvd (Nat.mod_eq_zero_of_dvd hpr)

private theorem prime_2 : Nat.Prime 2 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_3 : Nat.Prime 3 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_5 : Nat.Prime 5 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_7 : Nat.Prime 7 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_11 : Nat.Prime 11 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_13 : Nat.Prime 13 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_17 : Nat.Prime 17 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_19 : Nat.Prime 19 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_23 : Nat.Prime 23 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_29 : Nat.Prime 29 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_31 : Nat.Prime 31 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_37 : Nat.Prime 37 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_41 : Nat.Prime 41 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_43 : Nat.Prime 43 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_47 : Nat.Prime 47 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_59 : Nat.Prime 59 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_61 : Nat.Prime 61 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_67 : Nat.Prime 67 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_71 : Nat.Prime 71 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_73 : Nat.Prime 73 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_79 : Nat.Prime 79 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_83 : Nat.Prime 83 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_97 : Nat.Prime 97 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_101 : Nat.Prime 101 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_103 : Nat.Prime 103 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_107 : Nat.Prime 107 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_109 : Nat.Prime 109 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_113 : Nat.Prime 113 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_137 : Nat.Prime 137 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_151 : Nat.Prime 151 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_157 : Nat.Prime 157 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_173 : Nat.Prime 173 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_181 : Nat.Prime 181 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_191 : Nat.Prime 191 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_193 : Nat.Prime 193 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_199 : Nat.Prime 199 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_211 : Nat.Prime 211 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_223 : Nat.Prime 223 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_227 : Nat.Prime 227 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_229 : Nat.Prime 229 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_233 : Nat.Prime 233 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_241 : Nat.Prime 241 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_269 : Nat.Prime 269 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_281 : Nat.Prime 281 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_283 : Nat.Prime 283 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_293 : Nat.Prime 293 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_313 : Nat.Prime 313 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_317 : Nat.Prime 317 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_349 : Nat.Prime 349 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_359 : Nat.Prime 359 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_373 : Nat.Prime 373 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_379 : Nat.Prime 379 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_419 : Nat.Prime 419 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_431 : Nat.Prime 431 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_457 : Nat.Prime 457 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_467 : Nat.Prime 467 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_491 : Nat.Prime 491 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_509 : Nat.Prime 509 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_547 : Nat.Prime 547 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_577 : Nat.Prime 577 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_601 : Nat.Prime 601 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_617 : Nat.Prime 617 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_631 : Nat.Prime 631 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_647 : Nat.Prime 647 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_709 : Nat.Prime 709 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_773 : Nat.Prime 773 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_797 : Nat.Prime 797 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_877 : Nat.Prime 877 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_919 : Nat.Prime 919 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_1033 : Nat.Prime 1033 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_1103 : Nat.Prime 1103 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_1181 : Nat.Prime 1181 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_1321 : Nat.Prime 1321 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_1327 : Nat.Prime 1327 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_1361 : Nat.Prime 1361 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_1409 : Nat.Prime 1409 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_1423 : Nat.Prime 1423 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_1447 : Nat.Prime 1447 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_1481 : Nat.Prime 1481 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_1487 : Nat.Prime 1487 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_1667 : Nat.Prime 1667 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_1741 : Nat.Prime 1741 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_1831 : Nat.Prime 1831 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_1931 : Nat.Prime 1931 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_1993 : Nat.Prime 1993 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_2089 : Nat.Prime 2089 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_2371 : Nat.Prime 2371 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_2621 : Nat.Prime 2621 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_2677 : Nat.Prime 2677 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_2749 : Nat.Prime 2749 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_2801 : Nat.Prime 2801 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_2851 : Nat.Prime 2851 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_2857 : Nat.Prime 2857 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_3019 : Nat.Prime 3019 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_3089 : Nat.Prime 3089 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_3217 : Nat.Prime 3217 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_3607 : Nat.Prime 3607 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_3761 : Nat.Prime 3761 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_3767 : Nat.Prime 3767 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_4079 : Nat.Prime 4079 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_4987 : Nat.Prime 4987 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_5119 : Nat.Prime 5119 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_5189 : Nat.Prime 5189 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_5443 : Nat.Prime 5443 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_5581 : Nat.Prime 5581 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_6199 : Nat.Prime 6199 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_6421 : Nat.Prime 6421 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_7321 : Nat.Prime 7321 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_8681 : Nat.Prime 8681 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_9929 : Nat.Prime 9929 := isPrimeLt10001_sound (by decide) (by decide +kernel)
private theorem prime_10453 : Nat.Prime 10453 :=
  pocklington_prime (N := 10453) (a := 5) (R := 67) (L := [(2, 2), (3, 1), (13, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_13
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_11597 : Nat.Prime 11597 :=
  pocklington_prime (N := 11597) (a := 3) (R := 1) (L := [(2, 2), (13, 1), (223, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_13
      · exact prime_223
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_12503 : Nat.Prime 12503 :=
  pocklington_prime (N := 12503) (a := 5) (R := 47) (L := [(2, 1), (7, 1), (19, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_19
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_13331 : Nat.Prime 13331 :=
  pocklington_prime (N := 13331) (a := 2) (R := 43) (L := [(2, 1), (5, 1), (31, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_31
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_15073 : Nat.Prime 15073 :=
  pocklington_prime (N := 15073) (a := 5) (R := 1) (L := [(2, 5), (3, 1), (157, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_157
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_15667 : Nat.Prime 15667 :=
  pocklington_prime (N := 15667) (a := 2) (R := 1) (L := [(2, 1), (3, 1), (7, 1), (373, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_373
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_15727 : Nat.Prime 15727 :=
  pocklington_prime (N := 15727) (a := 3) (R := 1) (L := [(2, 1), (3, 1), (2621, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_2621
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_15901 : Nat.Prime 15901 :=
  pocklington_prime (N := 15901) (a := 10) (R := 53) (L := [(2, 2), (3, 1), (5, 2)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_17041 : Nat.Prime 17041 :=
  pocklington_prime (N := 17041) (a := 7) (R := 71) (L := [(2, 4), (3, 1), (5, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_21773 : Nat.Prime 21773 :=
  pocklington_prime (N := 21773) (a := 2) (R := 1) (L := [(2, 2), (5443, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_5443
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_22279 : Nat.Prime 22279 :=
  pocklington_prime (N := 22279) (a := 3) (R := 79) (L := [(2, 1), (3, 1), (47, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_47
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_25601 : Nat.Prime 25601 :=
  pocklington_prime (N := 25601) (a := 3) (R := 25) (L := [(2, 10)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; exact prime_2)
    (by decide +kernel) (by decide +kernel)
private theorem prime_27647 : Nat.Prime 27647 :=
  pocklington_prime (N := 27647) (a := 5) (R := 1) (L := [(2, 1), (23, 1), (601, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_23
      · exact prime_601
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_30137 : Nat.Prime 30137 :=
  pocklington_prime (N := 30137) (a := 3) (R := 1) (L := [(2, 3), (3767, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_3767
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_30707 : Nat.Prime 30707 :=
  pocklington_prime (N := 30707) (a := 2) (R := 1) (L := [(2, 1), (13, 1), (1181, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_13
      · exact prime_1181
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_31249 : Nat.Prime 31249 :=
  pocklington_prime (N := 31249) (a := 23) (R := 31) (L := [(2, 4), (3, 2), (7, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_33613 : Nat.Prime 33613 :=
  pocklington_prime (N := 33613) (a := 5) (R := 1) (L := [(2, 2), (3, 1), (2801, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_2801
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_37423 : Nat.Prime 37423 :=
  pocklington_prime (N := 37423) (a := 3) (R := 77) (L := [(2, 1), (3, 5)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_3
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_49477 : Nat.Prime 49477 :=
  pocklington_prime (N := 49477) (a := 11) (R := 31) (L := [(2, 2), (3, 1), (7, 1), (19, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_19
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_50207 : Nat.Prime 50207 :=
  pocklington_prime (N := 50207) (a := 5) (R := 1) (L := [(2, 1), (13, 1), (1931, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_13
      · exact prime_1931
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_52543 : Nat.Prime 52543 :=
  pocklington_prime (N := 52543) (a := 3) (R := 139) (L := [(2, 1), (3, 3), (7, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_54163 : Nat.Prime 54163 :=
  pocklington_prime (N := 54163) (a := 2) (R := 59) (L := [(2, 1), (3, 3), (17, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_17
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_59797 : Nat.Prime 59797 :=
  pocklington_prime (N := 59797) (a := 2) (R := 151) (L := [(2, 2), (3, 2), (11, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_11
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_60293 : Nat.Prime 60293 :=
  pocklington_prime (N := 60293) (a := 2) (R := 1) (L := [(2, 2), (15073, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_15073
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_67763 : Nat.Prime 67763 :=
  pocklington_prime (N := 67763) (a := 2) (R := 1) (L := [(2, 1), (17, 1), (1993, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_17
      · exact prime_1993
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_83761 : Nat.Prime 83761 :=
  pocklington_prime (N := 83761) (a := 11) (R := 1) (L := [(2, 4), (3, 1), (5, 1), (349, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_349
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_132661 : Nat.Prime 132661 :=
  pocklington_prime (N := 132661) (a := 6) (R := 67) (L := [(2, 2), (3, 2), (5, 1), (11, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_11
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_133379 : Nat.Prime 133379 :=
  pocklington_prime (N := 133379) (a := 2) (R := 1) (L := [(2, 1), (7, 2), (1361, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_1361
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_135059 : Nat.Prime 135059 :=
  pocklington_prime (N := 135059) (a := 2) (R := 1) (L := [(2, 1), (7, 1), (11, 1), (877, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_11
      · exact prime_877
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_148997 : Nat.Prime 148997 :=
  pocklington_prime (N := 148997) (a := 3) (R := 1) (L := [(2, 2), (193, 2)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_193
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_151681 : Nat.Prime 151681 :=
  pocklington_prime (N := 151681) (a := 11) (R := 79) (L := [(2, 7), (3, 1), (5, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_192961 : Nat.Prime 192961 :=
  pocklington_prime (N := 192961) (a := 11) (R := 335) (L := [(2, 6), (3, 2)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_3
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_216653 : Nat.Prime 216653 :=
  pocklington_prime (N := 216653) (a := 2) (R := 1) (L := [(2, 2), (54163, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_54163
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_230959 : Nat.Prime 230959 :=
  pocklington_prime (N := 230959) (a := 14) (R := 47) (L := [(2, 1), (3, 3), (7, 1), (13, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_13
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_374903 : Nat.Prime 374903 :=
  pocklington_prime (N := 374903) (a := 7) (R := 1) (L := [(2, 1), (11, 1), (17041, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_11
      · exact prime_17041
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_384773 : Nat.Prime 384773 :=
  pocklington_prime (N := 384773) (a := 3) (R := 107) (L := [(2, 2), (29, 1), (31, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_29
      · exact prime_31
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_391679 : Nat.Prime 391679 :=
  pocklington_prime (N := 391679) (a := 7) (R := 277) (L := [(2, 1), (7, 1), (101, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_101
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_534301 : Nat.Prime 534301 :=
  pocklington_prime (N := 534301) (a := 2) (R := 137) (L := [(2, 2), (3, 1), (5, 2), (13, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_13
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_847657 : Nat.Prime 847657 :=
  pocklington_prime (N := 847657) (a := 5) (R := 193) (L := [(2, 3), (3, 2), (61, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_61
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_1013533 : Nat.Prime 1013533 :=
  pocklington_prime (N := 1013533) (a := 5) (R := 89) (L := [(2, 2), (3, 1), (13, 1), (73, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_13
      · exact prime_73
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_1323169 : Nat.Prime 1323169 :=
  pocklington_prime (N := 1323169) (a := 29) (R := 179) (L := [(2, 5), (3, 1), (7, 1), (11, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_11
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_1802897 : Nat.Prime 1802897 :=
  pocklington_prime (N := 1802897) (a := 3) (R := 401) (L := [(2, 4), (281, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_281
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_1999651 : Nat.Prime 1999651 :=
  pocklington_prime (N := 1999651) (a := 2) (R := 1) (L := [(2, 1), (3, 1), (5, 2), (13331, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_13331
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_2174593 : Nat.Prime 2174593 :=
  pocklington_prime (N := 2174593) (a := 5) (R := 809) (L := [(2, 7), (3, 1), (7, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_2768417 : Nat.Prime 2768417 :=
  pocklington_prime (N := 2768417) (a := 3) (R := 727) (L := [(2, 5), (7, 1), (17, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_17
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_4258477 : Nat.Prime 4258477 :=
  pocklington_prime (N := 4258477) (a := 13) (R := 1) (L := [(2, 2), (3, 2), (29, 1), (4079, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_29
      · exact prime_4079
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_4314913 : Nat.Prime 4314913 :=
  pocklington_prime (N := 4314913) (a := 5) (R := 1) (L := [(2, 5), (3, 1), (7, 1), (6421, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_6421
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_4981441 : Nat.Prime 4981441 :=
  pocklington_prime (N := 4981441) (a := 7) (R := 1) (L := [(2, 6), (3, 1), (5, 1), (5189, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_5189
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_5024717 : Nat.Prime 5024717 :=
  pocklington_prime (N := 5024717) (a := 2) (R := 1) (L := [(2, 2), (79, 1), (15901, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_79
      · exact prime_15901
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_5523481 : Nat.Prime 5523481 :=
  pocklington_prime (N := 5523481) (a := 7) (R := 229) (L := [(2, 3), (3, 2), (5, 1), (67, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_67
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_6466853 : Nat.Prime 6466853 :=
  pocklington_prime (N := 6466853) (a := 2) (R := 1) (L := [(2, 2), (7, 1), (230959, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_230959
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_6530333 : Nat.Prime 6530333 :=
  pocklington_prime (N := 6530333) (a := 3) (R := 1) (L := [(2, 2), (223, 1), (7321, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_223
      · exact prime_7321
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_7221449 : Nat.Prime 7221449 :=
  pocklington_prime (N := 7221449) (a := 3) (R := 1) (L := [(2, 3), (13, 1), (23, 1), (3019, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_13
      · exact prime_23
      · exact prime_3019
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_9118819 : Nat.Prime 9118819 :=
  pocklington_prime (N := 9118819) (a := 3) (R := 647) (L := [(2, 1), (3, 5), (29, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_29
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_15152453 : Nat.Prime 15152453 :=
  pocklington_prime (N := 15152453) (a := 11) (R := 197) (L := [(2, 2), (7, 1), (41, 1), (67, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_41
      · exact prime_67
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_17033909 : Nat.Prime 17033909 :=
  pocklington_prime (N := 17033909) (a := 2) (R := 1) (L := [(2, 2), (4258477, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_4258477
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_18379321 : Nat.Prime 18379321 :=
  pocklington_prime (N := 18379321) (a := 23) (R := 1487) (L := [(2, 3), (3, 1), (5, 1), (103, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_103
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_36558773 : Nat.Prime 36558773 :=
  pocklington_prime (N := 36558773) (a := 2) (R := 1) (L := [(2, 2), (17, 1), (43, 1), (12503, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_17
      · exact prime_43
      · exact prime_12503
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_42875177 : Nat.Prime 42875177 :=
  pocklington_prime (N := 42875177) (a := 3) (R := 1951) (L := [(2, 3), (41, 1), (67, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_41
      · exact prime_67
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_47442821 : Nat.Prime 47442821 :=
  pocklington_prime (N := 47442821) (a := 2) (R := 1667) (L := [(2, 2), (5, 1), (1423, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_1423
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_53430101 : Nat.Prime 53430101 :=
  pocklington_prime (N := 53430101) (a := 2) (R := 1) (L := [(2, 2), (5, 2), (534301, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_534301
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_59043433 : Nat.Prime 59043433 :=
  pocklington_prime (N := 59043433) (a := 10) (R := 1) (L := [(2, 3), (3, 1), (7, 2), (50207, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_50207
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_59898367 : Nat.Prime 59898367 :=
  pocklington_prime (N := 59898367) (a := 3) (R := 1) (L := [(2, 1), (3, 4), (11, 1), (33613, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_11
      · exact prime_33613
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_76416449 : Nat.Prime 76416449 :=
  pocklington_prime (N := 76416449) (a := 3) (R := 251) (L := [(2, 6), (67, 1), (71, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_67
      · exact prime_71
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_95110361 : Nat.Prime 95110361 :=
  pocklington_prime (N := 95110361) (a := 3) (R := 211) (L := [(2, 3), (5, 1), (59, 1), (191, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_59
      · exact prime_191
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_95768689 : Nat.Prime 95768689 :=
  pocklington_prime (N := 95768689) (a := 31) (R := 389) (L := [(2, 4), (3, 1), (23, 1), (223, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_23
      · exact prime_223
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_100497979 : Nat.Prime 100497979 :=
  pocklington_prime (N := 100497979) (a := 2) (R := 1567) (L := [(2, 1), (3, 2), (7, 1), (509, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_509
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_152832899 : Nat.Prime 152832899 :=
  pocklington_prime (N := 152832899) (a := 2) (R := 1) (L := [(2, 1), (76416449, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_76416449
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_173954993 : Nat.Prime 173954993 :=
  pocklington_prime (N := 173954993) (a := 3) (R := 1) (L := [(2, 4), (29, 1), (374903, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_29
      · exact prime_374903
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_214473433 : Nat.Prime 214473433 :=
  pocklington_prime (N := 214473433) (a := 5) (R := 1) (L := [(2, 3), (3, 1), (67, 1), (133379, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_67
      · exact prime_133379
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_236173733 : Nat.Prime 236173733 :=
  pocklington_prime (N := 236173733) (a := 2) (R := 1) (L := [(2, 2), (59043433, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_59043433
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_602633653 : Nat.Prime 602633653 :=
  pocklington_prime (N := 602633653) (a := 11) (R := 5927) (L := [(2, 2), (3, 1), (37, 1), (229, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_37
      · exact prime_229
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_743638477 : Nat.Prime 743638477 :=
  pocklington_prime (N := 743638477) (a := 2) (R := 3307) (L := [(2, 2), (3, 1), (7, 1), (2677, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_2677
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_1043729959 : Nat.Prime 1043729959 :=
  pocklington_prime (N := 1043729959) (a := 3) (R := 1) (L := [(2, 1), (3, 1), (173954993, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_173954993
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_1068602021 : Nat.Prime 1068602021 :=
  pocklington_prime (N := 1068602021) (a := 2) (R := 1) (L := [(2, 2), (5, 1), (53430101, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_53430101
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_1093308299 : Nat.Prime 1093308299 :=
  pocklington_prime (N := 1093308299) (a := 2) (R := 5399) (L := [(2, 1), (19, 1), (73, 2)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_19
      · exact prime_73
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_1222663193 : Nat.Prime 1222663193 :=
  pocklington_prime (N := 1222663193) (a := 3) (R := 1) (L := [(2, 3), (152832899, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_152832899
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_2559066073 : Nat.Prime 2559066073 :=
  pocklington_prime (N := 2559066073) (a := 15) (R := 1) (L := [(2, 3), (3, 1), (19, 1), (67, 1), (83761, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_19
      · exact prime_67
      · exact prime_83761
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_2755324883 : Nat.Prime 2755324883 :=
  pocklington_prime (N := 2755324883) (a := 2) (R := 1) (L := [(2, 1), (23, 1), (59898367, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_23
      · exact prime_59898367
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_15569577209 : Nat.Prime 15569577209 :=
  pocklington_prime (N := 15569577209) (a := 3) (R := 1) (L := [(2, 3), (19, 1), (37, 1), (2768417, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_19
      · exact prime_37
      · exact prime_2768417
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_33074236421 : Nat.Prime 33074236421 :=
  pocklington_prime (N := 33074236421) (a := 10) (R := 1) (L := [(2, 2), (5, 1), (229, 1), (7221449, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_229
      · exact prime_7221449
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_33863411093 : Nat.Prime 33863411093 :=
  pocklington_prime (N := 33863411093) (a := 2) (R := 1) (L := [(2, 2), (7, 1), (71, 1), (17033909, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_71
      · exact prime_17033909
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_43558990771 : Nat.Prime 43558990771 :=
  pocklington_prime (N := 43558990771) (a := 15) (R := 1) (L := [(2, 1), (3, 1), (5, 1), (79, 1), (18379321, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_79
      · exact prime_18379321
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_71848008781 : Nat.Prime 71848008781 :=
  pocklington_prime (N := 71848008781) (a := 6) (R := 215333) (L := [(2, 2), (3, 1), (5, 1), (67, 1), (83, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_67
      · exact prime_83
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_84948746297 : Nat.Prime 84948746297 :=
  pocklington_prime (N := 84948746297) (a := 3) (R := 19961) (L := [(2, 3), (23, 1), (101, 1), (229, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_23
      · exact prime_101
      · exact prime_229
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_175132692529 : Nat.Prime 175132692529 :=
  pocklington_prime (N := 175132692529) (a := 26) (R := 94379) (L := [(2, 4), (3, 1), (67, 1), (577, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_67
      · exact prime_577
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_230972582749 : Nat.Prime 230972582749 :=
  pocklington_prime (N := 230972582749) (a := 6) (R := 75731) (L := [(2, 2), (3, 1), (41, 1), (6199, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_41
      · exact prime_6199
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_283880827067 : Nat.Prime 283880827067 :=
  pocklington_prime (N := 283880827067) (a := 2) (R := 1) (L := [(2, 1), (601, 1), (236173733, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_601
      · exact prime_236173733
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_364204675897 : Nat.Prime 364204675897 :=
  pocklington_prime (N := 364204675897) (a := 5) (R := 1) (L := [(2, 3), (3, 1), (151, 1), (100497979, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_151
      · exact prime_100497979
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_371335727233 : Nat.Prime 371335727233 :=
  pocklington_prime (N := 371335727233) (a := 5) (R := 119341) (L := [(2, 7), (3, 2), (37, 1), (73, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_37
      · exact prime_73
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_534461301013 : Nat.Prime 534461301013 :=
  pocklington_prime (N := 534461301013) (a := 2) (R := 1) (L := [(2, 2), (3, 1), (52543, 1), (847657, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_52543
      · exact prime_847657
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_704710824913 : Nat.Prime 704710824913 :=
  pocklington_prime (N := 704710824913) (a := 5) (R := 8629) (L := [(2, 4), (3, 2), (17, 1), (73, 1), (457, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_17
      · exact prime_73
      · exact prime_457
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_4019204573921 : Nat.Prime 4019204573921 :=
  pocklington_prime (N := 4019204573921) (a := 3) (R := 185993) (L := [(2, 5), (5, 1), (135059, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_135059
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_6211454306149 : Nat.Prime 6211454306149 :=
  pocklington_prime (N := 6211454306149) (a := 6) (R := 33521) (L := [(2, 2), (3, 2), (7, 1), (13, 2), (19, 1), (229, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_13
      · exact prime_19
      · exact prime_229
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_6467232316973 : Nat.Prime 6467232316973 :=
  pocklington_prime (N := 6467232316973) (a := 2) (R := 1) (L := [(2, 2), (7, 1), (230972582749, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_230972582749
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_9739278030221 : Nat.Prime 9739278030221 :=
  pocklington_prime (N := 9739278030221) (a := 3) (R := 10607) (L := [(2, 2), (5, 1), (17, 2), (67, 1), (2371, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_17
      · exact prime_67
      · exact prime_2371
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_10358269974023 : Nat.Prime 10358269974023 :=
  pocklington_prime (N := 10358269974023) (a := 5) (R := 598501) (L := [(2, 1), (313, 1), (27647, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_313
      · exact prime_27647
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_18455044087121 : Nat.Prime 18455044087121 :=
  pocklington_prime (N := 18455044087121) (a := 3) (R := 1) (L := [(2, 4), (5, 1), (211, 1), (1093308299, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_211
      · exact prime_1093308299
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_35510974636607 : Nat.Prime 35510974636607 :=
  pocklington_prime (N := 35510974636607) (a := 5) (R := 1909463) (L := [(2, 1), (7, 2), (109, 1), (1741, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_109
      · exact prime_1741
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_41477353684777 : Nat.Prime 41477353684777 :=
  pocklington_prime (N := 41477353684777) (a := 7) (R := 1) (L := [(2, 3), (3, 2), (37, 1), (15569577209, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_37
      · exact prime_15569577209
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_44090161243087 : Nat.Prime 44090161243087 :=
  pocklington_prime (N := 44090161243087) (a := 3) (R := 1) (L := [(2, 1), (3, 1), (7, 1), (31, 1), (33863411093, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_31
      · exact prime_33863411093
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_68726411321627 : Nat.Prime 68726411321627 :=
  pocklington_prime (N := 68726411321627) (a := 2) (R := 1556671) (L := [(2, 1), (1409, 1), (15667, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_1409
      · exact prime_15667
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_76554648784441 : Nat.Prime 76554648784441 :=
  pocklington_prime (N := 76554648784441) (a := 23) (R := 1) (L := [(2, 3), (3, 2), (5, 1), (199, 1), (1068602021, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_199
      · exact prime_1068602021
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_165909414739109 : Nat.Prime 165909414739109 :=
  pocklington_prime (N := 165909414739109) (a := 2) (R := 1) (L := [(2, 2), (41477353684777, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_41477353684777
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_312753553735781 : Nat.Prime 312753553735781 :=
  pocklington_prime (N := 312753553735781) (a := 2) (R := 1) (L := [(2, 2), (5, 1), (359, 1), (43558990771, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_359
      · exact prime_43558990771
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_649301712182209 : Nat.Prime 649301712182209 :=
  pocklington_prime (N := 649301712182209) (a := 13) (R := 109097) (L := [(2, 6), (3, 4), (73, 1), (15727, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_73
      · exact prime_15727
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_797060382154241 : Nat.Prime 797060382154241 :=
  pocklington_prime (N := 797060382154241) (a := 3) (R := 1) (L := [(2, 9), (5, 1), (113, 1), (2755324883, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_113
      · exact prime_2755324883
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_9936414793317413 : Nat.Prime 9936414793317413 :=
  pocklington_prime (N := 9936414793317413) (a := 2) (R := 1046659) (L := [(2, 2), (31, 1), (241, 1), (491, 1), (647, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_31
      · exact prime_241
      · exact prime_491
      · exact prime_647
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_25405167164356129 : Nat.Prime 25405167164356129 :=
  pocklington_prime (N := 25405167164356129) (a := 7) (R := 88873) (L := [(2, 5), (3, 1), (379, 1), (2089, 1), (3761, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_379
      · exact prime_2089
      · exact prime_3761
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_43702375879584619 : Nat.Prime 43702375879584619 :=
  pocklington_prime (N := 43702375879584619) (a := 2) (R := 1) (L := [(2, 1), (3, 1), (7, 1), (2857, 1), (364204675897, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_2857
      · exact prime_364204675897
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_52016435676012089 : Nat.Prime 52016435676012089 :=
  pocklington_prime (N := 52016435676012089) (a := 3) (R := 39708497) (L := [(2, 3), (17, 1), (47, 1), (223, 1), (919, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_17
      · exact prime_47
      · exact prime_223
      · exact prime_919
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_70875941522114957 : Nat.Prime 70875941522114957 :=
  pocklington_prime (N := 70875941522114957) (a := 2) (R := 1) (L := [(2, 2), (37, 1), (391679, 1), (1222663193, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_37
      · exact prime_391679
      · exact prime_1222663193
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_115978843163158463 : Nat.Prime 115978843163158463 :=
  pocklington_prime (N := 115978843163158463) (a := 5) (R := 1) (L := [(2, 1), (23, 1), (71, 1), (35510974636607, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_23
      · exact prime_71
      · exact prime_35510974636607
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_6912010464887165201 : Nat.Prime 6912010464887165201 :=
  pocklington_prime (N := 6912010464887165201) (a := 13) (R := 2458949) (L := [(2, 4), (5, 2), (17, 1), (31, 1), (223, 1), (59797, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_17
      · exact prime_31
      · exact prime_223
      · exact prime_59797
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_14402030644704405877 : Nat.Prime 14402030644704405877 :=
  pocklington_prime (N := 14402030644704405877) (a := 6) (R := 3007481) (L := [(2, 2), (3, 1), (17, 1), (29, 3), (193, 1), (4987, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_17
      · exact prime_29
      · exact prime_193
      · exact prime_4987
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_18890331057055511701 : Nat.Prime 18890331057055511701 :=
  pocklington_prime (N := 18890331057055511701) (a := 10) (R := 1) (L := [(2, 2), (3, 1), (5, 2), (79, 1), (797060382154241, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_79
      · exact prime_797060382154241
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_381364611866507317969 : Nat.Prime 381364611866507317969 :=
  pocklington_prime (N := 381364611866507317969) (a := 11) (R := 916978591) (L := [(2, 4), (3, 2), (79, 1), (36558773, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_79
      · exact prime_36558773
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_635283689603233836449 : Nat.Prime 635283689603233836449 :=
  pocklington_prime (N := 635283689603233836449) (a := 3) (R := 13074403) (L := [(2, 5), (173, 1), (193, 1), (1481, 1), (30707, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_173
      · exact prime_193
      · exact prime_1481
      · exact prime_30707
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_9444732965601851473921 : Nat.Prime 9444732965601851473921 :=
  pocklington_prime (N := 9444732965601851473921) (a := 11) (R := 68719476735) (L := [(2, 37)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; exact prime_2)
    (by decide +kernel) (by decide +kernel)
private theorem prime_17301770188172462876071 : Nat.Prime 17301770188172462876071 :=
  pocklington_prime (N := 17301770188172462876071) (a := 3) (R := 70504160627) (L := [(2, 1), (3, 1), (5, 1), (11, 1), (743638477, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_11
      · exact prime_743638477
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_44185520789894155033573 : Nat.Prime 44185520789894155033573 :=
  pocklington_prime (N := 44185520789894155033573) (a := 5) (R := 18776372371) (L := [(2, 2), (3, 1), (7, 2), (229, 1), (467, 1), (37423, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_229
      · exact prime_467
      · exact prime_37423
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_142406868765525436670617 : Nat.Prime 142406868765525436670617 :=
  pocklington_prime (N := 142406868765525436670617) (a := 5) (R := 1) (L := [(2, 3), (3, 3), (67, 1), (73, 1), (431, 1), (312753553735781, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_67
      · exact prime_73
      · exact prime_431
      · exact prime_312753553735781
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_604462909806215075725313 : Nat.Prime 604462909806215075725313 :=
  pocklington_prime (N := 604462909806215075725313) (a := 3) (R := 549755813887) (L := [(2, 40)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; exact prime_2)
    (by decide +kernel) (by decide +kernel)
private theorem prime_776729668507005203702993 : Nat.Prime 776729668507005203702993 :=
  pocklington_prime (N := 776729668507005203702993) (a := 3) (R := 1) (L := [(2, 4), (7, 1), (31, 1), (5119, 1), (43702375879584619, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_31
      · exact prime_5119
      · exact prime_43702375879584619
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_4863770008586469148804717 : Nat.Prime 4863770008586469148804717 :=
  pocklington_prime (N := 4863770008586469148804717) (a := 2) (R := 1) (L := [(2, 2), (3, 1), (1321, 1), (47442821, 1), (6467232316973, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_1321
      · exact prime_47442821
      · exact prime_6467232316973
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_139335546032913681584758997 : Nat.Prime 139335546032913681584758997 :=
  pocklington_prime (N := 139335546032913681584758997) (a := 12) (R := 1) (L := [(2, 2), (7, 1), (17, 1), (31, 1), (47, 1), (97, 1), (30137, 1), (68726411321627, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_17
      · exact prime_31
      · exact prime_47
      · exact prime_97
      · exact prime_30137
      · exact prime_68726411321627
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_979593335915791354913977669 : Nat.Prime 979593335915791354913977669 :=
  pocklington_prime (N := 979593335915791354913977669) (a := 6) (R := 1) (L := [(2, 2), (3, 2), (7, 1), (11, 1), (229, 1), (21773, 1), (70875941522114957, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_11
      · exact prime_229
      · exact prime_21773
      · exact prime_70875941522114957
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_1487840558911519281039078769 : Nat.Prime 1487840558911519281039078769 :=
  pocklington_prime (N := 1487840558911519281039078769) (a := 11) (R := 1) (L := [(2, 4), (3, 3), (13, 1), (79, 1), (547, 1), (617, 1), (9936414793317413, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_13
      · exact prime_79
      · exact prime_547
      · exact prime_617
      · exact prime_9936414793317413
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_378791300027089635677652285973 : Nat.Prime 378791300027089635677652285973 :=
  pocklington_prime (N := 378791300027089635677652285973) (a := 6) (R := 2541202380077) (L := [(2, 2), (3, 3), (47, 1), (107, 1), (193, 1), (283, 1), (5024717, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_47
      · exact prime_107
      · exact prime_193
      · exact prime_283
      · exact prime_5024717
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_3387313230643507469385836187821 : Nat.Prime 3387313230643507469385836187821 :=
  pocklington_prime (N := 3387313230643507469385836187821) (a := 3) (R := 1) (L := [(2, 2), (5, 1), (29, 1), (227, 1), (1487, 1), (17301770188172462876071, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_29
      · exact prime_227
      · exact prime_1487
      · exact prime_17301770188172462876071
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_15704900959651293774270521395753 : Nat.Prime 15704900959651293774270521395753 :=
  pocklington_prime (N := 15704900959651293774270521395753) (a := 7) (R := 1) (L := [(2, 3), (3, 1), (23, 1), (67, 1), (1831, 1), (1999651, 1), (115978843163158463, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_23
      · exact prime_67
      · exact prime_1831
      · exact prime_1999651
      · exact prime_115978843163158463
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_18478609113710122023550126425157 : Nat.Prime 18478609113710122023550126425157 :=
  pocklington_prime (N := 18478609113710122023550126425157) (a := 5) (R := 911038126645819) (L := [(2, 2), (3, 2), (29, 1), (37, 1), (73, 1), (1667, 1), (4314913, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_29
      · exact prime_37
      · exact prime_73
      · exact prime_1667
      · exact prime_4314913
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_31493903901362243745084560283751 : Nat.Prime 31493903901362243745084560283751 :=
  pocklington_prime (N := 31493903901362243745084560283751) (a := 3) (R := 5237906129516831) (L := [(2, 1), (3, 2), (5, 4), (534461301013, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_534461301013
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_21535805979875847804128272826013997 : Nat.Prime 21535805979875847804128272826013997 :=
  pocklington_prime (N := 21535805979875847804128272826013997) (a := 5) (R := 2633573185269967) (L := [(2, 2), (3, 7), (13, 1), (181, 1), (229, 1), (25601, 1), (67763, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_13
      · exact prime_181
      · exact prime_229
      · exact prime_25601
      · exact prime_67763
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_25564774360363212740382247547878573 : Nat.Prime 25564774360363212740382247547878573 :=
  pocklington_prime (N := 25564774360363212740382247547878573) (a := 5) (R := 1) (L := [(2, 2), (3, 1), (13, 3), (193, 1), (1033, 1), (4863770008586469148804717, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_13
      · exact prime_193
      · exact prime_1033
      · exact prime_4863770008586469148804717
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_5150313398606574060240971858429891941 : Nat.Prime 5150313398606574060240971858429891941 :=
  pocklington_prime (N := 5150313398606574060240971858429891941) (a := 6) (R := 27500448387413) (L := [(2, 2), (3, 2), (5, 1), (223, 1), (283, 1), (709, 1), (22279, 1), (1043729959, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_223
      · exact prime_283
      · exact prime_709
      · exact prime_22279
      · exact prime_1043729959
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_160424431077002264062096989541127529709 : Nat.Prime 160424431077002264062096989541127529709 :=
  pocklington_prime (N := 160424431077002264062096989541127529709) (a := 2) (R := 1215941700789816239) (L := [(2, 2), (3, 2), (419, 1), (1327, 1), (1323169, 1), (4981441, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_419
      · exact prime_1327
      · exact prime_1323169
      · exact prime_4981441
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_2051578171773176819980341786115542776977 : Nat.Prime 2051578171773176819980341786115542776977 :=
  pocklington_prime (N := 2051578171773176819980341786115542776977) (a := 5) (R := 135905378291239) (L := [(2, 4), (3, 1), (1103, 1), (6466853, 1), (44090161243087, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_1103
      · exact prime_6466853
      · exact prime_44090161243087
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_2408840984250243046611173150925486103064449 : Nat.Prime 2408840984250243046611173150925486103064449 :=
  pocklington_prime (N := 2408840984250243046611173150925486103064449) (a := 11) (R := 1) (L := [(2, 7), (3, 2), (79, 1), (233, 1), (3607, 1), (31493903901362243745084560283751, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_79
      · exact prime_233
      · exact prime_3607
      · exact prime_31493903901362243745084560283751
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_2705981985587527191852752325795076108854553 : Nat.Prime 2705981985587527191852752325795076108854553 :=
  pocklington_prime (N := 2705981985587527191852752325795076108854553) (a := 5) (R := 103604561604653) (L := [(2, 3), (3, 1), (223, 1), (216653, 1), (2174593, 1), (10358269974023, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_223
      · exact prime_216653
      · exact prime_2174593
      · exact prime_10358269974023
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_257041969786299801620663646656146078006601759 : Nat.Prime 257041969786299801620663646656146078006601759 :=
  pocklington_prime (N := 257041969786299801620663646656146078006601759) (a := 13) (R := 1) (L := [(2, 1), (281, 1), (2851, 1), (160424431077002264062096989541127529709, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_281
      · exact prime_2851
      · exact prime_160424431077002264062096989541127529709
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_2099073106303095025303885460879717918033130293 : Nat.Prime 2099073106303095025303885460879717918033130293 :=
  pocklington_prime (N := 2099073106303095025303885460879717918033130293) (a := 3) (R := 1) (L := [(2, 2), (59, 1), (199, 1), (1447, 1), (9118819, 1), (3387313230643507469385836187821, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_59
      · exact prime_199
      · exact prime_1447
      · exact prime_9118819
      · exact prime_3387313230643507469385836187821
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_178325724886188112393573476458482965256782477560753 : Nat.Prime 178325724886188112393573476458482965256782477560753 :=
  pocklington_prime (N := 178325724886188112393573476458482965256782477560753) (a := 3) (R := 348083747019367170367) (L := [(2, 4), (7, 1), (19, 1), (211, 1), (283880827067, 1), (4019204573921, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_19
      · exact prime_211
      · exact prime_283880827067
      · exact prime_4019204573921
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_867988564747274927163124868127898657976489313137639569 : Nat.Prime 867988564747274927163124868127898657976489313137639569 :=
  pocklington_prime (N := 867988564747274927163124868127898657976489313137639569) (a := 11) (R := 1) (L := [(2, 4), (3, 1), (7, 1), (19, 1), (31, 1), (113, 1), (151, 1), (257041969786299801620663646656146078006601759, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_19
      · exact prime_31
      · exact prime_113
      · exact prime_151
      · exact prime_257041969786299801620663646656146078006601759
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_6920400848110359047653995057624941367485834954585997077 : Nat.Prime 6920400848110359047653995057624941367485834954585997077 :=
  pocklington_prime (N := 6920400848110359047653995057624941367485834954585997077) (a := 3) (R := 2028509793035342821) (L := [(2, 2), (7, 1), (137, 1), (211, 1), (165909414739109, 1), (25405167164356129, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_137
      · exact prime_211
      · exact prime_165909414739109
      · exact prime_25405167164356129
    )
    (by decide +kernel) (by decide +kernel)
private theorem prime_1008116715344410461444141839610180239223178503751442552629 : Nat.Prime 1008116715344410461444141839610180239223178503751442552629 :=
  pocklington_prime (N := 1008116715344410461444141839610180239223178503751442552629) (a := 6) (R := 1) (L := [(2, 2), (3, 2), (199, 1), (631, 1), (60293, 1), (1802897, 1), (2051578171773176819980341786115542776977, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_199
      · exact prime_631
      · exact prime_60293
      · exact prime_1802897
      · exact prime_2051578171773176819980341786115542776977
    )
    (by decide +kernel) (by decide +kernel)

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (hL : ∀ r ∈ L, r.Prime) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons r rs ih =>
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hL r (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun s hs => hL s (by simp [hs])) h))

private theorem not_sq_of_between {m s : ℕ} (hlo : s ^ 2 < m) (hhi : m < (s + 1) ^ 2) :
    ∀ n : ℕ, m ≠ n ^ 2 := by
  intro n heq
  rw [heq] at hlo hhi
  have h1 : s < n := by nlinarith
  have h2 : n < s + 1 := by nlinarith
  omega

private def checkPairList (d : ℕ) (P : List ℕ) (S : List (ℕ × ℕ × ℕ)) : Bool :=
  P.all (fun p => P.all (fun q =>
    if decide (773 ≤ p) && decide (p < q) &&
        ((p % 8 == 1 && q % 8 == 5) || (p % 8 == 5 && q % 8 == 1)) &&
        ((p - 1) % (4 * d) == 0) && ((q - 1) % (4 * d) == 0) then
      S.any (fun t => t.1 == p && t.2.1 == q &&
        decide (t.2.2 ^ 2 < p * q - 4) && decide (p * q - 4 < (t.2.2 + 1) ^ 2))
    else true))

private theorem check_case (d : ℕ) (L_facs M_facs : List ℕ) (S : List (ℕ × ℕ × ℕ))
    (hLprod : L_facs.prod = 2 ^ d - 2 ^ ((d + 1) / 2) + 1)
    (hMprod : M_facs.prod = 2 ^ d + 2 ^ ((d + 1) / 2) + 1)
    (hLprime : ∀ r ∈ L_facs, r.Prime)
    (hMprime : ∀ r ∈ M_facs, r.Prime)
    (hpairs : checkPairList d (L_facs ++ M_facs) S = true) :
    ∀ p q n : ℕ, p.Prime → q.Prime → 773 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * d ∣ p - 1 → 4 * d ∣ q - 1 →
      (p ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ p ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) →
      (q ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ q ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 := by
  intro p q n hp hq h773 hlt hmod8 hdp hdq hpa hqa _ hEq
  have hpm : p ∈ L_facs ++ M_facs := by
    rw [List.mem_append]
    rcases hpa with h | h
    · exact Or.inl (prime_mem_factors hp L_facs hLprime (hLprod.symm ▸ h))
    · exact Or.inr (prime_mem_factors hp M_facs hMprime (hMprod.symm ▸ h))
  have hqm : q ∈ L_facs ++ M_facs := by
    rw [List.mem_append]
    rcases hqa with h | h
    · exact Or.inl (prime_mem_factors hq L_facs hLprime (hLprod.symm ▸ h))
    · exact Or.inr (prime_mem_factors hq M_facs hMprime (hMprod.symm ▸ h))
  unfold checkPairList at hpairs
  simp only [List.all_eq_true] at hpairs
  have hcheck := hpairs p hpm q hqm
  have hcond : (decide (773 ≤ p) && decide (p < q) &&
      ((p % 8 == 1 && q % 8 == 5) || (p % 8 == 5 && q % 8 == 1)) &&
      ((p - 1) % (4 * d) == 0) && ((q - 1) % (4 * d) == 0)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨h773, hlt⟩, hmod8⟩, Nat.mod_eq_zero_of_dvd hdp⟩, Nat.mod_eq_zero_of_dvd hdq⟩
  rw [hcond] at hcheck
  simp only [↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
  obtain ⟨t, _, ⟨⟨⟨_, _⟩, hlo⟩, hhi⟩⟩ := hcheck
  exact not_sq_of_between hlo hhi n (by omega)

private theorem case_193 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 773 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 193 ∣ p - 1 → 4 * 193 ∣ q - 1 →
      (p ∣ 2 ^ 193 - 2 ^ ((193 + 1) / 2) + 1 ∨ p ∣ 2 ^ 193 + 2 ^ ((193 + 1) / 2) + 1) →
      (q ∣ 2 ^ 193 - 2 ^ ((193 + 1) / 2) + 1 ∨ q ∣ 2 ^ 193 + 2 ^ ((193 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 193 [773, 635283689603233836449, 25564774360363212740382247547878573] [5, 3089, 148997, 14402030644704405877, 378791300027089635677652285973] [(773, 635283689603233836449, 700766931342), (773, 3089, 1545), (635283689603233836449, 25564774360363212740382247547878573, 4029998037161518777922257836), (635283689603233836449, 378791300027089635677652285973, 15512573438047441934044373), (3089, 25564774360363212740382247547878573, 8886483443925497133), (3089, 148997, 21453), (3089, 14402030644704405877, 210921484589), (3089, 378791300027089635677652285973, 34206524608379610), (148997, 635283689603233836449, 9729098822594), (14402030644704405877, 635283689603233836449, 95652366231822281452)]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact prime_773
      · exact prime_635283689603233836449
      · exact prime_25564774360363212740382247547878573
    )
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_3089
      · exact prime_148997
      · exact prime_14402030644704405877
      · exact prime_378791300027089635677652285973
    )
    (by decide +kernel)
private theorem case_199 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 773 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 199 ∣ p - 1 → 4 * 199 ∣ q - 1 →
      (p ∣ 2 ^ 199 - 2 ^ ((199 + 1) / 2) + 1 ∨ p ∣ 2 ^ 199 + 2 ^ ((199 + 1) / 2) + 1) →
      (q ∣ 2 ^ 199 - 2 ^ ((199 + 1) / 2) + 1 ∨ q ∣ 2 ^ 199 + 2 ^ ((199 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 199 [797, 1008116715344410461444141839610180239223178503751442552629] [5, 76554648784441, 2099073106303095025303885460879717918033130293] [(797, 76554648784441, 247010232), (76554648784441, 1008116715344410461444141839610180239223178503751442552629, 277805725421409603360896329934067965), (76554648784441, 2099073106303095025303885460879717918033130293, 400866317400076689898262082511)]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact prime_797
      · exact prime_1008116715344410461444141839610180239223178503751442552629
    )
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact prime_5
      · exact prime_76554648784441
      · exact prime_2099073106303095025303885460879717918033130293
    )
    (by decide +kernel)
private theorem case_201 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 773 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 201 ∣ p - 1 → 4 * 201 ∣ q - 1 →
      (p ∣ 2 ^ 201 - 2 ^ ((201 + 1) / 2) + 1 ∨ p ∣ 2 ^ 201 + 2 ^ ((201 + 1) / 2) + 1) →
      (q ∣ 2 ^ 201 - 2 ^ ((201 + 1) / 2) + 1 ∨ q ∣ 2 ^ 201 + 2 ^ ((201 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 201 [13, 3217, 192961, 15152453, 214473433, 71848008781, 175132692529, 9739278030221] [5, 269, 10453, 132661, 42875177, 2559066073, 15704900959651293774270521395753] [(3217, 71848008781, 15203126), (3217, 10453, 5798), (3217, 132661, 20658), (192961, 71848008781, 117744909), (214473433, 71848008781, 3925492210), (71848008781, 175132692529, 112173683324), (71848008781, 15704900959651293774270521395753, 1062245669350438670825), (10453, 192961, 44911), (10453, 214473433, 1497294), (10453, 175132692529, 42786236), (10453, 2559066073, 5172032), (10453, 15704900959651293774270521395753, 405170741455050001), (132661, 192961, 159994), (132661, 214473433, 5334066), (132661, 175132692529, 152424663), (132661, 2559066073, 18425207), (132661, 15704900959651293774270521395753, 1443408419751076650), (2559066073, 71848008781, 13559638700)]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_13
      · exact prime_3217
      · exact prime_192961
      · exact prime_15152453
      · exact prime_214473433
      · exact prime_71848008781
      · exact prime_175132692529
      · exact prime_9739278030221
    )
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_269
      · exact prime_10453
      · exact prime_132661
      · exact prime_42875177
      · exact prime_2559066073
      · exact prime_15704900959651293774270521395753
    )
    (by decide +kernel)
private theorem case_211 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 773 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 211 ∣ p - 1 → 4 * 211 ∣ q - 1 →
      (p ∣ 2 ^ 211 - 2 ^ ((211 + 1) / 2) + 1 ∨ p ∣ 2 ^ 211 + 2 ^ ((211 + 1) / 2) + 1) →
      (q ∣ 2 ^ 211 - 2 ^ ((211 + 1) / 2) + 1 ∨ q ∣ 2 ^ 211 + 2 ^ ((211 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 211 [5, 95110361, 6920400848110359047653995057624941367485834954585997077] [18455044087121, 178325724886188112393573476458482965256782477560753] [(95110361, 6920400848110359047653995057624941367485834954585997077, 25655444313604908153488773280727), (18455044087121, 6920400848110359047653995057624941367485834954585997077, 11301163778674576635801946543444946), (178325724886188112393573476458482965256782477560753, 6920400848110359047653995057624941367485834954585997077, 35129553053551233213797492154034831624056130509101640)]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact prime_5
      · exact prime_95110361
      · exact prime_6920400848110359047653995057624941367485834954585997077
    )
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact prime_18455044087121
      · exact prime_178325724886188112393573476458482965256782477560753
    )
    (by decide +kernel)
private theorem case_217 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 773 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 217 ∣ p - 1 → 4 * 217 ∣ q - 1 →
      (p ∣ 2 ^ 217 - 2 ^ ((217 + 1) / 2) + 1 ∨ p ∣ 2 ^ 217 + 2 ^ ((217 + 1) / 2) + 1) →
      (q ∣ 2 ^ 217 - 2 ^ ((217 + 1) / 2) + 1 ∨ q ∣ 2 ^ 217 + 2 ^ ((217 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 217 [113, 5581, 384773, 867988564747274927163124868127898657976489313137639569] [5, 29, 8681, 31249, 49477, 776729668507005203702993, 139335546032913681584758997] [(8681, 49477, 20724), (8681, 139335546032913681584758997, 1099805380561362), (31249, 49477, 39320), (31249, 139335546032913681584758997, 2086647185794119), (49477, 867988564747274927163124868127898657976489313137639569, 207232888842483015682028948483), (49477, 776729668507005203702993, 196036358384665), (776729668507005203702993, 139335546032913681584758997, 10403175115386052553933371), (139335546032913681584758997, 867988564747274927163124868127898657976489313137639569, 10997347890259114796795833162912316634631)]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact prime_113
      · exact prime_5581
      · exact prime_384773
      · exact prime_867988564747274927163124868127898657976489313137639569
    )
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_29
      · exact prime_8681
      · exact prime_31249
      · exact prime_49477
      · exact prime_776729668507005203702993
      · exact prime_139335546032913681584758997
    )
    (by decide +kernel)
private theorem case_219 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 773 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 219 ∣ p - 1 → 4 * 219 ∣ q - 1 →
      (p ∣ 2 ^ 219 - 2 ^ ((219 + 1) / 2) + 1 ∨ p ∣ 2 ^ 219 + 2 ^ ((219 + 1) / 2) + 1) →
      (q ∣ 2 ^ 219 - 2 ^ ((219 + 1) / 2) + 1 ∨ q ∣ 2 ^ 219 + 2 ^ ((219 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 219 [5, 293, 877, 9929, 1013533, 704710824913, 649301712182209, 142406868765525436670617] [13, 371335727233, 9444732965601851473921, 18478609113710122023550126425157] [(877, 704710824913, 24860237), (877, 649301712182209, 754610894), (877, 142406868765525436670617, 11175456317634), (877, 371335727233, 18046091), (877, 9444732965601851473921, 2878025505591), (1013533, 704710824913, 845131750), (1013533, 649301712182209, 25653239800), (1013533, 142406868765525436670617, 379913228146282), (1013533, 371335727233, 613482692), (1013533, 9444732965601851473921, 97839401760361), (704710824913, 18478609113710122023550126425157, 3608611349503786603249), (649301712182209, 18478609113710122023550126425157, 109536261284917670817894), (142406868765525436670617, 18478609113710122023550126425157, 1622183979401091128933318666), (371335727233, 18478609113710122023550126425157, 2619497614714296652888), (9444732965601851473921, 18478609113710122023550126425157, 417762526628141697738742193)]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_293
      · exact prime_877
      · exact prime_9929
      · exact prime_1013533
      · exact prime_704710824913
      · exact prime_649301712182209
      · exact prime_142406868765525436670617
    )
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact prime_13
      · exact prime_371335727233
      · exact prime_9444732965601851473921
      · exact prime_18478609113710122023550126425157
    )
    (by decide +kernel)
private theorem case_223 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 773 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 223 ∣ p - 1 → 4 * 223 ∣ q - 1 →
      (p ∣ 2 ^ 223 - 2 ^ ((223 + 1) / 2) + 1 ∨ p ∣ 2 ^ 223 + 2 ^ ((223 + 1) / 2) + 1) →
      (q ∣ 2 ^ 223 - 2 ^ ((223 + 1) / 2) + 1 ∨ q ∣ 2 ^ 223 + 2 ^ ((223 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 223 [95768689, 52016435676012089, 2705981985587527191852752325795076108854553] [5, 11597, 6530333, 6912010464887165201, 5150313398606574060240971858429891941] [(95768689, 5150313398606574060240971858429891941, 22208979312964520489300), (52016435676012089, 5150313398606574060240971858429891941, 517591485256396069487301816), (11597, 95768689, 1053864), (11597, 52016435676012089, 24560834768), (11597, 2705981985587527191852752325795076108854553, 177147602543355220096858), (11597, 6912010464887165201, 283122915641), (6530333, 95768689, 25008027), (6530333, 52016435676012089, 582824713303), (6530333, 2705981985587527191852752325795076108854553, 4203684509794681679062447), (6530333, 6912010464887165201, 6718461880162), (6912010464887165201, 5150313398606574060240971858429891941, 5966491440421013605349872569), (5150313398606574060240971858429891941, 2705981985587527191852752325795076108854553, 3733182995348535372655074360049364299575)]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact prime_95768689
      · exact prime_52016435676012089
      · exact prime_2705981985587527191852752325795076108854553
    )
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_11597
      · exact prime_6530333
      · exact prime_6912010464887165201
      · exact prime_5150313398606574060240971858429891941
    )
    (by decide +kernel)
private theorem case_229 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 773 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 229 ∣ p - 1 → 4 * 229 ∣ q - 1 →
      (p ∣ 2 ^ 229 - 2 ^ ((229 + 1) / 2) + 1 ∨ p ∣ 2 ^ 229 + 2 ^ ((229 + 1) / 2) + 1) →
      (q ∣ 2 ^ 229 - 2 ^ ((229 + 1) / 2) + 1 ∨ q ∣ 2 ^ 229 + 2 ^ ((229 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 229 [5, 2749, 5523481, 84948746297, 6211454306149, 21535805979875847804128272826013997] [602633653, 33074236421, 44185520789894155033573, 979593335915791354913977669] [(2749, 5523481, 123223), (2749, 84948746297, 15281495), (5523481, 6211454306149, 5857375678), (5523481, 21535805979875847804128272826013997, 344895078465220532211), (5523481, 602633653, 57694328), (5523481, 33074236421, 427416560), (5523481, 44185520789894155033573, 494022149865859), (5523481, 979593335915791354913977669, 73557903577096942), (84948746297, 6211454306149, 726398827083), (84948746297, 21535805979875847804128272826013997, 42771950136577697112444), (84948746297, 44185520789894155033573, 61265851790222729), (84948746297, 979593335915791354913977669, 9122237980174736592), (602633653, 84948746297, 7154926505), (33074236421, 84948746297, 53005800802)]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_2749
      · exact prime_5523481
      · exact prime_84948746297
      · exact prime_6211454306149
      · exact prime_21535805979875847804128272826013997
    )
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact prime_602633653
      · exact prime_33074236421
      · exact prime_44185520789894155033573
      · exact prime_979593335915791354913977669
    )
    (by decide +kernel)
private theorem case_237 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 773 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 237 ∣ p - 1 → 4 * 237 ∣ q - 1 →
      (p ∣ 2 ^ 237 - 2 ^ ((237 + 1) / 2) + 1 ∨ p ∣ 2 ^ 237 + 2 ^ ((237 + 1) / 2) + 1) →
      (q ∣ 2 ^ 237 - 2 ^ ((237 + 1) / 2) + 1 ∨ q ∣ 2 ^ 237 + 2 ^ ((237 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 237 [5, 317, 151681, 381364611866507317969, 2408840984250243046611173150925486103064449] [13, 18890331057055511701, 604462909806215075725313, 1487840558911519281039078769] [(151681, 18890331057055511701, 1692720976731), (18890331057055511701, 381364611866507317969, 84876992003745067479), (18890331057055511701, 2408840984250243046611173150925486103064449, 6745650721486440328284747236939), (18890331057055511701, 1487840558911519281039078769, 167647847340647661982405)]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_317
      · exact prime_151681
      · exact prime_381364611866507317969
      · exact prime_2408840984250243046611173150925486103064449
    )
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact prime_13
      · exact prime_18890331057055511701
      · exact prime_604462909806215075725313
      · exact prime_1487840558911519281039078769
    )
    (by decide +kernel)

private def badPrimes : List ℕ := [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239]

private def admCheck (d : ℕ) : Bool :=
  decide (192 < d) && d % 2 == 1 && d % 9 != 0 && badPrimes.all (fun r => d % r != 0)

private theorem badPrimes_prop : ∀ r ∈ badPrimes, r.Prime ∧ r ≠ 3 ∧ r % 3 ≠ 1 := by
  decide +kernel

private theorem admCheck_cover :
    ∀ j : Fin 241, admCheck j.val = true → j.val ∈ ([193, 199, 201, 211, 217, 219, 223, 229, 237] : List ℕ) := by
  decide +kernel

private theorem admissible_range {d : ℕ} (hlo : 192 < d) (hhi : d ≤ 240)
    (hdodd : d % 2 = 1) (hnot9 : ¬ 9 ∣ d)
    (hprim3 : ∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) :
    d ∈ ([193, 199, 201, 211, 217, 219, 223, 229, 237] : List ℕ) := by
  have hok : admCheck d = true := by
    unfold admCheck
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true]
    refine ⟨⟨⟨hlo, hdodd⟩, fun h9 => hnot9 (Nat.dvd_of_mod_eq_zero h9)⟩, ?_⟩
    intro r hr hdiv
    have ⟨hrp, hr3, hrmod⟩ := badPrimes_prop r hr
    rcases hprim3 r hrp (Nat.dvd_of_mod_eq_zero hdiv) with h | h
    · exact hr3 h
    · exact hrmod h
  exact admCheck_cover ⟨d, by omega⟩ hok

end OMA.P_mo_239499_R2_H1_R2_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R2_H1_R2_H2_R1_H3_R1.H1 := by
  intro d hlo hhi hdodd hnot9 hprim3
  have hmem := OMA.P_mo_239499_R2_H1_R2_H2_R1_H3_R1_H1.admissible_range hlo hhi hdodd hnot9 hprim3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_mo_239499_R2_H1_R2_H2_R1_H3_R1_H1.case_193
  · exact OMA.P_mo_239499_R2_H1_R2_H2_R1_H3_R1_H1.case_199
  · exact OMA.P_mo_239499_R2_H1_R2_H2_R1_H3_R1_H1.case_201
  · exact OMA.P_mo_239499_R2_H1_R2_H2_R1_H3_R1_H1.case_211
  · exact OMA.P_mo_239499_R2_H1_R2_H2_R1_H3_R1_H1.case_217
  · exact OMA.P_mo_239499_R2_H1_R2_H2_R1_H3_R1_H1.case_219
  · exact OMA.P_mo_239499_R2_H1_R2_H2_R1_H3_R1_H1.case_223
  · exact OMA.P_mo_239499_R2_H1_R2_H2_R1_H3_R1_H1.case_229
  · exact OMA.P_mo_239499_R2_H1_R2_H2_R1_H3_R1_H1.case_237

