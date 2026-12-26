import OMAReductions.R_mo_239499_R2_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_239499_R2_H1_R2_H1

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
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_163 : Nat.Prime 163 := by norm_num
private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_223 : Nat.Prime 223 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_509 : Nat.Prime 509 := by norm_num
private theorem prime_557 : Nat.Prime 557 := by norm_num
private theorem prime_577 : Nat.Prime 577 := by norm_num
private theorem prime_593 : Nat.Prime 593 := by norm_num
private theorem prime_677 : Nat.Prime 677 := by norm_num
private theorem prime_727 : Nat.Prime 727 := by norm_num
private theorem prime_733 : Nat.Prime 733 := by norm_num
private theorem prime_739 : Nat.Prime 739 := by norm_num
private theorem prime_929 : Nat.Prime 929 := by norm_num
private theorem prime_971 : Nat.Prime 971 := by norm_num
private theorem prime_1049 : Nat.Prime 1049 := by norm_num
private theorem prime_1093 : Nat.Prime 1093 := by norm_num
private theorem prime_1249 : Nat.Prime 1249 := by norm_num
private theorem prime_1381 : Nat.Prime 1381 := by norm_num
private theorem prime_1429 : Nat.Prime 1429 := by norm_num
private theorem prime_1483 : Nat.Prime 1483 := by norm_num
private theorem prime_1543 : Nat.Prime 1543 := by norm_num
private theorem prime_1597 : Nat.Prime 1597 := by norm_num
private theorem prime_1613 : Nat.Prime 1613 := by norm_num
private theorem prime_1709 : Nat.Prime 1709 := by norm_num
private theorem prime_2089 : Nat.Prime 2089 := by norm_num
private theorem prime_2129 : Nat.Prime 2129 := by norm_num
private theorem prime_2239 : Nat.Prime 2239 := by norm_num
private theorem prime_2371 : Nat.Prime 2371 := by norm_num
private theorem prime_2539 : Nat.Prime 2539 := by norm_num
private theorem prime_2621 : Nat.Prime 2621 := by norm_num
private theorem prime_2741 : Nat.Prime 2741 := by norm_num
private theorem prime_2753 : Nat.Prime 2753 := by norm_num
private theorem prime_2801 : Nat.Prime 2801 := by norm_num
private theorem prime_2953 : Nat.Prime 2953 := by norm_num
private theorem prime_3109 : Nat.Prime 3109 := by norm_num
private theorem prime_3121 : Nat.Prime 3121 := by norm_num
private theorem prime_3617 : Nat.Prime 3617 := by norm_num
private theorem prime_3631 : Nat.Prime 3631 := by norm_num
private theorem prime_3691 : Nat.Prime 3691 := by norm_num
private theorem prime_3881 : Nat.Prime 3881 := by norm_num
private theorem prime_3947 : Nat.Prime 3947 := by norm_num
private theorem prime_4027 : Nat.Prime 4027 := by norm_num
private theorem prime_4657 : Nat.Prime 4657 := by norm_num
private theorem prime_4733 : Nat.Prime 4733 := by norm_num
private theorem prime_5419 : Nat.Prime 5419 := by norm_num
private theorem prime_5569 : Nat.Prime 5569 := by norm_num
private theorem prime_5581 : Nat.Prime 5581 := by norm_num
private theorem prime_5659 : Nat.Prime 5659 := by norm_num
private theorem prime_5669 : Nat.Prime 5669 := by norm_num
private theorem prime_5821 : Nat.Prime 5821 := by norm_num
private theorem prime_8681 : Nat.Prime 8681 := by norm_num
private theorem prime_9929 : Nat.Prime 9929 := by norm_num

private theorem prime_12503 : Nat.Prime 12503 :=
  pocklington_prime (N := 12503) (a := 5) (R := 47) (L := [(2, 1), (7, 1), (19, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_19)
    (by decide +kernel) (by decide +kernel)
private theorem prime_12973 : Nat.Prime 12973 :=
  pocklington_prime (N := 12973) (a := 14) (R := 47) (L := [(2, 2), (3, 1), (23, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_23)
    (by decide +kernel) (by decide +kernel)
private theorem prime_14449 : Nat.Prime 14449 :=
  pocklington_prime (N := 14449) (a := 22) (R := 43) (L := [(2, 4), (3, 1), (7, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7)
    (by decide +kernel) (by decide +kernel)
private theorem prime_14831 : Nat.Prime 14831 :=
  pocklington_prime (N := 14831) (a := 11) (R := 1) (L := [(2, 1), (5, 1), (1483, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_1483)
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
      · exact prime_2621)
    (by decide +kernel) (by decide +kernel)
private theorem prime_16301 : Nat.Prime 16301 :=
  pocklington_prime (N := 16301) (a := 2) (R := 1) (L := [(2, 2), (5, 2), (163, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_163)
    (by decide +kernel) (by decide +kernel)
private theorem prime_16519 : Nat.Prime 16519 :=
  pocklington_prime (N := 16519) (a := 3) (R := 1) (L := [(2, 1), (3, 1), (2753, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_2753)
    (by decide +kernel) (by decide +kernel)
private theorem prime_17029 : Nat.Prime 17029 :=
  pocklington_prime (N := 17029) (a := 10) (R := 43) (L := [(2, 2), (3, 2), (11, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_11)
    (by decide +kernel) (by decide +kernel)
private theorem prime_18797 : Nat.Prime 18797 :=
  pocklington_prime (N := 18797) (a := 3) (R := 127) (L := [(2, 2), (37, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_37)
    (by decide +kernel) (by decide +kernel)
private theorem prime_21841 : Nat.Prime 21841 :=
  pocklington_prime (N := 21841) (a := 11) (R := 91) (L := [(2, 4), (3, 1), (5, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5)
    (by decide +kernel) (by decide +kernel)
private theorem prime_22277 : Nat.Prime 22277 :=
  pocklington_prime (N := 22277) (a := 2) (R := 1) (L := [(2, 2), (5569, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_5569)
    (by decide +kernel) (by decide +kernel)
private theorem prime_25391 : Nat.Prime 25391 :=
  pocklington_prime (N := 25391) (a := 7) (R := 1) (L := [(2, 1), (5, 1), (2539, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_2539)
    (by decide +kernel) (by decide +kernel)
private theorem prime_26417 : Nat.Prime 26417 :=
  pocklington_prime (N := 26417) (a := 3) (R := 127) (L := [(2, 4), (13, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_13)
    (by decide +kernel) (by decide +kernel)
private theorem prime_32603 : Nat.Prime 32603 :=
  pocklington_prime (N := 32603) (a := 2) (R := 1) (L := [(2, 1), (16301, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_16301)
    (by decide +kernel) (by decide +kernel)
private theorem prime_39367 : Nat.Prime 39367 :=
  pocklington_prime (N := 39367) (a := 3) (R := 81) (L := [(2, 1), (3, 5)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_3)
    (by decide +kernel) (by decide +kernel)
private theorem prime_39937 : Nat.Prime 39937 :=
  pocklington_prime (N := 39937) (a := 5) (R := 156) (L := [(2, 8)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; exact prime_2)
    (by decide +kernel) (by decide +kernel)
private theorem prime_41201 : Nat.Prime 41201 :=
  pocklington_prime (N := 41201) (a := 3) (R := 103) (L := [(2, 4), (5, 2)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_5)
    (by decide +kernel) (by decide +kernel)
private theorem prime_46957 : Nat.Prime 46957 :=
  pocklington_prime (N := 46957) (a := 5) (R := 43) (L := [(2, 2), (3, 1), (7, 1), (13, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_13)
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
      · exact prime_19)
    (by decide +kernel) (by decide +kernel)
private theorem prime_65699 : Nat.Prime 65699 :=
  pocklington_prime (N := 65699) (a := 2) (R := 1) (L := [(2, 1), (107, 1), (307, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_107
      · exact prime_307)
    (by decide +kernel) (by decide +kernel)
private theorem prime_78941 : Nat.Prime 78941 :=
  pocklington_prime (N := 78941) (a := 2) (R := 1) (L := [(2, 2), (5, 1), (3947, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_3947)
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
      · exact prime_349)
    (by decide +kernel) (by decide +kernel)
private theorem prime_101653 : Nat.Prime 101653 :=
  pocklington_prime (N := 101653) (a := 5) (R := 197) (L := [(2, 2), (3, 1), (43, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_43)
    (by decide +kernel) (by decide +kernel)
private theorem prime_101863 : Nat.Prime 101863 :=
  pocklington_prime (N := 101863) (a := 3) (R := 1) (L := [(2, 1), (3, 2), (5659, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5659)
    (by decide +kernel) (by decide +kernel)
private theorem prime_109717 : Nat.Prime 109717 :=
  pocklington_prime (N := 109717) (a := 5) (R := 223) (L := [(2, 2), (3, 1), (41, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_41)
    (by decide +kernel) (by decide +kernel)
private theorem prime_131101 : Nat.Prime 131101 :=
  pocklington_prime (N := 131101) (a := 17) (R := 23) (L := [(2, 2), (3, 1), (5, 2), (19, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_19)
    (by decide +kernel) (by decide +kernel)
private theorem prime_160969 : Nat.Prime 160969 :=
  pocklington_prime (N := 160969) (a := 11) (R := 353) (L := [(2, 3), (3, 1), (19, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_19)
    (by decide +kernel) (by decide +kernel)
private theorem prime_162917 : Nat.Prime 162917 :=
  pocklington_prime (N := 162917) (a := 2) (R := 241) (L := [(2, 2), (13, 2)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_13)
    (by decide +kernel) (by decide +kernel)
private theorem prime_185243 : Nat.Prime 185243 :=
  pocklington_prime (N := 185243) (a := 2) (R := 1) (L := [(2, 1), (23, 1), (4027, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_23
      · exact prime_4027)
    (by decide +kernel) (by decide +kernel)
private theorem prime_210599 : Nat.Prime 210599 :=
  pocklington_prime (N := 210599) (a := 7) (R := 1) (L := [(2, 1), (29, 1), (3631, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_29
      · exact prime_3631)
    (by decide +kernel) (by decide +kernel)
private theorem prime_281651 : Nat.Prime 281651 :=
  pocklington_prime (N := 281651) (a := 6) (R := 131) (L := [(2, 1), (5, 2), (43, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_43)
    (by decide +kernel) (by decide +kernel)
private theorem prime_302663 : Nat.Prime 302663 :=
  pocklington_prime (N := 302663) (a := 5) (R := 1) (L := [(2, 1), (41, 1), (3691, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_41
      · exact prime_3691)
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
      · exact prime_31)
    (by decide +kernel) (by decide +kernel)
private theorem prime_442243 : Nat.Prime 442243 :=
  pocklington_prime (N := 442243) (a := 5) (R := 311) (L := [(2, 1), (3, 2), (79, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_79)
    (by decide +kernel) (by decide +kernel)
private theorem prime_500177 : Nat.Prime 500177 :=
  pocklington_prime (N := 500177) (a := 3) (R := 1) (L := [(2, 4), (43, 1), (727, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_43
      · exact prime_727)
    (by decide +kernel) (by decide +kernel)
private theorem prime_506797 : Nat.Prime 506797 :=
  pocklington_prime (N := 506797) (a := 2) (R := 269) (L := [(2, 2), (3, 1), (157, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_157)
    (by decide +kernel) (by decide +kernel)
private theorem prime_525313 : Nat.Prime 525313 :=
  pocklington_prime (N := 525313) (a := 5) (R := 513) (L := [(2, 10)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; exact prime_2)
    (by decide +kernel) (by decide +kernel)
private theorem prime_540961 : Nat.Prime 540961 :=
  pocklington_prime (N := 540961) (a := 13) (R := 161) (L := [(2, 5), (3, 1), (5, 1), (7, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_7)
    (by decide +kernel) (by decide +kernel)
private theorem prime_631529 : Nat.Prime 631529 :=
  pocklington_prime (N := 631529) (a := 3) (R := 1) (L := [(2, 3), (78941, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_78941)
    (by decide +kernel) (by decide +kernel)
private theorem prime_635263 : Nat.Prime 635263 :=
  pocklington_prime (N := 635263) (a := 5) (R := 443) (L := [(2, 1), (3, 1), (239, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_239)
    (by decide +kernel) (by decide +kernel)
private theorem prime_658303 : Nat.Prime 658303 :=
  pocklington_prime (N := 658303) (a := 6) (R := 1) (L := [(2, 1), (3, 1), (109717, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_109717)
    (by decide +kernel) (by decide +kernel)
private theorem prime_855739 : Nat.Prime 855739 :=
  pocklington_prime (N := 855739) (a := 2) (R := 53) (L := [(2, 1), (3, 3), (13, 1), (23, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_13
      · exact prime_23)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1066133 : Nat.Prime 1066133 :=
  pocklington_prime (N := 1066133) (a := 2) (R := 1) (L := [(2, 2), (193, 1), (1381, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_193
      · exact prime_1381)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1408349 : Nat.Prime 1408349 :=
  pocklington_prime (N := 1408349) (a := 3) (R := 149) (L := [(2, 2), (17, 1), (139, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_17
      · exact prime_139)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1574681 : Nat.Prime 1574681 :=
  pocklington_prime (N := 1574681) (a := 3) (R := 1) (L := [(2, 3), (5, 1), (39367, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_39367)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1916977 : Nat.Prime 1916977 :=
  pocklington_prime (N := 1916977) (a := 7) (R := 1) (L := [(2, 4), (3, 1), (39937, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_39937)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3456749 : Nat.Prime 3456749 :=
  pocklington_prime (N := 3456749) (a := 3) (R := 457) (L := [(2, 2), (31, 1), (61, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_31
      · exact prime_61)
    (by decide +kernel) (by decide +kernel)
private theorem prime_5690317 : Nat.Prime 5690317 :=
  pocklington_prime (N := 5690317) (a := 2) (R := 1) (L := [(2, 2), (3, 1), (173, 1), (2741, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_173
      · exact prime_2741)
    (by decide +kernel) (by decide +kernel)
private theorem prime_6396799 : Nat.Prime 6396799 :=
  pocklington_prime (N := 6396799) (a := 3) (R := 1) (L := [(2, 1), (3, 1), (1066133, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_1066133)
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
      · exact prime_67)
    (by decide +kernel) (by decide +kernel)
private theorem prime_15767761 : Nat.Prime 15767761 :=
  pocklington_prime (N := 15767761) (a := 19) (R := 1) (L := [(2, 4), (3, 1), (5, 1), (65699, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_65699)
    (by decide +kernel) (by decide +kernel)
private theorem prime_17325013 : Nat.Prime 17325013 :=
  pocklington_prime (N := 17325013) (a := 7) (R := 131) (L := [(2, 2), (3, 1), (103, 1), (107, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_103
      · exact prime_107)
    (by decide +kernel) (by decide +kernel)
private theorem prime_32575469 : Nat.Prime 32575469 :=
  pocklington_prime (N := 32575469) (a := 2) (R := 1) (L := [(2, 2), (17, 1), (29, 1), (16519, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_17
      · exact prime_29
      · exact prime_16519)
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
      · exact prime_12503)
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
      · exact prime_67)
    (by decide +kernel) (by decide +kernel)
private theorem prime_53090113 : Nat.Prime 53090113 :=
  pocklington_prime (N := 53090113) (a := 5) (R := 2447) (L := [(2, 6), (3, 1), (113, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_113)
    (by decide +kernel) (by decide +kernel)
private theorem prime_72118729 : Nat.Prime 72118729 :=
  pocklington_prime (N := 72118729) (a := 13) (R := 239) (L := [(2, 3), (3, 3), (11, 1), (127, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_11
      · exact prime_127)
    (by decide +kernel) (by decide +kernel)
private theorem prime_140385293 : Nat.Prime 140385293 :=
  pocklington_prime (N := 140385293) (a := 3) (R := 2683) (L := [(2, 2), (103, 1), (127, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_103
      · exact prime_127)
    (by decide +kernel) (by decide +kernel)
private theorem prime_184481113 : Nat.Prime 184481113 :=
  pocklington_prime (N := 184481113) (a := 15) (R := 2503) (L := [(2, 3), (3, 1), (37, 1), (83, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_37
      · exact prime_83)
    (by decide +kernel) (by decide +kernel)
private theorem prime_231769777 : Nat.Prime 231769777 :=
  pocklington_prime (N := 231769777) (a := 5) (R := 181) (L := [(2, 4), (3, 1), (7, 1), (37, 1), (103, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_37
      · exact prime_103)
    (by decide +kernel) (by decide +kernel)
private theorem prime_311570027 : Nat.Prime 311570027 :=
  pocklington_prime (N := 311570027) (a := 2) (R := 1163) (L := [(2, 1), (29, 1), (31, 1), (149, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_29
      · exact prime_31
      · exact prime_149)
    (by decide +kernel) (by decide +kernel)
private theorem prime_520379897 : Nat.Prime 520379897 :=
  pocklington_prime (N := 520379897) (a := 3) (R := 1) (L := [(2, 3), (103, 1), (631529, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_103
      · exact prime_631529)
    (by decide +kernel) (by decide +kernel)
private theorem prime_530901131 : Nat.Prime 530901131 :=
  pocklington_prime (N := 530901131) (a := 2) (R := 1) (L := [(2, 1), (5, 1), (53090113, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_53090113)
    (by decide +kernel) (by decide +kernel)
private theorem prime_568210697 : Nat.Prime 568210697 :=
  pocklington_prime (N := 568210697) (a := 3) (R := 1) (L := [(2, 3), (83, 1), (855739, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_83
      · exact prime_855739)
    (by decide +kernel) (by decide +kernel)
private theorem prime_666184021 : Nat.Prime 666184021 :=
  pocklington_prime (N := 666184021) (a := 7) (R := 1) (L := [(2, 2), (3, 1), (5, 1), (109, 1), (101863, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_109
      · exact prime_101863)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1061802263 : Nat.Prime 1061802263 :=
  pocklington_prime (N := 1061802263) (a := 5) (R := 1) (L := [(2, 1), (530901131, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_530901131)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1398316729 : Nat.Prime 1398316729 :=
  pocklington_prime (N := 1398316729) (a := 7) (R := 1) (L := [(2, 3), (3, 1), (37, 1), (1574681, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_37
      · exact prime_1574681)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1715373901 : Nat.Prime 1715373901 :=
  pocklington_prime (N := 1715373901) (a := 2) (R := 18871) (L := [(2, 2), (3, 2), (5, 2), (101, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_101)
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
      · exact prime_83761)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3555339061 : Nat.Prime 3555339061 :=
  pocklington_prime (N := 3555339061) (a := 6) (R := 13289) (L := [(2, 2), (3, 1), (5, 1), (7, 3), (13, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_7
      · exact prime_13)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4345052821 : Nat.Prime 4345052821 :=
  pocklington_prime (N := 4345052821) (a := 6) (R := 1979) (L := [(2, 2), (3, 1), (5, 1), (23, 1), (37, 1), (43, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_23
      · exact prime_37
      · exact prime_43)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4959325597 : Nat.Prime 4959325597 :=
  pocklington_prime (N := 4959325597) (a := 6) (R := 1) (L := [(2, 2), (3, 1), (23, 1), (97, 1), (185243, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_23
      · exact prime_97
      · exact prime_185243)
    (by decide +kernel) (by decide +kernel)
private theorem prime_15736774913 : Nat.Prime 15736774913 :=
  pocklington_prime (N := 15736774913) (a := 3) (R := 1) (L := [(2, 8), (139, 1), (442243, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_139
      · exact prime_442243)
    (by decide +kernel) (by decide +kernel)
private theorem prime_19707683773 : Nat.Prime 19707683773 :=
  pocklington_prime (N := 19707683773) (a := 5) (R := 1) (L := [(2, 2), (3, 1), (7, 3), (17, 1), (281651, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_17
      · exact prime_281651)
    (by decide +kernel) (by decide +kernel)
private theorem prime_22754797097 : Nat.Prime 22754797097 :=
  pocklington_prime (N := 22754797097) (a := 3) (R := 127681) (L := [(2, 3), (22277, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_22277)
    (by decide +kernel) (by decide +kernel)
private theorem prime_46531191151 : Nat.Prime 46531191151 :=
  pocklington_prime (N := 46531191151) (a := 6) (R := 51521) (L := [(2, 1), (3, 4), (5, 2), (223, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_223)
    (by decide +kernel) (by decide +kernel)
private theorem prime_275415303169 : Nat.Prime 275415303169 :=
  pocklington_prime (N := 275415303169) (a := 7) (R := 174763) (L := [(2, 10), (3, 4), (19, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_19)
    (by decide +kernel) (by decide +kernel)
private theorem prime_368140581013 : Nat.Prime 368140581013 :=
  pocklington_prime (N := 368140581013) (a := 6) (R := 38767) (L := [(2, 2), (3, 1), (61, 1), (12973, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_61
      · exact prime_12973)
    (by decide +kernel) (by decide +kernel)
private theorem prime_394563864677 : Nat.Prime 394563864677 :=
  pocklington_prime (N := 394563864677) (a := 3) (R := 68567) (L := [(2, 2), (97, 1), (14831, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_97
      · exact prime_14831)
    (by decide +kernel) (by decide +kernel)
private theorem prime_492717674609 : Nat.Prime 492717674609 :=
  pocklington_prime (N := 492717674609) (a := 3) (R := 213641) (L := [(2, 4), (17, 1), (61, 1), (139, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_17
      · exact prime_61
      · exact prime_139)
    (by decide +kernel) (by decide +kernel)
private theorem prime_667055378149 : Nat.Prime 667055378149 :=
  pocklington_prime (N := 667055378149) (a := 6) (R := 3461) (L := [(2, 2), (3, 1), (61, 1), (251, 1), (1049, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_61
      · exact prime_251
      · exact prime_1049)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1759217765581 : Nat.Prime 1759217765581 :=
  pocklington_prime (N := 1759217765581) (a := 6) (R := 233017) (L := [(2, 2), (3, 3), (5, 1), (11, 1), (31, 1), (41, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_11
      · exact prime_31
      · exact prime_41)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2792688414613 : Nat.Prime 2792688414613 :=
  pocklington_prime (N := 2792688414613) (a := 5) (R := 882269) (L := [(2, 2), (3, 1), (31, 1), (67, 1), (127, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_31
      · exact prime_67
      · exact prime_127)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4746181497403 : Nat.Prime 4746181497403 :=
  pocklington_prime (N := 4746181497403) (a := 3) (R := 1) (L := [(2, 1), (3, 1), (17, 1), (46531191151, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_17
      · exact prime_46531191151)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4981857697937 : Nat.Prime 4981857697937 :=
  pocklington_prime (N := 4981857697937) (a := 5) (R := 148471) (L := [(2, 4), (7, 2), (127, 1), (337, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_127
      · exact prime_337)
    (by decide +kernel) (by decide +kernel)
private theorem prime_5364759977671 : Nat.Prime 5364759977671 :=
  pocklington_prime (N := 5364759977671) (a := 6) (R := 1725497) (L := [(2, 1), (3, 1), (5, 1), (37, 1), (2801, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_37
      · exact prime_2801)
    (by decide +kernel) (by decide +kernel)
private theorem prime_7390441040441 : Nat.Prime 7390441040441 :=
  pocklington_prime (N := 7390441040441) (a := 3) (R := 1) (L := [(2, 3), (5, 1), (593, 1), (311570027, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_593
      · exact prime_311570027)
    (by decide +kernel) (by decide +kernel)
private theorem prime_8988357880501 : Nat.Prime 8988357880501 :=
  pocklington_prime (N := 8988357880501) (a := 6) (R := 50789) (L := [(2, 2), (3, 1), (5, 3), (127, 1), (929, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_127
      · exact prime_929)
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
      · exact prime_2371)
    (by decide +kernel) (by decide +kernel)
private theorem prime_12763660054721 : Nat.Prime 12763660054721 :=
  pocklington_prime (N := 12763660054721) (a := 3) (R := 653651) (L := [(2, 6), (5, 1), (139, 1), (439, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_139
      · exact prime_439)
    (by decide +kernel) (by decide +kernel)
private theorem prime_14780882080883 : Nat.Prime 14780882080883 :=
  pocklington_prime (N := 14780882080883) (a := 2) (R := 1) (L := [(2, 1), (7390441040441, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_7390441040441)
    (by decide +kernel) (by decide +kernel)
private theorem prime_17637260034881 : Nat.Prime 17637260034881 :=
  pocklington_prime (N := 17637260034881) (a := 3) (R := 1) (L := [(2, 6), (5, 1), (97, 1), (568210697, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_97
      · exact prime_568210697)
    (by decide +kernel) (by decide +kernel)
private theorem prime_23439624889459 : Nat.Prime 23439624889459 :=
  pocklington_prime (N := 23439624889459) (a := 11) (R := 1061959) (L := [(2, 1), (3, 1), (31, 1), (53, 1), (2239, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_31
      · exact prime_53
      · exact prime_2239)
    (by decide +kernel) (by decide +kernel)
private theorem prime_36721157293049 : Nat.Prime 36721157293049 :=
  pocklington_prime (N := 36721157293049) (a := 3) (R := 1) (L := [(2, 3), (739, 1), (971, 1), (6396799, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_739
      · exact prime_971
      · exact prime_6396799)
    (by decide +kernel) (by decide +kernel)
private theorem prime_74323515777853 : Nat.Prime 74323515777853 :=
  pocklington_prime (N := 74323515777853) (a := 5) (R := 3441479) (L := [(2, 2), (3, 1), (11, 1), (19, 1), (79, 1), (109, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_11
      · exact prime_19
      · exact prime_79
      · exact prime_109)
    (by decide +kernel) (by decide +kernel)
private theorem prime_82324334351173 : Nat.Prime 82324334351173 :=
  pocklington_prime (N := 82324334351173) (a := 5) (R := 1) (L := [(2, 2), (3, 1), (210599, 1), (32575469, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_210599
      · exact prime_32575469)
    (by decide +kernel) (by decide +kernel)
private theorem prime_126848469231149 : Nat.Prime 126848469231149 :=
  pocklington_prime (N := 126848469231149) (a := 3) (R := 1) (L := [(2, 2), (7, 1), (19, 1), (139, 1), (1715373901, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_19
      · exact prime_139
      · exact prime_1715373901)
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
      · exact prime_15727)
    (by decide +kernel) (by decide +kernel)
private theorem prime_679253585011429 : Nat.Prime 679253585011429 :=
  pocklington_prime (N := 679253585011429) (a := 6) (R := 10733) (L := [(2, 2), (3, 1), (7, 1), (19, 2), (577, 1), (3617, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_19
      · exact prime_577
      · exact prime_3617)
    (by decide +kernel) (by decide +kernel)
private theorem prime_951088215727633 : Nat.Prime 951088215727633 :=
  pocklington_prime (N := 951088215727633) (a := 5) (R := 25173179) (L := [(2, 4), (3, 1), (31, 1), (25391, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_31
      · exact prime_25391)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3457622042749267 : Nat.Prime 3457622042749267 :=
  pocklington_prime (N := 3457622042749267) (a := 2) (R := 1) (L := [(2, 1), (3, 1), (7, 1), (82324334351173, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_82324334351173)
    (by decide +kernel) (by decide +kernel)
private theorem prime_8861085190774909 : Nat.Prime 8861085190774909 :=
  pocklington_prime (N := 8861085190774909) (a := 6) (R := 593627) (L := [(2, 2), (3, 2), (7, 1), (13, 1), (1543, 1), (2953, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_13
      · exact prime_1543
      · exact prime_2953)
    (by decide +kernel) (by decide +kernel)
private theorem prime_96758771543686753 : Nat.Prime 96758771543686753 :=
  pocklington_prime (N := 96758771543686753) (a := 5) (R := 1) (L := [(2, 5), (3, 1), (43, 1), (23439624889459, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_43
      · exact prime_23439624889459)
    (by decide +kernel) (by decide +kernel)
private theorem prime_211183720451069147 : Nat.Prime 211183720451069147 :=
  pocklington_prime (N := 211183720451069147) (a := 2) (R := 55511) (L := [(2, 1), (11, 1), (2089, 1), (2539, 1), (32603, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_11
      · exact prime_2089
      · exact prime_2539
      · exact prime_32603)
    (by decide +kernel) (by decide +kernel)
private theorem prime_473000157711296729 : Nat.Prime 473000157711296729 :=
  pocklington_prime (N := 473000157711296729) (a := 3) (R := 1) (L := [(2, 3), (103, 1), (107, 1), (5364759977671, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_103
      · exact prime_107
      · exact prime_5364759977671)
    (by decide +kernel) (by decide +kernel)
private theorem prime_556338525912325157 : Nat.Prime 556338525912325157 :=
  pocklington_prime (N := 556338525912325157) (a := 3) (R := 5704499) (L := [(2, 2), (7, 1), (11, 1), (13, 1), (37, 1), (658303, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_11
      · exact prime_13
      · exact prime_37
      · exact prime_658303)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1746518852140345553 : Nat.Prime 1746518852140345553 :=
  pocklington_prime (N := 1746518852140345553) (a := 3) (R := 1) (L := [(2, 4), (109, 1), (211, 1), (4746181497403, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_109
      · exact prime_211
      · exact prime_4746181497403)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2956572086314968059 : Nat.Prime 2956572086314968059 :=
  pocklington_prime (N := 2956572086314968059) (a := 2) (R := 1) (L := [(2, 1), (7, 1), (211183720451069147, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_211183720451069147)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4611545283086450689 : Nat.Prime 4611545283086450689 :=
  pocklington_prime (N := 4611545283086450689) (a := 11) (R := 715827883) (L := [(2, 16), (3, 1), (7, 1), (31, 1), (151, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_31
      · exact prime_151)
    (by decide +kernel) (by decide +kernel)
private theorem prime_29571380222412571427 : Nat.Prime 29571380222412571427 :=
  pocklington_prime (N := 29571380222412571427) (a := 2) (R := 1071160627) (L := [(2, 1), (13, 1), (1061802263, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_13
      · exact prime_1061802263)
    (by decide +kernel) (by decide +kernel)
private theorem prime_40544859693521152369 : Nat.Prime 40544859693521152369 :=
  pocklington_prime (N := 40544859693521152369) (a := 61) (R := 2997507839) (L := [(2, 4), (3, 2), (7, 2), (1916977, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_1916977)
    (by decide +kernel) (by decide +kernel)
private theorem prime_171857646012809566969 : Nat.Prime 171857646012809566969 :=
  pocklington_prime (N := 171857646012809566969) (a := 7) (R := 1) (L := [(2, 3), (3, 1), (19, 1), (109, 1), (3457622042749267, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_19
      · exact prime_109
      · exact prime_3457622042749267)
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
      · exact prime_36558773)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1453030298001690873541 : Nat.Prime 1453030298001690873541 :=
  pocklington_prime (N := 1453030298001690873541) (a := 6) (R := 19839734921) (L := [(2, 2), (3, 1), (5, 1), (37, 1), (109, 1), (302663, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_37
      · exact prime_109
      · exact prime_302663)
    (by decide +kernel) (by decide +kernel)
private theorem prime_9444732965601851473921 : Nat.Prime 9444732965601851473921 :=
  pocklington_prime (N := 9444732965601851473921) (a := 11) (R := 68719476735) (L := [(2, 37)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; exact prime_2)
    (by decide +kernel) (by decide +kernel)
private theorem prime_90133566917913517709497 : Nat.Prime 90133566917913517709497 :=
  pocklington_prime (N := 90133566917913517709497) (a := 7) (R := 1) (L := [(2, 3), (3, 1), (127, 1), (29571380222412571427, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_127
      · exact prime_29571380222412571427)
    (by decide +kernel) (by decide +kernel)
private theorem prime_117070097457656623005977 : Nat.Prime 117070097457656623005977 :=
  pocklington_prime (N := 117070097457656623005977) (a := 3) (R := 1) (L := [(2, 3), (59, 1), (103, 1), (162917, 1), (14780882080883, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_59
      · exact prime_103
      · exact prime_162917
      · exact prime_14780882080883)
    (by decide +kernel) (by decide +kernel)
private theorem prime_604462909806215075725313 : Nat.Prime 604462909806215075725313 :=
  pocklington_prime (N := 604462909806215075725313) (a := 3) (R := 549755813887) (L := [(2, 40)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; exact prime_2)
    (by decide +kernel) (by decide +kernel)
private theorem prime_5951631966296685834686149 : Nat.Prime 5951631966296685834686149 :=
  pocklington_prime (N := 5951631966296685834686149) (a := 10) (R := 1) (L := [(2, 2), (3, 2), (43, 1), (139, 2), (5419, 1), (36721157293049, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_43
      · exact prime_139
      · exact prime_5419
      · exact prime_36721157293049)
    (by decide +kernel) (by decide +kernel)
private theorem prime_17059410504738323992180849 : Nat.Prime 17059410504738323992180849 :=
  pocklington_prime (N := 17059410504738323992180849) (a := 37) (R := 364940567) (L := [(2, 4), (3, 1), (7, 2), (17, 1), (43, 1), (127, 1), (337, 1), (635263, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_17
      · exact prime_43
      · exact prime_127
      · exact prime_337
      · exact prime_635263)
    (by decide +kernel) (by decide +kernel)
private theorem prime_449329386292232535250647435097 : Nat.Prime 449329386292232535250647435097 :=
  pocklington_prime (N := 449329386292232535250647435097) (a := 5) (R := 136319461) (L := [(2, 3), (3, 1), (7, 1), (17, 1), (19, 1), (677, 1), (5690317, 1), (15767761, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_17
      · exact prime_19
      · exact prime_677
      · exact prime_5690317
      · exact prime_15767761)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4440229063165570528694341031719 : Nat.Prime 4440229063165570528694341031719 :=
  pocklington_prime (N := 4440229063165570528694341031719) (a := 11) (R := 1) (L := [(2, 1), (3, 1), (11, 1), (22754797097, 1), (2956572086314968059, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_11
      · exact prime_22754797097
      · exact prime_2956572086314968059)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1251163891299967635860272509229764287909 : Nat.Prime 1251163891299967635860272509229764287909 :=
  pocklington_prime (N := 1251163891299967635860272509229764287909) (a := 3) (R := 1) (L := [(2, 2), (139, 1), (506797, 1), (4440229063165570528694341031719, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_139
      · exact prime_506797
      · exact prime_4440229063165570528694341031719)
    (by decide +kernel) (by decide +kernel)

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (hL : ∀ r ∈ L, r.Prime) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons r rs ih =>
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hL r (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun s hs => hL s (by simp [hs])) h))

private theorem check_case (m : ℕ) (L_facs M_facs : List ℕ)
    (hLprod : L_facs.prod = 2 ^ m - 2 ^ ((m + 1) / 2) + 1)
    (hMprod : M_facs.prod = 2 ^ m + 2 ^ ((m + 1) / 2) + 1)
    (hLprime : ∀ r ∈ L_facs, r.Prime)
    (hMprime : ∀ r ∈ M_facs, r.Prime)
    (hpairs : ∀ p ∈ L_facs ++ M_facs, ∀ q ∈ L_facs ++ M_facs,
      73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      (p - 1) % (4 * m) = 0 → (q - 1) % (4 * m) = 0 →
      (p * q - 4).sqrt ^ 2 ≠ p * q - 4) :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
      (p ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ p ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) →
      (q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 := by
  intro p q n hp hq h73 hlt hmod8 hmp hmq hpa hqa _ hEq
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
  have hbad := hpairs p hpm q hqm h73 hlt hmod8
    (Nat.mod_eq_zero_of_dvd hmp) (Nat.mod_eq_zero_of_dvd hmq)
  have hsub : p * q - 4 = n ^ 2 := by omega
  rw [hsub, Nat.sqrt_eq'] at hbad
  exact hbad rfl

private theorem case_7 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 7 ∣ p - 1 → 4 * 7 ∣ q - 1 →
      (p ∣ 2 ^ 7 - 2 ^ ((7 + 1) / 2) + 1 ∨ p ∣ 2 ^ 7 + 2 ^ ((7 + 1) / 2) + 1) →
      (q ∣ 2 ^ 7 - 2 ^ ((7 + 1) / 2) + 1 ∨ q ∣ 2 ^ 7 + 2 ^ ((7 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 7 [113] [5, 29]
    (by decide +kernel) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; exact prime_113)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact prime_5
      · exact prime_29)
    (by decide +kernel)

private theorem case_13 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 13 ∣ p - 1 → 4 * 13 ∣ q - 1 →
      (p ∣ 2 ^ 13 - 2 ^ ((13 + 1) / 2) + 1 ∨ p ∣ 2 ^ 13 + 2 ^ ((13 + 1) / 2) + 1) →
      (q ∣ 2 ^ 13 - 2 ^ ((13 + 1) / 2) + 1 ∨ q ∣ 2 ^ 13 + 2 ^ ((13 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 13 [5, 1613] [53, 157]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact prime_5
      · exact prime_1613)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact prime_53
      · exact prime_157)
    (by decide +kernel)

private theorem case_19 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 19 ∣ p - 1 → 4 * 19 ∣ q - 1 →
      (p ∣ 2 ^ 19 - 2 ^ ((19 + 1) / 2) + 1 ∨ p ∣ 2 ^ 19 + 2 ^ ((19 + 1) / 2) + 1) →
      (q ∣ 2 ^ 19 - 2 ^ ((19 + 1) / 2) + 1 ∨ q ∣ 2 ^ 19 + 2 ^ ((19 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 19 [5, 229, 457] [525313]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact prime_5
      · exact prime_229
      · exact prime_457)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; exact prime_525313)
    (by decide +kernel)

private theorem case_21 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 21 ∣ p - 1 → 4 * 21 ∣ q - 1 →
      (p ∣ 2 ^ 21 - 2 ^ ((21 + 1) / 2) + 1 ∨ p ∣ 2 ^ 21 + 2 ^ ((21 + 1) / 2) + 1) →
      (q ∣ 2 ^ 21 - 2 ^ ((21 + 1) / 2) + 1 ∨ q ∣ 2 ^ 21 + 2 ^ ((21 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 21 [5, 29, 14449] [13, 113, 1429]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact prime_5
      · exact prime_29
      · exact prime_14449)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact prime_13
      · exact prime_113
      · exact prime_1429)
    (by decide +kernel)

private theorem case_31 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 31 ∣ p - 1 → 4 * 31 ∣ q - 1 →
      (p ∣ 2 ^ 31 - 2 ^ ((31 + 1) / 2) + 1 ∨ p ∣ 2 ^ 31 + 2 ^ ((31 + 1) / 2) + 1) →
      (q ∣ 2 ^ 31 - 2 ^ ((31 + 1) / 2) + 1 ∨ q ∣ 2 ^ 31 + 2 ^ ((31 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 31 [5581, 384773] [5, 8681, 49477]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact prime_5581
      · exact prime_384773)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact prime_5
      · exact prime_8681
      · exact prime_49477)
    (by decide +kernel)

private theorem case_37 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 37 ∣ p - 1 → 4 * 37 ∣ q - 1 →
      (p ∣ 2 ^ 37 - 2 ^ ((37 + 1) / 2) + 1 ∨ p ∣ 2 ^ 37 + 2 ^ ((37 + 1) / 2) + 1) →
      (q ∣ 2 ^ 37 - 2 ^ ((37 + 1) / 2) + 1 ∨ q ∣ 2 ^ 37 + 2 ^ ((37 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 37 [5, 149, 184481113] [593, 231769777]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact prime_5
      · exact prime_149
      · exact prime_184481113)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact prime_593
      · exact prime_231769777)
    (by decide +kernel)

private theorem case_39 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 39 ∣ p - 1 → 4 * 39 ∣ q - 1 →
      (p ∣ 2 ^ 39 - 2 ^ ((39 + 1) / 2) + 1 ∨ p ∣ 2 ^ 39 + 2 ^ ((39 + 1) / 2) + 1) →
      (q ∣ 2 ^ 39 - 2 ^ ((39 + 1) / 2) + 1 ∨ q ∣ 2 ^ 39 + 2 ^ ((39 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 39 [13, 13, 53, 157, 313, 1249] [5, 1613, 3121, 21841]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_13
      · exact prime_13
      · exact prime_53
      · exact prime_157
      · exact prime_313
      · exact prime_1249)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_1613
      · exact prime_3121
      · exact prime_21841)
    (by decide +kernel)

private theorem case_43 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 43 ∣ p - 1 → 4 * 43 ∣ q - 1 →
      (p ∣ 2 ^ 43 - 2 ^ ((43 + 1) / 2) + 1 ∨ p ∣ 2 ^ 43 + 2 ^ ((43 + 1) / 2) + 1) →
      (q ∣ 2 ^ 43 - 2 ^ ((43 + 1) / 2) + 1 ∨ q ∣ 2 ^ 43 + 2 ^ ((43 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 43 [5, 1759217765581] [173, 101653, 500177]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact prime_5
      · exact prime_1759217765581)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact prime_173
      · exact prime_101653
      · exact prime_500177)
    (by decide +kernel)

private theorem case_49 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 49 ∣ p - 1 → 4 * 49 ∣ q - 1 →
      (p ∣ 2 ^ 49 - 2 ^ ((49 + 1) / 2) + 1 ∨ p ∣ 2 ^ 49 + 2 ^ ((49 + 1) / 2) + 1) →
      (q ∣ 2 ^ 49 - 2 ^ ((49 + 1) / 2) + 1 ∨ q ∣ 2 ^ 49 + 2 ^ ((49 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 49 [113, 4981857697937] [5, 29, 197, 19707683773]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact prime_113
      · exact prime_4981857697937)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_29
      · exact prime_197
      · exact prime_19707683773)
    (by decide +kernel)

private theorem case_57 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 57 ∣ p - 1 → 4 * 57 ∣ q - 1 →
      (p ∣ 2 ^ 57 - 2 ^ ((57 + 1) / 2) + 1 ∨ p ∣ 2 ^ 57 + 2 ^ ((57 + 1) / 2) + 1) →
      (q ∣ 2 ^ 57 - 2 ^ ((57 + 1) / 2) + 1 ∨ q ∣ 2 ^ 57 + 2 ^ ((57 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 57 [13, 131101, 160969, 525313] [5, 229, 457, 275415303169]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact prime_13
      · exact prime_131101
      · exact prime_160969
      · exact prime_525313)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_229
      · exact prime_457
      · exact prime_275415303169)
    (by decide +kernel)

private theorem case_61 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 61 ∣ p - 1 → 4 * 61 ∣ q - 1 →
      (p ∣ 2 ^ 61 - 2 ^ ((61 + 1) / 2) + 1 ∨ p ∣ 2 ^ 61 + 2 ^ ((61 + 1) / 2) + 1) →
      (q ∣ 2 ^ 61 - 2 ^ ((61 + 1) / 2) + 1 ∨ q ∣ 2 ^ 61 + 2 ^ ((61 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 61 [5, 733, 1709, 368140581013] [3456749, 667055378149]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_733
      · exact prime_1709
      · exact prime_368140581013)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact prime_3456749
      · exact prime_667055378149)
    (by decide +kernel)

private theorem case_67 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 67 ∣ p - 1 → 4 * 67 ∣ q - 1 →
      (p ∣ 2 ^ 67 - 2 ^ ((67 + 1) / 2) + 1 ∨ p ∣ 2 ^ 67 + 2 ^ ((67 + 1) / 2) + 1) →
      (q ∣ 2 ^ 67 - 2 ^ ((67 + 1) / 2) + 1 ∨ q ∣ 2 ^ 67 + 2 ^ ((67 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 67 [5, 269, 42875177, 2559066073] [15152453, 9739278030221]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_269
      · exact prime_42875177
      · exact prime_2559066073)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact prime_15152453
      · exact prime_9739278030221)
    (by decide +kernel)

private theorem case_73 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 73 ∣ p - 1 → 4 * 73 ∣ q - 1 →
      (p ∣ 2 ^ 73 - 2 ^ ((73 + 1) / 2) + 1 ∨ p ∣ 2 ^ 73 + 2 ^ ((73 + 1) / 2) + 1) →
      (q ∣ 2 ^ 73 - 2 ^ ((73 + 1) / 2) + 1 ∨ q ∣ 2 ^ 73 + 2 ^ ((73 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 73 [9444732965601851473921] [5, 293, 9929, 649301712182209]
    (by decide +kernel) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; exact prime_9444732965601851473921)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_293
      · exact prime_9929
      · exact prime_649301712182209)
    (by decide +kernel)

private theorem case_79 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 79 ∣ p - 1 → 4 * 79 ∣ q - 1 →
      (p ∣ 2 ^ 79 - 2 ^ ((79 + 1) / 2) + 1 ∨ p ∣ 2 ^ 79 + 2 ^ ((79 + 1) / 2) + 1) →
      (q ∣ 2 ^ 79 - 2 ^ ((79 + 1) / 2) + 1 ∨ q ∣ 2 ^ 79 + 2 ^ ((79 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 79 [604462909806215075725313] [5, 317, 381364611866507317969]
    (by decide +kernel) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; exact prime_604462909806215075725313)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact prime_5
      · exact prime_317
      · exact prime_381364611866507317969)
    (by decide +kernel)

private theorem case_91 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 91 ∣ p - 1 → 4 * 91 ∣ q - 1 →
      (p ∣ 2 ^ 91 - 2 ^ ((91 + 1) / 2) + 1 ∨ p ∣ 2 ^ 91 + 2 ^ ((91 + 1) / 2) + 1) →
      (q ∣ 2 ^ 91 - 2 ^ ((91 + 1) / 2) + 1 ∨ q ∣ 2 ^ 91 + 2 ^ ((91 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 91 [5, 29, 1093, 1093, 1613, 8861085190774909] [53, 113, 157, 4733, 556338525912325157]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_29
      · exact prime_1093
      · exact prime_1093
      · exact prime_1613
      · exact prime_8861085190774909)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact prime_53
      · exact prime_113
      · exact prime_157
      · exact prime_4733
      · exact prime_556338525912325157)
    (by decide +kernel)

private theorem case_93 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 93 ∣ p - 1 → 4 * 93 ∣ q - 1 →
      (p ∣ 2 ^ 93 - 2 ^ ((93 + 1) / 2) + 1 ∨ p ∣ 2 ^ 93 + 2 ^ ((93 + 1) / 2) + 1) →
      (q ∣ 2 ^ 93 - 2 ^ ((93 + 1) / 2) + 1 ∨ q ∣ 2 ^ 93 + 2 ^ ((93 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 93 [5, 8681, 49477, 4611545283086450689] [13, 373, 5581, 384773, 951088215727633]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_8681
      · exact prime_49477
      · exact prime_4611545283086450689)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact prime_13
      · exact prime_373
      · exact prime_5581
      · exact prime_384773
      · exact prime_951088215727633)
    (by decide +kernel)

private theorem case_97 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 97 ∣ p - 1 → 4 * 97 ∣ q - 1 →
      (p ∣ 2 ^ 97 - 2 ^ ((97 + 1) / 2) + 1 ∨ p ∣ 2 ^ 97 + 2 ^ ((97 + 1) / 2) + 1) →
      (q ∣ 2 ^ 97 - 2 ^ ((97 + 1) / 2) + 1 ∨ q ∣ 2 ^ 97 + 2 ^ ((97 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 97 [389, 4657, 4959325597, 17637260034881] [5, 3881, 5821, 3555339061, 394563864677]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact prime_389
      · exact prime_4657
      · exact prime_4959325597
      · exact prime_17637260034881)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_3881
      · exact prime_5821
      · exact prime_3555339061
      · exact prime_394563864677)
    (by decide +kernel)

private theorem case_103 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 103 ∣ p - 1 → 4 * 103 ∣ q - 1 →
      (p ∣ 2 ^ 103 - 2 ^ ((103 + 1) / 2) + 1 ∨ p ∣ 2 ^ 103 + 2 ^ ((103 + 1) / 2) + 1) →
      (q ∣ 2 ^ 103 - 2 ^ ((103 + 1) / 2) + 1 ∨ q ∣ 2 ^ 103 + 2 ^ ((103 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 103 [41201, 520379897, 473000157711296729] [5, 17325013, 117070097457656623005977]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact prime_41201
      · exact prime_520379897
      · exact prime_473000157711296729)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact prime_5
      · exact prime_17325013
      · exact prime_117070097457656623005977)
    (by decide +kernel)

private theorem case_109 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 109 ∣ p - 1 → 4 * 109 ∣ q - 1 →
      (p ∣ 2 ^ 109 - 2 ^ ((109 + 1) / 2) + 1 ∨ p ∣ 2 ^ 109 + 2 ^ ((109 + 1) / 2) + 1) →
      (q ∣ 2 ^ 109 - 2 ^ ((109 + 1) / 2) + 1 ∨ q ∣ 2 ^ 109 + 2 ^ ((109 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 109 [5, 74323515777853, 1746518852140345553] [5669, 666184021, 171857646012809566969]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact prime_5
      · exact prime_74323515777853
      · exact prime_1746518852140345553)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact prime_5669
      · exact prime_666184021
      · exact prime_171857646012809566969)
    (by decide +kernel)

private theorem case_111 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 111 ∣ p - 1 → 4 * 111 ∣ q - 1 →
      (p ∣ 2 ^ 111 - 2 ^ ((111 + 1) / 2) + 1 ∨ p ∣ 2 ^ 111 + 2 ^ ((111 + 1) / 2) + 1) →
      (q ∣ 2 ^ 111 - 2 ^ ((111 + 1) / 2) + 1 ∨ q ∣ 2 ^ 111 + 2 ^ ((111 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 111 [13, 593, 231769777, 1453030298001690873541] [5, 149, 3109, 184481113, 1398316729, 4345052821]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact prime_13
      · exact prime_593
      · exact prime_231769777
      · exact prime_1453030298001690873541)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_149
      · exact prime_3109
      · exact prime_184481113
      · exact prime_1398316729
      · exact prime_4345052821)
    (by decide +kernel)

private theorem case_127 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 127 ∣ p - 1 → 4 * 127 ∣ q - 1 →
      (p ∣ 2 ^ 127 - 2 ^ ((127 + 1) / 2) + 1 ∨ p ∣ 2 ^ 127 + 2 ^ ((127 + 1) / 2) + 1) →
      (q ∣ 2 ^ 127 - 2 ^ ((127 + 1) / 2) + 1 ∨ q ∣ 2 ^ 127 + 2 ^ ((127 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 127 [509, 26417, 140385293, 90133566917913517709497] [5, 18797, 72118729, 2792688414613, 8988357880501]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact prime_509
      · exact prime_26417
      · exact prime_140385293
      · exact prime_90133566917913517709497)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_18797
      · exact prime_72118729
      · exact prime_2792688414613
      · exact prime_8988357880501)
    (by decide +kernel)

private theorem case_129 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 129 ∣ p - 1 → 4 * 129 ∣ q - 1 →
      (p ∣ 2 ^ 129 - 2 ^ ((129 + 1) / 2) + 1 ∨ p ∣ 2 ^ 129 + 2 ^ ((129 + 1) / 2) + 1) →
      (q ∣ 2 ^ 129 - 2 ^ ((129 + 1) / 2) + 1 ∨ q ∣ 2 ^ 129 + 2 ^ ((129 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 129 [13, 173, 101653, 500177, 5951631966296685834686149] [5, 17029, 46957, 1759217765581, 96758771543686753]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact prime_13
      · exact prime_173
      · exact prime_101653
      · exact prime_500177
      · exact prime_5951631966296685834686149)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_17029
      · exact prime_46957
      · exact prime_1759217765581
      · exact prime_96758771543686753)
    (by decide +kernel)

private theorem case_133 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 133 ∣ p - 1 → 4 * 133 ∣ q - 1 →
      (p ∣ 2 ^ 133 - 2 ^ ((133 + 1) / 2) + 1 ∨ p ∣ 2 ^ 133 + 2 ^ ((133 + 1) / 2) + 1) →
      (q ∣ 2 ^ 133 - 2 ^ ((133 + 1) / 2) + 1 ∨ q ∣ 2 ^ 133 + 2 ^ ((133 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 133 [5, 29, 229, 457, 1597, 449329386292232535250647435097] [113, 2129, 525313, 126848469231149, 679253585011429]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_29
      · exact prime_229
      · exact prime_457
      · exact prime_1597
      · exact prime_449329386292232535250647435097)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact prime_113
      · exact prime_2129
      · exact prime_525313
      · exact prime_126848469231149
      · exact prime_679253585011429)
    (by decide +kernel)

private theorem case_139 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 139 ∣ p - 1 → 4 * 139 ∣ q - 1 →
      (p ∣ 2 ^ 139 - 2 ^ ((139 + 1) / 2) + 1 ∨ p ∣ 2 ^ 139 + 2 ^ ((139 + 1) / 2) + 1) →
      (q ∣ 2 ^ 139 - 2 ^ ((139 + 1) / 2) + 1 ∨ q ∣ 2 ^ 139 + 2 ^ ((139 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 139 [5, 1408349, 15736774913, 492717674609, 12763660054721] [557, 1251163891299967635860272509229764287909]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_1408349
      · exact prime_15736774913
      · exact prime_492717674609
      · exact prime_12763660054721)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact prime_557
      · exact prime_1251163891299967635860272509229764287909)
    (by decide +kernel)

private theorem case_147 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 73 < p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 147 ∣ p - 1 → 4 * 147 ∣ q - 1 →
      (p ∣ 2 ^ 147 - 2 ^ ((147 + 1) / 2) + 1 ∨ p ∣ 2 ^ 147 + 2 ^ ((147 + 1) / 2) + 1) →
      (q ∣ 2 ^ 147 - 2 ^ ((147 + 1) / 2) + 1 ∨ q ∣ 2 ^ 147 + 2 ^ ((147 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 147 [5, 29, 197, 14449, 540961, 19707683773, 40544859693521152369] [13, 113, 1429, 4981857697937, 17059410504738323992180849]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_29
      · exact prime_197
      · exact prime_14449
      · exact prime_540961
      · exact prime_19707683773
      · exact prime_40544859693521152369)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact prime_13
      · exact prime_113
      · exact prime_1429
      · exact prime_4981857697937
      · exact prime_17059410504738323992180849)
    (by decide +kernel)

private def badPrimes : List ℕ := [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149]

private def admCheck (m : ℕ) : Bool :=
  decide (7 ≤ m) && m % 2 == 1 && m % 9 != 0 && badPrimes.all (fun r => m % r != 0)

private theorem badPrimes_prop : ∀ r ∈ badPrimes, r.Prime ∧ r ≠ 3 ∧ r % 3 ≠ 1 := by
  decide +kernel

private theorem admCheck_cover : ∀ j : Fin 151, admCheck j.val = true → j.val ∈ ([7, 13, 19, 21, 31, 37, 39, 43, 49, 57, 61, 67, 73, 79, 91, 93, 97, 103, 109, 111, 127, 129, 133, 139, 147] : List ℕ) := by
  decide +kernel

private theorem admissible_le_150 {m : ℕ} (hm7 : 7 ≤ m) (hm150 : m ≤ 150)
    (hmodd : m % 2 = 1) (hnot9 : ¬ (9 ∣ m))
    (hprim3 : ∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) :
    m ∈ ([7, 13, 19, 21, 31, 37, 39, 43, 49, 57, 61, 67, 73, 79, 91, 93, 97, 103, 109, 111, 127, 129, 133, 139, 147] : List ℕ) := by
  have hok : admCheck m = true := by
    unfold admCheck
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true]
    refine ⟨⟨⟨hm7, hmodd⟩, fun h9 => hnot9 (Nat.dvd_of_mod_eq_zero h9)⟩, ?_⟩
    intro r hr hdiv
    have ⟨hrp, hr3, hrmod⟩ := badPrimes_prop r hr
    rcases hprim3 r hrp (Nat.dvd_of_mod_eq_zero hdiv) with h | h
    · exact hr3 h
    · exact hrmod h
  exact admCheck_cover ⟨m, by omega⟩ hok

end OMA.P_mo_239499_R2_H1_R2_H1

theorem OMA.solution : OMA.R_mo_239499_R2_H1_R2.H1 := by
  intro m hm7 hm150 hmodd hnot9 hprim3
  have hmem := OMA.P_mo_239499_R2_H1_R2_H1.admissible_le_150 hm7 hm150 hmodd hnot9 hprim3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_7
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_13
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_19
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_21
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_31
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_37
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_39
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_43
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_49
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_57
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_61
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_67
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_73
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_79
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_91
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_93
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_97
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_103
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_109
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_111
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_127
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_129
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_133
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_139
  · exact OMA.P_mo_239499_R2_H1_R2_H1.case_147
