import OMAReductions.R_mo_239499_R2_H1_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_239499_R2_H1_R2_H2_R1_H2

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
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_163 : Nat.Prime 163 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_223 : Nat.Prime 223 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_653 : Nat.Prime 653 := by norm_num
private theorem prime_677 : Nat.Prime 677 := by norm_num
private theorem prime_733 : Nat.Prime 733 := by norm_num
private theorem prime_797 : Nat.Prime 797 := by norm_num
private theorem prime_821 : Nat.Prime 821 := by norm_num
private theorem prime_1049 : Nat.Prime 1049 := by norm_num
private theorem prime_1423 : Nat.Prime 1423 := by norm_num
private theorem prime_1499 : Nat.Prime 1499 := by norm_num
private theorem prime_1613 : Nat.Prime 1613 := by norm_num
private theorem prime_1709 : Nat.Prime 1709 := by norm_num
private theorem prime_2113 : Nat.Prime 2113 := by norm_num
private theorem prime_2333 : Nat.Prime 2333 := by norm_num
private theorem prime_2393 : Nat.Prime 2393 := by norm_num
private theorem prime_2609 : Nat.Prime 2609 := by norm_num
private theorem prime_3191 : Nat.Prime 3191 := by norm_num
private theorem prime_5987 : Nat.Prime 5987 := by norm_num
private theorem prime_8293 : Nat.Prime 8293 := by norm_num
private theorem prime_8647 : Nat.Prime 8647 := by norm_num
private theorem prime_9413 : Nat.Prime 9413 := by norm_num
private theorem prime_9781 : Nat.Prime 9781 := by norm_num

private theorem prime_10531 : Nat.Prime 10531 :=
  pocklington_prime (N := 10531) (a := 3) (R := 65) (L := [(2, 1), (3, 4)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_3)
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
private theorem prime_23689 : Nat.Prime 23689 :=
  pocklington_prime (N := 23689) (a := 11) (R := 47) (L := [(2, 3), (3, 2), (7, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7)
    (by decide +kernel) (by decide +kernel)
private theorem prime_30553 : Nat.Prime 30553 :=
  pocklington_prime (N := 30553) (a := 5) (R := 67) (L := [(2, 3), (3, 1), (19, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_19)
    (by decide +kernel) (by decide +kernel)
private theorem prime_37717 : Nat.Prime 37717 :=
  pocklington_prime (N := 37717) (a := 5) (R := 1) (L := [(2, 2), (3, 1), (7, 1), (449, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_449)
    (by decide +kernel) (by decide +kernel)
private theorem prime_62219 : Nat.Prime 62219 :=
  pocklington_prime (N := 62219) (a := 2) (R := 1) (L := [(2, 1), (13, 1), (2393, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_13
      · exact prime_2393)
    (by decide +kernel) (by decide +kernel)
private theorem prime_65831 : Nat.Prime 65831 :=
  pocklington_prime (N := 65831) (a := 31) (R := 227) (L := [(2, 1), (5, 1), (29, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_29)
    (by decide +kernel) (by decide +kernel)
private theorem prime_162751 : Nat.Prime 162751 :=
  pocklington_prime (N := 162751) (a := 3) (R := 217) (L := [(2, 1), (3, 1), (5, 3)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5)
    (by decide +kernel) (by decide +kernel)
private theorem prime_362953 : Nat.Prime 362953 :=
  pocklington_prime (N := 362953) (a := 5) (R := 71) (L := [(2, 3), (3, 2), (71, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_71)
    (by decide +kernel) (by decide +kernel)
private theorem prime_425521 : Nat.Prime 425521 :=
  pocklington_prime (N := 425521) (a := 7) (R := 197) (L := [(2, 4), (3, 3), (5, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5)
    (by decide +kernel) (by decide +kernel)
private theorem prime_427877 : Nat.Prime 427877 :=
  pocklington_prime (N := 427877) (a := 2) (R := 1) (L := [(2, 2), (41, 1), (2609, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_41
      · exact prime_2609)
    (by decide +kernel) (by decide +kernel)
private theorem prime_763649 : Nat.Prime 763649 :=
  pocklington_prime (N := 763649) (a := 3) (R := 157) (L := [(2, 8), (19, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_19)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1038803 : Nat.Prime 1038803 :=
  pocklington_prime (N := 1038803) (a := 2) (R := 1) (L := [(2, 1), (17, 1), (30553, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_17
      · exact prime_30553)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1316621 : Nat.Prime 1316621 :=
  pocklington_prime (N := 1316621) (a := 3) (R := 1) (L := [(2, 2), (5, 1), (65831, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_65831)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1527299 : Nat.Prime 1527299 :=
  pocklington_prime (N := 1527299) (a := 2) (R := 1) (L := [(2, 1), (763649, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_763649)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2072617 : Nat.Prime 2072617 :=
  pocklington_prime (N := 2072617) (a := 5) (R := 949) (L := [(2, 3), (3, 1), (7, 1), (13, 1)])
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
private theorem prime_2226767 : Nat.Prime 2226767 :=
  pocklington_prime (N := 2226767) (a := 5) (R := 1) (L := [(2, 1), (47, 1), (23689, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_47
      · exact prime_23689)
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
private theorem prime_5080081 : Nat.Prime 5080081 :=
  pocklington_prime (N := 5080081) (a := 7) (R := 347) (L := [(2, 4), (3, 1), (5, 1), (61, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_61)
    (by decide +kernel) (by decide +kernel)
private theorem prime_7807049 : Nat.Prime 7807049 :=
  pocklington_prime (N := 7807049) (a := 3) (R := 1) (L := [(2, 3), (163, 1), (5987, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_163
      · exact prime_5987)
    (by decide +kernel) (by decide +kernel)
private theorem prime_13360603 : Nat.Prime 13360603 :=
  pocklington_prime (N := 13360603) (a := 5) (R := 1) (L := [(2, 1), (3, 1), (2226767, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_2226767)
    (by decide +kernel) (by decide +kernel)
private theorem prime_30299089 : Nat.Prime 30299089 :=
  pocklington_prime (N := 30299089) (a := 13) (R := 1) (L := [(2, 4), (3, 1), (73, 1), (8647, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_73
      · exact prime_8647)
    (by decide +kernel) (by decide +kernel)
private theorem prime_86896987 : Nat.Prime 86896987 :=
  pocklington_prime (N := 86896987) (a := 2) (R := 1) (L := [(2, 1), (3, 1), (11, 1), (1316621, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_11
      · exact prime_1316621)
    (by decide +kernel) (by decide +kernel)
private theorem prime_180201997 : Nat.Prime 180201997 :=
  pocklington_prime (N := 180201997) (a := 7) (R := 1097) (L := [(2, 2), (3, 5), (13, 2)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_13)
    (by decide +kernel) (by decide +kernel)
private theorem prime_286709629 : Nat.Prime 286709629 :=
  pocklington_prime (N := 286709629) (a := 6) (R := 1) (L := [(2, 2), (3, 1), (23, 1), (1038803, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_23
      · exact prime_1038803)
    (by decide +kernel) (by decide +kernel)
private theorem prime_347587949 : Nat.Prime 347587949 :=
  pocklington_prime (N := 347587949) (a := 2) (R := 1) (L := [(2, 2), (86896987, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_2
      · exact prime_86896987)
    (by decide +kernel) (by decide +kernel)
private theorem prime_414938191 : Nat.Prime 414938191 :=
  pocklington_prime (N := 414938191) (a := 6) (R := 9227) (L := [(2, 1), (3, 1), (5, 1), (1499, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_1499)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1445711081 : Nat.Prime 1445711081 :=
  pocklington_prime (N := 1445711081) (a := 3) (R := 2309) (L := [(2, 3), (5, 1), (11, 1), (1423, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_11
      · exact prime_1423)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1470213697 : Nat.Prime 1470213697 :=
  pocklington_prime (N := 1470213697) (a := 10) (R := 37721) (L := [(2, 6), (3, 1), (7, 1), (29, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_7
      · exact prime_29)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2790467761 : Nat.Prime 2790467761 :=
  pocklington_prime (N := 2790467761) (a := 41) (R := 719) (L := [(2, 4), (3, 1), (5, 1), (103, 1), (157, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_103
      · exact prime_157)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4826612561 : Nat.Prime 4826612561 :=
  pocklington_prime (N := 4826612561) (a := 29) (R := 3749) (L := [(2, 4), (5, 1), (7, 1), (11, 2), (19, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_7
      · exact prime_11
      · exact prime_19)
    (by decide +kernel) (by decide +kernel)
private theorem prime_5272041487 : Nat.Prime 5272041487 :=
  pocklington_prime (N := 5272041487) (a := 6) (R := 1) (L := [(2, 1), (3, 1), (29, 1), (30299089, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_29
      · exact prime_30299089)
    (by decide +kernel) (by decide +kernel)
private theorem prime_6012271351 : Nat.Prime 6012271351 :=
  pocklington_prime (N := 6012271351) (a := 6) (R := 1) (L := [(2, 1), (3, 2), (5, 2), (13360603, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_13360603)
    (by decide +kernel) (by decide +kernel)
private theorem prime_12606615239 : Nat.Prime 12606615239 :=
  pocklington_prime (N := 12606615239) (a := 11) (R := 52271) (L := [(2, 1), (7, 2), (23, 1), (107, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_23
      · exact prime_107)
    (by decide +kernel) (by decide +kernel)
private theorem prime_22850839129 : Nat.Prime 22850839129 :=
  pocklington_prime (N := 22850839129) (a := 7) (R := 31393) (L := [(2, 3), (3, 1), (13, 1), (2333, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_13
      · exact prime_2333)
    (by decide +kernel) (by decide +kernel)
private theorem prime_40824702271 : Nat.Prime 40824702271 :=
  pocklington_prime (N := 40824702271) (a := 3) (R := 1) (L := [(2, 1), (3, 5), (5, 1), (11, 1), (1527299, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_11
      · exact prime_1527299)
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
private theorem prime_391960891339 : Nat.Prime 391960891339 :=
  pocklington_prime (N := 391960891339) (a := 2) (R := 1) (L := [(2, 1), (3, 1), (43, 1), (733, 1), (2072617, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_43
      · exact prime_733
      · exact prime_2072617)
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
private theorem prime_1259036730797 : Nat.Prime 1259036730797 :=
  pocklington_prime (N := 1259036730797) (a := 3) (R := 52757) (L := [(2, 2), (13, 2), (43, 1), (821, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_13
      · exact prime_43
      · exact prime_821)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2321986099021 : Nat.Prime 2321986099021 :=
  pocklington_prime (N := 2321986099021) (a := 10) (R := 9679) (L := [(2, 2), (3, 1), (5, 1), (7, 1), (179, 1), (3191, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_7
      · exact prime_179
      · exact prime_3191)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4209508589941 : Nat.Prime 4209508589941 :=
  pocklington_prime (N := 4209508589941) (a := 10) (R := 34913) (L := [(2, 2), (3, 2), (5, 1), (61, 1), (79, 1), (139, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_61
      · exact prime_79
      · exact prime_139)
    (by decide +kernel) (by decide +kernel)
private theorem prime_12836737570021 : Nat.Prime 12836737570021 :=
  pocklington_prime (N := 12836737570021) (a := 6) (R := 575251) (L := [(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (61, 1), (67, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_7
      · exact prime_13
      · exact prime_61
      · exact prime_67)
    (by decide +kernel) (by decide +kernel)
private theorem prime_23219860990211 : Nat.Prime 23219860990211 :=
  pocklington_prime (N := 23219860990211) (a := 2) (R := 1) (L := [(2, 1), (5, 1), (2321986099021, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_2321986099021)
    (by decide +kernel) (by decide +kernel)
private theorem prime_28739737348957 : Nat.Prime 28739737348957 :=
  pocklington_prime (N := 28739737348957) (a := 5) (R := 1) (L := [(2, 2), (3, 3), (181, 1), (1470213697, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_181
      · exact prime_1470213697)
    (by decide +kernel) (by decide +kernel)
private theorem prime_178925762979037 : Nat.Prime 178925762979037 :=
  pocklington_prime (N := 178925762979037) (a := 6) (R := 1) (L := [(2, 2), (3, 2), (79, 1), (181, 1), (347587949, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_79
      · exact prime_181
      · exact prime_347587949)
    (by decide +kernel) (by decide +kernel)
private theorem prime_410598520605907 : Nat.Prime 410598520605907 :=
  pocklington_prime (N := 410598520605907) (a := 2) (R := 405659) (L := [(2, 1), (3, 1), (83, 1), (193, 1), (10531, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_83
      · exact prime_193
      · exact prime_10531)
    (by decide +kernel) (by decide +kernel)
private theorem prime_615946323850313 : Nat.Prime 615946323850313 :=
  pocklington_prime (N := 615946323850313) (a := 3) (R := 1) (L := [(2, 3), (7, 1), (13, 2), (227, 1), (286709629, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_13
      · exact prime_227
      · exact prime_286709629)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1049450347964387 : Nat.Prime 1049450347964387 :=
  pocklington_prime (N := 1049450347964387) (a := 2) (R := 1) (L := [(2, 1), (362953, 1), (1445711081, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_362953
      · exact prime_1445711081)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2386147065182149 : Nat.Prime 2386147065182149 :=
  pocklington_prime (N := 2386147065182149) (a := 2) (R := 1) (L := [(2, 2), (3, 1), (37717, 1), (5272041487, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_37717
      · exact prime_5272041487)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3830538323149121 : Nat.Prime 3830538323149121 :=
  pocklington_prime (N := 3830538323149121) (a := 7) (R := 1) (L := [(2, 6), (5, 1), (11, 1), (181, 1), (6012271351, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_11
      · exact prime_181
      · exact prime_6012271351)
    (by decide +kernel) (by decide +kernel)
private theorem prime_5941035366826969 : Nat.Prime 5941035366826969 :=
  pocklington_prime (N := 5941035366826969) (a := 7) (R := 1) (L := [(2, 3), (3, 2), (23, 1), (157, 1), (22850839129, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_23
      · exact prime_157
      · exact prime_22850839129)
    (by decide +kernel) (by decide +kernel)
private theorem prime_19125556519918081 : Nat.Prime 19125556519918081 :=
  pocklington_prime (N := 19125556519918081) (a := 11) (R := 1) (L := [(2, 9), (3, 1), (5, 1), (61, 1), (40824702271, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_61
      · exact prime_40824702271)
    (by decide +kernel) (by decide +kernel)
private theorem prime_65908223878652851 : Nat.Prime 65908223878652851 :=
  pocklington_prime (N := 65908223878652851) (a := 11) (R := 1) (L := [(2, 1), (3, 1), (5, 2), (19, 1), (59, 1), (391960891339, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_19
      · exact prime_59
      · exact prime_391960891339)
    (by decide +kernel) (by decide +kernel)
private theorem prime_85596630163086389 : Nat.Prime 85596630163086389 :=
  pocklington_prime (N := 85596630163086389) (a := 2) (R := 6030677) (L := [(2, 2), (8293, 1), (427877, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_8293
      · exact prime_427877)
    (by decide +kernel) (by decide +kernel)
private theorem prime_190635058729632311 : Nat.Prime 190635058729632311 :=
  pocklington_prime (N := 190635058729632311) (a := 7) (R := 1) (L := [(2, 1), (5, 1), (821, 1), (23219860990211, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_821
      · exact prime_23219860990211)
    (by decide +kernel) (by decide +kernel)
private theorem prime_395449343271917107 : Nat.Prime 395449343271917107 :=
  pocklington_prime (N := 395449343271917107) (a := 3) (R := 1) (L := [(2, 1), (3, 1), (65908223878652851, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_65908223878652851)
    (by decide +kernel) (by decide +kernel)
private theorem prime_95016376135553173181 : Nat.Prime 95016376135553173181 :=
  pocklington_prime (N := 95016376135553173181) (a := 3) (R := 1) (L := [(2, 2), (5, 1), (11, 1), (181, 1), (2386147065182149, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_11
      · exact prime_181
      · exact prime_2386147065182149)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2203942033439148343973 : Nat.Prime 2203942033439148343973 :=
  pocklington_prime (N := 2203942033439148343973) (a := 3) (R := 1) (L := [(2, 2), (41, 1), (157, 1), (85596630163086389, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_41
      · exact prime_157
      · exact prime_85596630163086389)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4373689270176379261201 : Nat.Prime 4373689270176379261201 :=
  pocklington_prime (N := 4373689270176379261201) (a := 31) (R := 1) (L := [(2, 4), (3, 1), (5, 2), (23, 1), (151, 1), (1049450347964387, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_23
      · exact prime_151
      · exact prime_1049450347964387)
    (by decide +kernel) (by decide +kernel)
private theorem prime_80054765051966899141081 : Nat.Prime 80054765051966899141081 :=
  pocklington_prime (N := 80054765051966899141081) (a := 11) (R := 1) (L := [(2, 3), (3, 1), (5, 1), (7, 1), (241, 1), (395449343271917107, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_7
      · exact prime_241
      · exact prime_395449343271917107)
    (by decide +kernel) (by decide +kernel)
private theorem prime_130530323901899210670077 : Nat.Prime 130530323901899210670077 :=
  pocklington_prime (N := 130530323901899210670077) (a := 3) (R := 17142571871) (L := [(2, 2), (151, 1), (12606615239, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_2
      · exact prime_151
      · exact prime_12606615239)
    (by decide +kernel) (by decide +kernel)
private theorem prime_414194958733796530899181 : Nat.Prime 414194958733796530899181 :=
  pocklington_prime (N := 414194958733796530899181) (a := 7) (R := 9345738209) (L := [(2, 2), (3, 1), (5, 1), (11, 1), (13, 1), (61, 1), (199, 1), (425521, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_11
      · exact prime_13
      · exact prime_61
      · exact prime_199
      · exact prime_425521)
    (by decide +kernel) (by decide +kernel)
private theorem prime_9716134201585679932947173 : Nat.Prime 9716134201585679932947173 :=
  pocklington_prime (N := 9716134201585679932947173) (a := 3) (R := 1) (L := [(2, 2), (163, 1), (223, 1), (162751, 1), (410598520605907, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_163
      · exact prime_223
      · exact prime_162751
      · exact prime_410598520605907)
    (by decide +kernel) (by decide +kernel)
private theorem prime_408946876729703992293841657 : Nat.Prime 408946876729703992293841657 :=
  pocklington_prime (N := 408946876729703992293841657) (a := 5) (R := 1) (L := [(2, 3), (3, 2), (11, 2), (13, 2), (31, 1), (47, 1), (190635058729632311, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_11
      · exact prime_13
      · exact prime_31
      · exact prime_47
      · exact prime_190635058729632311)
    (by decide +kernel) (by decide +kernel)
private theorem prime_215656329382891550920192462661 : Nat.Prime 215656329382891550920192462661 :=
  pocklington_prime (N := 215656329382891550920192462661) (a := 3) (R := 1) (L := [(2, 2), (5, 1), (13, 2), (797, 1), (80054765051966899141081, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_13
      · exact prime_797
      · exact prime_80054765051966899141081)
    (by decide +kernel) (by decide +kernel)
private theorem prime_106646454159157789533685339377679881781493 : Nat.Prime 106646454159157789533685339377679881781493 :=
  pocklington_prime (N := 106646454159157789533685339377679881781493) (a := 3) (R := 20302535576419396913) (L := [(2, 2), (7, 1), (19, 1), (181, 1), (2113, 1), (62219, 1), (414938191, 1)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_19
      · exact prime_181
      · exact prime_2113
      · exact prime_62219
      · exact prime_414938191)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2854495385411919762116496381035264358442074113 : Nat.Prime 2854495385411919762116496381035264358442074113 :=
  pocklington_prime (N := 2854495385411919762116496381035264358442074113) (a := 3) (R := 37778931862957161709567) (L := [(2, 76)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; exact prime_2)
    (by decide +kernel) (by decide +kernel)
private theorem prime_182687704666362864775461208552445184771578920961 : Nat.Prime 182687704666362864775461208552445184771578920961 :=
  pocklington_prime (N := 182687704666362864775461208552445184771578920961) (a := 3) (R := 302231454903657293676545) (L := [(2, 79)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; exact prime_2)
    (by decide +kernel) (by decide +kernel)
private theorem prime_11692013098647223345629483497433542615764159168513 : Nat.Prime 11692013098647223345629483497433542615764159168513 :=
  pocklington_prime (N := 11692013098647223345629483497433542615764159168513) (a := 5) (R := 2417851639229258349412353) (L := [(2, 82)])
    (by decide) (by decide +kernel) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; exact prime_2)
    (by decide +kernel) (by decide +kernel)

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (hL : ∀ r ∈ L, r.Prime) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons r rs ih =>
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hL r (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun s hs => hL s (by simp [hs])) h))

private theorem check_case (d : ℕ) (L_facs M_facs : List ℕ)
    (hLprod : L_facs.prod = 2 ^ d - 2 ^ ((d + 1) / 2) + 1)
    (hMprod : M_facs.prod = 2 ^ d + 2 ^ ((d + 1) / 2) + 1)
    (hLprime : ∀ r ∈ L_facs, r.Prime)
    (hMprime : ∀ r ∈ M_facs, r.Prime)
    (hpairs : ∀ p ∈ L_facs ++ M_facs, ∀ q ∈ L_facs ++ M_facs,
      605 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      (p - 1) % (4 * d) = 0 → (q - 1) % (4 * d) = 0 →
      (p * q - 4).sqrt ^ 2 ≠ p * q - 4) :
    ∀ p q n : ℕ, p.Prime → q.Prime → 605 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * d ∣ p - 1 → 4 * d ∣ q - 1 →
      (p ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ p ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) →
      (q ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ q ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 := by
  intro p q n hp hq h605 hlt hmod8 hdp hdq hpa hqa _ hEq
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
  have hbad := hpairs p hpm q hqm h605 hlt hmod8
    (Nat.mod_eq_zero_of_dvd hdp) (Nat.mod_eq_zero_of_dvd hdq)
  have hsub : p * q - 4 = n ^ 2 := by omega
  rw [hsub, Nat.sqrt_eq'] at hbad
  exact hbad rfl

private theorem case_151 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 605 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 151 ∣ p - 1 → 4 * 151 ∣ q - 1 →
      (p ∣ 2 ^ 151 - 2 ^ ((151 + 1) / 2) + 1 ∨ p ∣ 2 ^ 151 + 2 ^ ((151 + 1) / 2) + 1) →
      (q ∣ 2 ^ 151 - 2 ^ ((151 + 1) / 2) + 1 ∨ q ∣ 2 ^ 151 + 2 ^ ((151 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 151 [2854495385411919762116496381035264358442074113] [5, 4373689270176379261201, 130530323901899210670077]
    (by decide +kernel) (by decide +kernel)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; exact prime_2854495385411919762116496381035264358442074113)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact prime_5
      · exact prime_4373689270176379261201
      · exact prime_130530323901899210670077)
    (by decide +kernel)

private theorem case_157 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 605 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 157 ∣ p - 1 → 4 * 157 ∣ q - 1 →
      (p ∣ 2 ^ 157 - 2 ^ ((157 + 1) / 2) + 1 ∨ p ∣ 2 ^ 157 + 2 ^ ((157 + 1) / 2) + 1) →
      (q ∣ 2 ^ 157 - 2 ^ ((157 + 1) / 2) + 1 ∨ q ∣ 2 ^ 157 + 2 ^ ((157 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 157 [5, 2790467761, 5941035366826969, 2203942033439148343973] [182687704666362864775461208552445184771578920961]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_2790467761
      · exact prime_5941035366826969
      · exact prime_2203942033439148343973)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; exact prime_182687704666362864775461208552445184771578920961)
    (by decide +kernel)

private theorem case_163 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 605 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 163 ∣ p - 1 → 4 * 163 ∣ q - 1 →
      (p ∣ 2 ^ 163 - 2 ^ ((163 + 1) / 2) + 1 ∨ p ∣ 2 ^ 163 + 2 ^ ((163 + 1) / 2) + 1) →
      (q ∣ 2 ^ 163 - 2 ^ ((163 + 1) / 2) + 1 ∨ q ∣ 2 ^ 163 + 2 ^ ((163 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 163 [5, 653, 9781, 7807049, 4826612561, 9716134201585679932947173] [11692013098647223345629483497433542615764159168513]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_653
      · exact prime_9781
      · exact prime_7807049
      · exact prime_4826612561
      · exact prime_9716134201585679932947173)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; exact prime_11692013098647223345629483497433542615764159168513)
    (by decide +kernel)

private theorem case_169 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 605 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 169 ∣ p - 1 → 4 * 169 ∣ q - 1 →
      (p ∣ 2 ^ 169 - 2 ^ ((169 + 1) / 2) + 1 ∨ p ∣ 2 ^ 169 + 2 ^ ((169 + 1) / 2) + 1) →
      (q ∣ 2 ^ 169 - 2 ^ ((169 + 1) / 2) + 1 ∨ q ∣ 2 ^ 169 + 2 ^ ((169 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 169 [53, 157, 677, 615946323850313, 215656329382891550920192462661] [5, 1613, 180201997, 1259036730797, 408946876729703992293841657]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact prime_53
      · exact prime_157
      · exact prime_677
      · exact prime_615946323850313
      · exact prime_215656329382891550920192462661)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_1613
      · exact prime_180201997
      · exact prime_1259036730797
      · exact prime_408946876729703992293841657)
    (by decide +kernel)

private theorem case_181 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 605 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 181 ∣ p - 1 → 4 * 181 ∣ q - 1 →
      (p ∣ 2 ^ 181 - 2 ^ ((181 + 1) / 2) + 1 ∨ p ∣ 2 ^ 181 + 2 ^ ((181 + 1) / 2) + 1) →
      (q ∣ 2 ^ 181 - 2 ^ ((181 + 1) / 2) + 1 ∨ q ∣ 2 ^ 181 + 2 ^ ((181 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 181 [5, 9413, 178925762979037, 3830538323149121, 95016376135553173181] [28739737348957, 106646454159157789533685339377679881781493]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_9413
      · exact prime_178925762979037
      · exact prime_3830538323149121
      · exact prime_95016376135553173181)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact prime_28739737348957
      · exact prime_106646454159157789533685339377679881781493)
    (by decide +kernel)

private theorem case_183 :
    ∀ p q n : ℕ, p.Prime → q.Prime → 605 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * 183 ∣ p - 1 → 4 * 183 ∣ q - 1 →
      (p ∣ 2 ^ 183 - 2 ^ ((183 + 1) / 2) + 1 ∨ p ∣ 2 ^ 183 + 2 ^ ((183 + 1) / 2) + 1) →
      (q ∣ 2 ^ 183 - 2 ^ ((183 + 1) / 2) + 1 ∨ q ∣ 2 ^ 183 + 2 ^ ((183 + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2 :=
  check_case 183 [13, 3456749, 5080081, 667055378149, 4209508589941, 19125556519918081] [5, 733, 1709, 368140581013, 12836737570021, 414194958733796530899181]
    (by decide +kernel) (by decide +kernel)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_13
      · exact prime_3456749
      · exact prime_5080081
      · exact prime_667055378149
      · exact prime_4209508589941
      · exact prime_19125556519918081)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_5
      · exact prime_733
      · exact prime_1709
      · exact prime_368140581013
      · exact prime_12836737570021
      · exact prime_414194958733796530899181)
    (by decide +kernel)

private def badPrimes : List ℕ := [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191]

private def admCheck (d : ℕ) : Bool :=
  decide (150 < d) && d % 2 == 1 && d % 9 != 0 && badPrimes.all (fun r => d % r != 0)

private theorem badPrimes_prop : ∀ r ∈ badPrimes, r.Prime ∧ r ≠ 3 ∧ r % 3 ≠ 1 := by
  decide +kernel

private theorem admCheck_cover : ∀ j : Fin 193, admCheck j.val = true → j.val ∈ ([151, 157, 163, 169, 181, 183] : List ℕ) := by
  decide +kernel

private theorem admissible_range {d : ℕ} (hlo : 150 < d) (hhi : d ≤ 192)
    (hdodd : d % 2 = 1) (hnot9 : ¬ (9 ∣ d))
    (hprim3 : ∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) :
    d ∈ ([151, 157, 163, 169, 181, 183] : List ℕ) := by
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

end OMA.P_mo_239499_R2_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_mo_239499_R2_H1_R2_H2_R1.H2 := by
  intro d hlo hhi hdodd hnot9 hprim3
  have hmem := OMA.P_mo_239499_R2_H1_R2_H2_R1_H2.admissible_range hlo hhi hdodd hnot9 hprim3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_mo_239499_R2_H1_R2_H2_R1_H2.case_151
  · exact OMA.P_mo_239499_R2_H1_R2_H2_R1_H2.case_157
  · exact OMA.P_mo_239499_R2_H1_R2_H2_R1_H2.case_163
  · exact OMA.P_mo_239499_R2_H1_R2_H2_R1_H2.case_169
  · exact OMA.P_mo_239499_R2_H1_R2_H2_R1_H2.case_181
  · exact OMA.P_mo_239499_R2_H1_R2_H2_R1_H2.case_183
