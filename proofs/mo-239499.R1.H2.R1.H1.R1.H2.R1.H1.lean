import OMAReductions.R_mo_239499_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1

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
    have hv1 : (v : ZMod p) = 1 := by
      have h1 := zmod_cast_mod_of_dvd (x := a ^ ((N - 1) / x.1)) hpN
      push_cast at h1
      change ((a ^ ((N - 1) / x.1) % N : ℕ) : ZMod p) = 1
      rw [h1]
      exact hpow1
    have hpv : p ∣ v - 1 := by
      apply (ZMod.natCast_eq_zero_iff (v - 1) p).mp
      rw [Nat.cast_sub hvpos, hv1, Nat.cast_one, sub_self]
    have hp1 : p ∣ 1 := hgcdx ▸ Nat.dvd_gcd hpv hpN
    exact hp.not_dvd_one hp1
  have hcop : Nat.Coprime F t := coprime_prod_of_forall hnotdvd
  have hFd : F ∣ d := hcop.dvd_of_dvd_mul_right (by rw [← ht]; exact ⟨R, hF.symm⟩)
  have hFp : F ∣ p - 1 := hFd.trans hdp
  have hF_le : F ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hFp
  have hp_sq : p ^ 2 ≤ N :=
    Nat.minFac_sq_le_self (by omega) hnotprime
  have hFp_sq : F ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

private theorem prime_mem_of_dvd_prod {p : ℕ} (hp : p.Prime) {L : List ℕ}
    (hL : ∀ r ∈ L, r.Prime) (hd : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons r rs ih =>
    simp only [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hL r (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun s hs => hL s (by simp [hs])) h))

private theorem not_sq_add_four {p q n s : ℕ}
    (hlo : s ^ 2 < p * q - 4) (hhi : p * q - 4 < (s + 1) ^ 2) (hge : 4 ≤ p * q) :
    p * q ≠ 4 + n ^ 2 := by
  intro heq
  have hnsq : n ^ 2 = p * q - 4 := by omega
  rw [← hnsq] at hlo hhi
  have h1 : s < n := by nlinarith
  have h2 : n < s + 1 := by nlinarith
  omega

private theorem admissible_d_cover (d : Fin 151) (h13 : 13 ≤ (d : ℕ))
    (hodd : (d : ℕ) % 2 = 1) (hnot9 : ¬ 9 ∣ (d : ℕ))
    (hpr3 : ∀ r ∈ (d : ℕ).primeFactors, r = 3 ∨ r % 3 = 1) :
    (d : ℕ) ∈ ([13, 19, 21, 31, 37, 39, 43, 49, 57, 61, 67, 73, 79, 91, 93, 97, 103, 109, 111, 127, 129, 133, 139, 147] : List ℕ) := by
  revert d
  decide +kernel

-- Small primes (<= 10000)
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

-- Certified large primes via Pocklington
private theorem prime_12503 : Nat.Prime 12503 := by
  apply pocklington_prime (a := 5) (R := 47) (L := [(2, 1), (7, 1), (19, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_12973 : Nat.Prime 12973 := by
  apply pocklington_prime (a := 14) (R := 47) (L := [(2, 2), (3, 1), (23, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_14449 : Nat.Prime 14449 := by
  apply pocklington_prime (a := 22) (R := 43) (L := [(2, 4), (3, 1), (7, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_14831 : Nat.Prime 14831 := by
  apply pocklington_prime (a := 11) (R := 1) (L := [(2, 1), (5, 1), (1483, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1483
  · decide +kernel
  · decide +kernel

private theorem prime_15727 : Nat.Prime 15727 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 1), (3, 1), (2621, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2621
  · decide +kernel
  · decide +kernel

private theorem prime_16301 : Nat.Prime 16301 := by
  apply pocklington_prime (a := 2) (R := 1) (L := [(2, 2), (5, 2), (163, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_163
  · decide +kernel
  · decide +kernel

private theorem prime_16519 : Nat.Prime 16519 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 1), (3, 1), (2753, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2753
  · decide +kernel
  · decide +kernel

private theorem prime_17029 : Nat.Prime 17029 := by
  apply pocklington_prime (a := 10) (R := 43) (L := [(2, 2), (3, 2), (11, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_18797 : Nat.Prime 18797 := by
  apply pocklington_prime (a := 3) (R := 127) (L := [(2, 2), (37, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_37
  · decide +kernel
  · decide +kernel

private theorem prime_21841 : Nat.Prime 21841 := by
  apply pocklington_prime (a := 11) (R := 91) (L := [(2, 4), (3, 1), (5, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_22277 : Nat.Prime 22277 := by
  apply pocklington_prime (a := 2) (R := 1) (L := [(2, 2), (5569, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_5569
  · decide +kernel
  · decide +kernel

private theorem prime_25391 : Nat.Prime 25391 := by
  apply pocklington_prime (a := 7) (R := 1) (L := [(2, 1), (5, 1), (2539, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_2539
  · decide +kernel
  · decide +kernel

private theorem prime_26417 : Nat.Prime 26417 := by
  apply pocklington_prime (a := 3) (R := 127) (L := [(2, 4), (13, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_32603 : Nat.Prime 32603 := by
  apply pocklington_prime (a := 2) (R := 1) (L := [(2, 1), (16301, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_16301
  · decide +kernel
  · decide +kernel

private theorem prime_39367 : Nat.Prime 39367 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 1), (3, 9)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_39937 : Nat.Prime 39937 := by
  apply pocklington_prime (a := 5) (R := 39) (L := [(2, 10)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_41201 : Nat.Prime 41201 := by
  apply pocklington_prime (a := 3) (R := 103) (L := [(2, 4), (5, 2)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_46957 : Nat.Prime 46957 := by
  apply pocklington_prime (a := 5) (R := 43) (L := [(2, 2), (3, 1), (7, 1), (13, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_49477 : Nat.Prime 49477 := by
  apply pocklington_prime (a := 11) (R := 31) (L := [(2, 2), (3, 1), (7, 1), (19, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_65699 : Nat.Prime 65699 := by
  apply pocklington_prime (a := 2) (R := 1) (L := [(2, 1), (107, 1), (307, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_107
    · exact prime_307
  · decide +kernel
  · decide +kernel

private theorem prime_78941 : Nat.Prime 78941 := by
  apply pocklington_prime (a := 2) (R := 1) (L := [(2, 2), (5, 1), (3947, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_3947
  · decide +kernel
  · decide +kernel

private theorem prime_83761 : Nat.Prime 83761 := by
  apply pocklington_prime (a := 11) (R := 1) (L := [(2, 4), (3, 1), (5, 1), (349, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_349
  · decide +kernel
  · decide +kernel

private theorem prime_101653 : Nat.Prime 101653 := by
  apply pocklington_prime (a := 5) (R := 197) (L := [(2, 2), (3, 1), (43, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_101863 : Nat.Prime 101863 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 1), (3, 2), (5659, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5659
  · decide +kernel
  · decide +kernel

private theorem prime_109717 : Nat.Prime 109717 := by
  apply pocklington_prime (a := 5) (R := 223) (L := [(2, 2), (3, 1), (41, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_131101 : Nat.Prime 131101 := by
  apply pocklington_prime (a := 17) (R := 23) (L := [(2, 2), (3, 1), (5, 2), (19, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_160969 : Nat.Prime 160969 := by
  apply pocklington_prime (a := 11) (R := 353) (L := [(2, 3), (3, 1), (19, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_162917 : Nat.Prime 162917 := by
  apply pocklington_prime (a := 2) (R := 241) (L := [(2, 2), (13, 2)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_185243 : Nat.Prime 185243 := by
  apply pocklington_prime (a := 2) (R := 1) (L := [(2, 1), (23, 1), (4027, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_4027
  · decide +kernel
  · decide +kernel

private theorem prime_210599 : Nat.Prime 210599 := by
  apply pocklington_prime (a := 7) (R := 1) (L := [(2, 1), (29, 1), (3631, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_3631
  · decide +kernel
  · decide +kernel

private theorem prime_281651 : Nat.Prime 281651 := by
  apply pocklington_prime (a := 6) (R := 131) (L := [(2, 1), (5, 2), (43, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_302663 : Nat.Prime 302663 := by
  apply pocklington_prime (a := 5) (R := 1) (L := [(2, 1), (41, 1), (3691, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_3691
  · decide +kernel
  · decide +kernel

private theorem prime_384773 : Nat.Prime 384773 := by
  apply pocklington_prime (a := 3) (R := 107) (L := [(2, 2), (29, 1), (31, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_442243 : Nat.Prime 442243 := by
  apply pocklington_prime (a := 5) (R := 311) (L := [(2, 1), (3, 2), (79, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_79
  · decide +kernel
  · decide +kernel

private theorem prime_500177 : Nat.Prime 500177 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 4), (43, 1), (727, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_727
  · decide +kernel
  · decide +kernel

private theorem prime_506797 : Nat.Prime 506797 := by
  apply pocklington_prime (a := 2) (R := 269) (L := [(2, 2), (3, 1), (157, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_157
  · decide +kernel
  · decide +kernel

private theorem prime_525313 : Nat.Prime 525313 := by
  apply pocklington_prime (a := 5) (R := 513) (L := [(2, 10)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_540961 : Nat.Prime 540961 := by
  apply pocklington_prime (a := 13) (R := 23) (L := [(2, 5), (3, 1), (5, 1), (7, 2)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_631529 : Nat.Prime 631529 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 3), (78941, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_78941
  · decide +kernel
  · decide +kernel

private theorem prime_635263 : Nat.Prime 635263 := by
  apply pocklington_prime (a := 5) (R := 443) (L := [(2, 1), (3, 1), (239, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_239
  · decide +kernel
  · decide +kernel

private theorem prime_658303 : Nat.Prime 658303 := by
  apply pocklington_prime (a := 6) (R := 1) (L := [(2, 1), (3, 1), (109717, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_109717
  · decide +kernel
  · decide +kernel

private theorem prime_855739 : Nat.Prime 855739 := by
  apply pocklington_prime (a := 2) (R := 53) (L := [(2, 1), (3, 3), (13, 1), (23, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_1066133 : Nat.Prime 1066133 := by
  apply pocklington_prime (a := 2) (R := 1) (L := [(2, 2), (193, 1), (1381, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_193
    · exact prime_1381
  · decide +kernel
  · decide +kernel

private theorem prime_1408349 : Nat.Prime 1408349 := by
  apply pocklington_prime (a := 3) (R := 149) (L := [(2, 2), (17, 1), (139, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_139
  · decide +kernel
  · decide +kernel

private theorem prime_1574681 : Nat.Prime 1574681 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 3), (5, 1), (39367, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_39367
  · decide +kernel
  · decide +kernel

private theorem prime_1916977 : Nat.Prime 1916977 := by
  apply pocklington_prime (a := 7) (R := 1) (L := [(2, 4), (3, 1), (39937, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_39937
  · decide +kernel
  · decide +kernel

private theorem prime_3456749 : Nat.Prime 3456749 := by
  apply pocklington_prime (a := 3) (R := 457) (L := [(2, 2), (31, 1), (61, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_61
  · decide +kernel
  · decide +kernel

private theorem prime_5690317 : Nat.Prime 5690317 := by
  apply pocklington_prime (a := 2) (R := 1) (L := [(2, 2), (3, 1), (173, 1), (2741, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_173
    · exact prime_2741
  · decide +kernel
  · decide +kernel

private theorem prime_6396799 : Nat.Prime 6396799 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 1), (3, 1), (1066133, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1066133
  · decide +kernel
  · decide +kernel

private theorem prime_15152453 : Nat.Prime 15152453 := by
  apply pocklington_prime (a := 11) (R := 197) (L := [(2, 2), (7, 1), (41, 1), (67, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_41
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_15767761 : Nat.Prime 15767761 := by
  apply pocklington_prime (a := 19) (R := 1) (L := [(2, 4), (3, 1), (5, 1), (65699, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_65699
  · decide +kernel
  · decide +kernel

private theorem prime_17325013 : Nat.Prime 17325013 := by
  apply pocklington_prime (a := 7) (R := 131) (L := [(2, 2), (3, 1), (103, 1), (107, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_103
    · exact prime_107
  · decide +kernel
  · decide +kernel

private theorem prime_32575469 : Nat.Prime 32575469 := by
  apply pocklington_prime (a := 2) (R := 1) (L := [(2, 2), (17, 1), (29, 1), (16519, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_29
    · exact prime_16519
  · decide +kernel
  · decide +kernel

private theorem prime_36558773 : Nat.Prime 36558773 := by
  apply pocklington_prime (a := 2) (R := 1) (L := [(2, 2), (17, 1), (43, 1), (12503, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_43
    · exact prime_12503
  · decide +kernel
  · decide +kernel

private theorem prime_42875177 : Nat.Prime 42875177 := by
  apply pocklington_prime (a := 3) (R := 1951) (L := [(2, 3), (41, 1), (67, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_53090113 : Nat.Prime 53090113 := by
  apply pocklington_prime (a := 5) (R := 2447) (L := [(2, 6), (3, 1), (113, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_113
  · decide +kernel
  · decide +kernel

private theorem prime_72118729 : Nat.Prime 72118729 := by
  apply pocklington_prime (a := 13) (R := 239) (L := [(2, 3), (3, 3), (11, 1), (127, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_127
  · decide +kernel
  · decide +kernel

private theorem prime_140385293 : Nat.Prime 140385293 := by
  apply pocklington_prime (a := 3) (R := 2683) (L := [(2, 2), (103, 1), (127, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_103
    · exact prime_127
  · decide +kernel
  · decide +kernel

private theorem prime_184481113 : Nat.Prime 184481113 := by
  apply pocklington_prime (a := 15) (R := 2503) (L := [(2, 3), (3, 1), (37, 1), (83, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_83
  · decide +kernel
  · decide +kernel

private theorem prime_231769777 : Nat.Prime 231769777 := by
  apply pocklington_prime (a := 5) (R := 181) (L := [(2, 4), (3, 1), (7, 1), (37, 1), (103, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_37
    · exact prime_103
  · decide +kernel
  · decide +kernel

private theorem prime_311570027 : Nat.Prime 311570027 := by
  apply pocklington_prime (a := 2) (R := 1163) (L := [(2, 1), (29, 1), (31, 1), (149, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_31
    · exact prime_149
  · decide +kernel
  · decide +kernel

private theorem prime_520379897 : Nat.Prime 520379897 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 3), (103, 1), (631529, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_103
    · exact prime_631529
  · decide +kernel
  · decide +kernel

private theorem prime_530901131 : Nat.Prime 530901131 := by
  apply pocklington_prime (a := 2) (R := 1) (L := [(2, 1), (5, 1), (53090113, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_53090113
  · decide +kernel
  · decide +kernel

private theorem prime_568210697 : Nat.Prime 568210697 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 3), (83, 1), (855739, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_83
    · exact prime_855739
  · decide +kernel
  · decide +kernel

private theorem prime_666184021 : Nat.Prime 666184021 := by
  apply pocklington_prime (a := 7) (R := 1) (L := [(2, 2), (3, 1), (5, 1), (109, 1), (101863, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_109
    · exact prime_101863
  · decide +kernel
  · decide +kernel

private theorem prime_1061802263 : Nat.Prime 1061802263 := by
  apply pocklington_prime (a := 5) (R := 1) (L := [(2, 1), (530901131, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_530901131
  · decide +kernel
  · decide +kernel

private theorem prime_1398316729 : Nat.Prime 1398316729 := by
  apply pocklington_prime (a := 7) (R := 1) (L := [(2, 3), (3, 1), (37, 1), (1574681, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_1574681
  · decide +kernel
  · decide +kernel

private theorem prime_1715373901 : Nat.Prime 1715373901 := by
  apply pocklington_prime (a := 2) (R := 18871) (L := [(2, 2), (3, 2), (5, 2), (101, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_101
  · decide +kernel
  · decide +kernel

private theorem prime_2559066073 : Nat.Prime 2559066073 := by
  apply pocklington_prime (a := 15) (R := 1) (L := [(2, 3), (3, 1), (19, 1), (67, 1), (83761, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_67
    · exact prime_83761
  · decide +kernel
  · decide +kernel

private theorem prime_3555339061 : Nat.Prime 3555339061 := by
  apply pocklington_prime (a := 6) (R := 13289) (L := [(2, 2), (3, 1), (5, 1), (7, 3), (13, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_4345052821 : Nat.Prime 4345052821 := by
  apply pocklington_prime (a := 6) (R := 1979) (L := [(2, 2), (3, 1), (5, 1), (23, 1), (37, 1), (43, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_23
    · exact prime_37
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_4959325597 : Nat.Prime 4959325597 := by
  apply pocklington_prime (a := 6) (R := 1) (L := [(2, 2), (3, 1), (23, 1), (97, 1), (185243, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_97
    · exact prime_185243
  · decide +kernel
  · decide +kernel

private theorem prime_15736774913 : Nat.Prime 15736774913 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 8), (139, 1), (442243, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_139
    · exact prime_442243
  · decide +kernel
  · decide +kernel

private theorem prime_19707683773 : Nat.Prime 19707683773 := by
  apply pocklington_prime (a := 5) (R := 1) (L := [(2, 2), (3, 1), (7, 3), (17, 1), (281651, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_281651
  · decide +kernel
  · decide +kernel

private theorem prime_22754797097 : Nat.Prime 22754797097 := by
  apply pocklington_prime (a := 3) (R := 127681) (L := [(2, 3), (22277, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_22277
  · decide +kernel
  · decide +kernel

private theorem prime_46531191151 : Nat.Prime 46531191151 := by
  apply pocklington_prime (a := 6) (R := 51521) (L := [(2, 1), (3, 4), (5, 2), (223, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_223
  · decide +kernel
  · decide +kernel

private theorem prime_275415303169 : Nat.Prime 275415303169 := by
  apply pocklington_prime (a := 7) (R := 174763) (L := [(2, 10), (3, 4), (19, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_368140581013 : Nat.Prime 368140581013 := by
  apply pocklington_prime (a := 6) (R := 38767) (L := [(2, 2), (3, 1), (61, 1), (12973, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_61
    · exact prime_12973
  · decide +kernel
  · decide +kernel

private theorem prime_394563864677 : Nat.Prime 394563864677 := by
  apply pocklington_prime (a := 3) (R := 68567) (L := [(2, 2), (97, 1), (14831, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_97
    · exact prime_14831
  · decide +kernel
  · decide +kernel

private theorem prime_492717674609 : Nat.Prime 492717674609 := by
  apply pocklington_prime (a := 3) (R := 213641) (L := [(2, 4), (17, 1), (61, 1), (139, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_61
    · exact prime_139
  · decide +kernel
  · decide +kernel

private theorem prime_667055378149 : Nat.Prime 667055378149 := by
  apply pocklington_prime (a := 6) (R := 3461) (L := [(2, 2), (3, 1), (61, 1), (251, 1), (1049, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_61
    · exact prime_251
    · exact prime_1049
  · decide +kernel
  · decide +kernel

private theorem prime_1759217765581 : Nat.Prime 1759217765581 := by
  apply pocklington_prime (a := 6) (R := 233017) (L := [(2, 2), (3, 3), (5, 1), (11, 1), (31, 1), (41, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_31
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_2792688414613 : Nat.Prime 2792688414613 := by
  apply pocklington_prime (a := 5) (R := 6947) (L := [(2, 2), (3, 1), (31, 1), (67, 1), (127, 2)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_67
    · exact prime_127
  · decide +kernel
  · decide +kernel

private theorem prime_4746181497403 : Nat.Prime 4746181497403 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 1), (3, 1), (17, 1), (46531191151, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_46531191151
  · decide +kernel
  · decide +kernel

private theorem prime_4981857697937 : Nat.Prime 4981857697937 := by
  apply pocklington_prime (a := 5) (R := 148471) (L := [(2, 4), (7, 2), (127, 1), (337, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_127
    · exact prime_337
  · decide +kernel
  · decide +kernel

private theorem prime_5364759977671 : Nat.Prime 5364759977671 := by
  apply pocklington_prime (a := 6) (R := 1725497) (L := [(2, 1), (3, 1), (5, 1), (37, 1), (2801, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_37
    · exact prime_2801
  · decide +kernel
  · decide +kernel

private theorem prime_7390441040441 : Nat.Prime 7390441040441 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 3), (5, 1), (593, 1), (311570027, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_593
    · exact prime_311570027
  · decide +kernel
  · decide +kernel

private theorem prime_8988357880501 : Nat.Prime 8988357880501 := by
  apply pocklington_prime (a := 6) (R := 50789) (L := [(2, 2), (3, 1), (5, 3), (127, 1), (929, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_127
    · exact prime_929
  · decide +kernel
  · decide +kernel

private theorem prime_9739278030221 : Nat.Prime 9739278030221 := by
  apply pocklington_prime (a := 3) (R := 10607) (L := [(2, 2), (5, 1), (17, 2), (67, 1), (2371, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_67
    · exact prime_2371
  · decide +kernel
  · decide +kernel

private theorem prime_12763660054721 : Nat.Prime 12763660054721 := by
  apply pocklington_prime (a := 3) (R := 653651) (L := [(2, 6), (5, 1), (139, 1), (439, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_139
    · exact prime_439
  · decide +kernel
  · decide +kernel

private theorem prime_14780882080883 : Nat.Prime 14780882080883 := by
  apply pocklington_prime (a := 2) (R := 1) (L := [(2, 1), (7390441040441, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_7390441040441
  · decide +kernel
  · decide +kernel

private theorem prime_17637260034881 : Nat.Prime 17637260034881 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 6), (5, 1), (97, 1), (568210697, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_97
    · exact prime_568210697
  · decide +kernel
  · decide +kernel

private theorem prime_23439624889459 : Nat.Prime 23439624889459 := by
  apply pocklington_prime (a := 11) (R := 1061959) (L := [(2, 1), (3, 1), (31, 1), (53, 1), (2239, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_53
    · exact prime_2239
  · decide +kernel
  · decide +kernel

private theorem prime_36721157293049 : Nat.Prime 36721157293049 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 3), (739, 1), (971, 1), (6396799, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_739
    · exact prime_971
    · exact prime_6396799
  · decide +kernel
  · decide +kernel

private theorem prime_74323515777853 : Nat.Prime 74323515777853 := by
  apply pocklington_prime (a := 5) (R := 3441479) (L := [(2, 2), (3, 1), (11, 1), (19, 1), (79, 1), (109, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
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
  apply pocklington_prime (a := 5) (R := 1) (L := [(2, 2), (3, 1), (210599, 1), (32575469, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_210599
    · exact prime_32575469
  · decide +kernel
  · decide +kernel

private theorem prime_126848469231149 : Nat.Prime 126848469231149 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 2), (7, 1), (19, 1), (139, 1), (1715373901, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_19
    · exact prime_139
    · exact prime_1715373901
  · decide +kernel
  · decide +kernel

private theorem prime_649301712182209 : Nat.Prime 649301712182209 := by
  apply pocklington_prime (a := 13) (R := 109097) (L := [(2, 6), (3, 4), (73, 1), (15727, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_73
    · exact prime_15727
  · decide +kernel
  · decide +kernel

private theorem prime_679253585011429 : Nat.Prime 679253585011429 := by
  apply pocklington_prime (a := 6) (R := 10733) (L := [(2, 2), (3, 1), (7, 1), (19, 2), (577, 1), (3617, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_577
    · exact prime_3617
  · decide +kernel
  · decide +kernel

private theorem prime_951088215727633 : Nat.Prime 951088215727633 := by
  apply pocklington_prime (a := 5) (R := 25173179) (L := [(2, 4), (3, 1), (31, 1), (25391, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_25391
  · decide +kernel
  · decide +kernel

private theorem prime_3457622042749267 : Nat.Prime 3457622042749267 := by
  apply pocklington_prime (a := 2) (R := 1) (L := [(2, 1), (3, 1), (7, 1), (82324334351173, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_82324334351173
  · decide +kernel
  · decide +kernel

private theorem prime_8861085190774909 : Nat.Prime 8861085190774909 := by
  apply pocklington_prime (a := 6) (R := 593627) (L := [(2, 2), (3, 2), (7, 1), (13, 1), (1543, 1), (2953, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_1543
    · exact prime_2953
  · decide +kernel
  · decide +kernel

private theorem prime_96758771543686753 : Nat.Prime 96758771543686753 := by
  apply pocklington_prime (a := 5) (R := 1) (L := [(2, 5), (3, 1), (43, 1), (23439624889459, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_23439624889459
  · decide +kernel
  · decide +kernel

private theorem prime_211183720451069147 : Nat.Prime 211183720451069147 := by
  apply pocklington_prime (a := 2) (R := 55511) (L := [(2, 1), (11, 1), (2089, 1), (2539, 1), (32603, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_2089
    · exact prime_2539
    · exact prime_32603
  · decide +kernel
  · decide +kernel

private theorem prime_473000157711296729 : Nat.Prime 473000157711296729 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 3), (103, 1), (107, 1), (5364759977671, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_103
    · exact prime_107
    · exact prime_5364759977671
  · decide +kernel
  · decide +kernel

private theorem prime_556338525912325157 : Nat.Prime 556338525912325157 := by
  apply pocklington_prime (a := 3) (R := 5704499) (L := [(2, 2), (7, 1), (11, 1), (13, 1), (37, 1), (658303, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_37
    · exact prime_658303
  · decide +kernel
  · decide +kernel

private theorem prime_1746518852140345553 : Nat.Prime 1746518852140345553 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 4), (109, 1), (211, 1), (4746181497403, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_109
    · exact prime_211
    · exact prime_4746181497403
  · decide +kernel
  · decide +kernel

private theorem prime_2956572086314968059 : Nat.Prime 2956572086314968059 := by
  apply pocklington_prime (a := 2) (R := 1) (L := [(2, 1), (7, 1), (211183720451069147, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_211183720451069147
  · decide +kernel
  · decide +kernel

private theorem prime_4611545283086450689 : Nat.Prime 4611545283086450689 := by
  apply pocklington_prime (a := 11) (R := 715827883) (L := [(2, 16), (3, 1), (7, 1), (31, 1), (151, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_31
    · exact prime_151
  · decide +kernel
  · decide +kernel

private theorem prime_29571380222412571427 : Nat.Prime 29571380222412571427 := by
  apply pocklington_prime (a := 2) (R := 1071160627) (L := [(2, 1), (13, 1), (1061802263, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_1061802263
  · decide +kernel
  · decide +kernel

private theorem prime_40544859693521152369 : Nat.Prime 40544859693521152369 := by
  apply pocklington_prime (a := 61) (R := 2997507839) (L := [(2, 4), (3, 2), (7, 2), (1916977, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_1916977
  · decide +kernel
  · decide +kernel

private theorem prime_171857646012809566969 : Nat.Prime 171857646012809566969 := by
  apply pocklington_prime (a := 7) (R := 1) (L := [(2, 3), (3, 1), (19, 1), (109, 1), (3457622042749267, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_109
    · exact prime_3457622042749267
  · decide +kernel
  · decide +kernel

private theorem prime_381364611866507317969 : Nat.Prime 381364611866507317969 := by
  apply pocklington_prime (a := 11) (R := 916978591) (L := [(2, 4), (3, 2), (79, 1), (36558773, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_79
    · exact prime_36558773
  · decide +kernel
  · decide +kernel

private theorem prime_1453030298001690873541 : Nat.Prime 1453030298001690873541 := by
  apply pocklington_prime (a := 6) (R := 19839734921) (L := [(2, 2), (3, 1), (5, 1), (37, 1), (109, 1), (302663, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_37
    · exact prime_109
    · exact prime_302663
  · decide +kernel
  · decide +kernel

private theorem prime_9444732965601851473921 : Nat.Prime 9444732965601851473921 := by
  apply pocklington_prime (a := 11) (R := 68719476735) (L := [(2, 37)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_90133566917913517709497 : Nat.Prime 90133566917913517709497 := by
  apply pocklington_prime (a := 7) (R := 1) (L := [(2, 3), (3, 1), (127, 1), (29571380222412571427, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_127
    · exact prime_29571380222412571427
  · decide +kernel
  · decide +kernel

private theorem prime_117070097457656623005977 : Nat.Prime 117070097457656623005977 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 3), (59, 1), (103, 1), (162917, 1), (14780882080883, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_59
    · exact prime_103
    · exact prime_162917
    · exact prime_14780882080883
  · decide +kernel
  · decide +kernel

private theorem prime_604462909806215075725313 : Nat.Prime 604462909806215075725313 := by
  apply pocklington_prime (a := 3) (R := 549755813887) (L := [(2, 40)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_5951631966296685834686149 : Nat.Prime 5951631966296685834686149 := by
  apply pocklington_prime (a := 10) (R := 1) (L := [(2, 2), (3, 2), (43, 1), (139, 2), (5419, 1), (36721157293049, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_139
    · exact prime_5419
    · exact prime_36721157293049
  · decide +kernel
  · decide +kernel

private theorem prime_17059410504738323992180849 : Nat.Prime 17059410504738323992180849 := by
  apply pocklington_prime (a := 37) (R := 364940567) (L := [(2, 4), (3, 1), (7, 2), (17, 1), (43, 1), (127, 1), (337, 1), (635263, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_43
    · exact prime_127
    · exact prime_337
    · exact prime_635263
  · decide +kernel
  · decide +kernel

private theorem prime_449329386292232535250647435097 : Nat.Prime 449329386292232535250647435097 := by
  apply pocklington_prime (a := 5) (R := 136319461) (L := [(2, 3), (3, 1), (7, 1), (17, 1), (19, 1), (677, 1), (5690317, 1), (15767761, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_19
    · exact prime_677
    · exact prime_5690317
    · exact prime_15767761
  · decide +kernel
  · decide +kernel

private theorem prime_4440229063165570528694341031719 : Nat.Prime 4440229063165570528694341031719 := by
  apply pocklington_prime (a := 11) (R := 1) (L := [(2, 1), (3, 1), (11, 1), (22754797097, 1), (2956572086314968059, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_22754797097
    · exact prime_2956572086314968059
  · decide +kernel
  · decide +kernel

private theorem prime_1251163891299967635860272509229764287909 : Nat.Prime 1251163891299967635860272509229764287909 := by
  apply pocklington_prime (a := 3) (R := 1) (L := [(2, 2), (139, 1), (506797, 1), (4440229063165570528694341031719, 1)])
  · decide
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_139
    · exact prime_506797
    · exact prime_4440229063165570528694341031719
  · decide +kernel
  · decide +kernel

-- Case proofs for each admissible d in [13, 150]
private theorem case_d_13 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 13 ∣ p - 1) (hdq : 4 * 13 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 13 - 2 ^ ((13 + 1) / 2) + 1 ∨ p ∣ 2 ^ 13 + 2 ^ ((13 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 13 - 2 ^ ((13 + 1) / 2) + 1 ∨ q ∣ 2 ^ 13 + 2 ^ ((13 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([5, 1613] : List ℕ).prod = 2 ^ 13 - 2 ^ ((13 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([53, 157] : List ℕ).prod = 2 ^ 13 + 2 ^ ((13 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([5, 1613] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_5
    · exact prime_1613
  have hM_pr : ∀ r ∈ ([53, 157] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_53
    · exact prime_157
  have hp_mem : p ∈ ([5, 1613] : List ℕ) ++ ([53, 157] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([5, 1613] : List ℕ) ++ ([53, 157] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([5, 1613] : List ℕ) ++ ([53, 157] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 13) = 0 → r % 8 = 1 → r ∈ ([] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([5, 1613] : List ℕ) ++ ([53, 157] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 13) = 0 → r % 8 = 5 → r ∈ ([157, 1613] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 13) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 13) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  rcases hmod8 with ⟨hp8, _⟩ | ⟨_, hq8⟩
  · exact absurd (hfilt1 p hp_mem h100 hp_blk hp_div hp8) (by simp)
  · exact absurd (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) (by simp)

private theorem case_d_19 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 19 ∣ p - 1) (hdq : 4 * 19 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 19 - 2 ^ ((19 + 1) / 2) + 1 ∨ p ∣ 2 ^ 19 + 2 ^ ((19 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 19 - 2 ^ ((19 + 1) / 2) + 1 ∨ q ∣ 2 ^ 19 + 2 ^ ((19 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([5, 229, 457] : List ℕ).prod = 2 ^ 19 - 2 ^ ((19 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([525313] : List ℕ).prod = 2 ^ 19 + 2 ^ ((19 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([5, 229, 457] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_5
    · exact prime_229
    · exact prime_457
  have hM_pr : ∀ r ∈ ([525313] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; exact prime_525313
  have hp_mem : p ∈ ([5, 229, 457] : List ℕ) ++ ([525313] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([5, 229, 457] : List ℕ) ++ ([525313] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([5, 229, 457] : List ℕ) ++ ([525313] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 19) = 0 → r % 8 = 1 → r ∈ ([457, 525313] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([5, 229, 457] : List ℕ) ++ ([525313] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 19) = 0 → r % 8 = 5 → r ∈ ([229] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 19) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 19) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([457, 525313] : List ℕ), ∀ b ∈ ([229] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl
    · subst hb; exact not_sq_add_four (s := 323) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · subst hb; exact not_sq_add_four (s := 10967) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_21 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 21 ∣ p - 1) (hdq : 4 * 21 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 21 - 2 ^ ((21 + 1) / 2) + 1 ∨ p ∣ 2 ^ 21 + 2 ^ ((21 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 21 - 2 ^ ((21 + 1) / 2) + 1 ∨ q ∣ 2 ^ 21 + 2 ^ ((21 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([5, 29, 14449] : List ℕ).prod = 2 ^ 21 - 2 ^ ((21 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([13, 113, 1429] : List ℕ).prod = 2 ^ 21 + 2 ^ ((21 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([5, 29, 14449] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_14449
  have hM_pr : ∀ r ∈ ([13, 113, 1429] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_13
    · exact prime_113
    · exact prime_1429
  have hp_mem : p ∈ ([5, 29, 14449] : List ℕ) ++ ([13, 113, 1429] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([5, 29, 14449] : List ℕ) ++ ([13, 113, 1429] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([5, 29, 14449] : List ℕ) ++ ([13, 113, 1429] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 21) = 0 → r % 8 = 1 → r ∈ ([14449] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([5, 29, 14449] : List ℕ) ++ ([13, 113, 1429] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 21) = 0 → r % 8 = 5 → r ∈ ([1429] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 21) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 21) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([14449] : List ℕ), ∀ b ∈ ([1429] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    subst ha
    subst hb
    exact not_sq_add_four (s := 4543) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_31 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 31 ∣ p - 1) (hdq : 4 * 31 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 31 - 2 ^ ((31 + 1) / 2) + 1 ∨ p ∣ 2 ^ 31 + 2 ^ ((31 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 31 - 2 ^ ((31 + 1) / 2) + 1 ∨ q ∣ 2 ^ 31 + 2 ^ ((31 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([5581, 384773] : List ℕ).prod = 2 ^ 31 - 2 ^ ((31 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([5, 8681, 49477] : List ℕ).prod = 2 ^ 31 + 2 ^ ((31 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([5581, 384773] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_5581
    · exact prime_384773
  have hM_pr : ∀ r ∈ ([5, 8681, 49477] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_5
    · exact prime_8681
    · exact prime_49477
  have hp_mem : p ∈ ([5581, 384773] : List ℕ) ++ ([5, 8681, 49477] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([5581, 384773] : List ℕ) ++ ([5, 8681, 49477] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([5581, 384773] : List ℕ) ++ ([5, 8681, 49477] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 31) = 0 → r % 8 = 1 → r ∈ ([8681] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([5581, 384773] : List ℕ) ++ ([5, 8681, 49477] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 31) = 0 → r % 8 = 5 → r ∈ ([5581, 49477, 384773] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 31) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 31) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([8681] : List ℕ), ∀ b ∈ ([5581, 49477, 384773] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    subst ha
    rcases hb with rfl | rfl | rfl
    · exact not_sq_add_four (s := 6960) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact not_sq_add_four (s := 20724) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact not_sq_add_four (s := 57794) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_37 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 37 ∣ p - 1) (hdq : 4 * 37 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 37 - 2 ^ ((37 + 1) / 2) + 1 ∨ p ∣ 2 ^ 37 + 2 ^ ((37 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 37 - 2 ^ ((37 + 1) / 2) + 1 ∨ q ∣ 2 ^ 37 + 2 ^ ((37 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([5, 149, 184481113] : List ℕ).prod = 2 ^ 37 - 2 ^ ((37 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([593, 231769777] : List ℕ).prod = 2 ^ 37 + 2 ^ ((37 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([5, 149, 184481113] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_5
    · exact prime_149
    · exact prime_184481113
  have hM_pr : ∀ r ∈ ([593, 231769777] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_593
    · exact prime_231769777
  have hp_mem : p ∈ ([5, 149, 184481113] : List ℕ) ++ ([593, 231769777] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([5, 149, 184481113] : List ℕ) ++ ([593, 231769777] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([5, 149, 184481113] : List ℕ) ++ ([593, 231769777] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 37) = 0 → r % 8 = 1 → r ∈ ([593, 184481113, 231769777] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([5, 149, 184481113] : List ℕ) ++ ([593, 231769777] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 37) = 0 → r % 8 = 5 → r ∈ ([149] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 37) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 37) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([593, 184481113, 231769777] : List ℕ), ∀ b ∈ ([149] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl
    · subst hb; exact not_sq_add_four (s := 297) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · subst hb; exact not_sq_add_four (s := 165794) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · subst hb; exact not_sq_add_four (s := 185832) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_39 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 39 ∣ p - 1) (hdq : 4 * 39 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 39 - 2 ^ ((39 + 1) / 2) + 1 ∨ p ∣ 2 ^ 39 + 2 ^ ((39 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 39 - 2 ^ ((39 + 1) / 2) + 1 ∨ q ∣ 2 ^ 39 + 2 ^ ((39 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([13, 13, 53, 157, 313, 1249] : List ℕ).prod = 2 ^ 39 - 2 ^ ((39 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([5, 1613, 3121, 21841] : List ℕ).prod = 2 ^ 39 + 2 ^ ((39 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([13, 13, 53, 157, 313, 1249] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_13
    · exact prime_53
    · exact prime_157
    · exact prime_313
    · exact prime_1249
  have hM_pr : ∀ r ∈ ([5, 1613, 3121, 21841] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_1613
    · exact prime_3121
    · exact prime_21841
  have hp_mem : p ∈ ([13, 13, 53, 157, 313, 1249] : List ℕ) ++ ([5, 1613, 3121, 21841] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([13, 13, 53, 157, 313, 1249] : List ℕ) ++ ([5, 1613, 3121, 21841] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([13, 13, 53, 157, 313, 1249] : List ℕ) ++ ([5, 1613, 3121, 21841] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 39) = 0 → r % 8 = 1 → r ∈ ([313, 1249, 3121, 21841] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([13, 13, 53, 157, 313, 1249] : List ℕ) ++ ([5, 1613, 3121, 21841] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 39) = 0 → r % 8 = 5 → r ∈ ([157] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 39) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 39) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([313, 1249, 3121, 21841] : List ℕ), ∀ b ∈ ([157] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl
    · subst hb; exact not_sq_add_four (s := 221) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · subst hb; exact not_sq_add_four (s := 442) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · subst hb; exact not_sq_add_four (s := 699) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · subst hb; exact not_sq_add_four (s := 1851) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_43 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 43 ∣ p - 1) (hdq : 4 * 43 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 43 - 2 ^ ((43 + 1) / 2) + 1 ∨ p ∣ 2 ^ 43 + 2 ^ ((43 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 43 - 2 ^ ((43 + 1) / 2) + 1 ∨ q ∣ 2 ^ 43 + 2 ^ ((43 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([5, 1759217765581] : List ℕ).prod = 2 ^ 43 - 2 ^ ((43 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([173, 101653, 500177] : List ℕ).prod = 2 ^ 43 + 2 ^ ((43 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([5, 1759217765581] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_5
    · exact prime_1759217765581
  have hM_pr : ∀ r ∈ ([173, 101653, 500177] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_173
    · exact prime_101653
    · exact prime_500177
  have hp_mem : p ∈ ([5, 1759217765581] : List ℕ) ++ ([173, 101653, 500177] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([5, 1759217765581] : List ℕ) ++ ([173, 101653, 500177] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([5, 1759217765581] : List ℕ) ++ ([173, 101653, 500177] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 43) = 0 → r % 8 = 1 → r ∈ ([500177] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([5, 1759217765581] : List ℕ) ++ ([173, 101653, 500177] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 43) = 0 → r % 8 = 5 → r ∈ ([173, 101653, 1759217765581] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 43) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 43) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([500177] : List ℕ), ∀ b ∈ ([173, 101653, 1759217765581] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    subst ha
    rcases hb with rfl | rfl | rfl
    · exact not_sq_add_four (s := 9302) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact not_sq_add_four (s := 225487) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact not_sq_add_four (s := 938040651) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_49 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 49 ∣ p - 1) (hdq : 4 * 49 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 49 - 2 ^ ((49 + 1) / 2) + 1 ∨ p ∣ 2 ^ 49 + 2 ^ ((49 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 49 - 2 ^ ((49 + 1) / 2) + 1 ∨ q ∣ 2 ^ 49 + 2 ^ ((49 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([113, 4981857697937] : List ℕ).prod = 2 ^ 49 - 2 ^ ((49 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([5, 29, 197, 19707683773] : List ℕ).prod = 2 ^ 49 + 2 ^ ((49 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([113, 4981857697937] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_113
    · exact prime_4981857697937
  have hM_pr : ∀ r ∈ ([5, 29, 197, 19707683773] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_197
    · exact prime_19707683773
  have hp_mem : p ∈ ([113, 4981857697937] : List ℕ) ++ ([5, 29, 197, 19707683773] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([113, 4981857697937] : List ℕ) ++ ([5, 29, 197, 19707683773] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([113, 4981857697937] : List ℕ) ++ ([5, 29, 197, 19707683773] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 49) = 0 → r % 8 = 1 → r ∈ ([4981857697937] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([113, 4981857697937] : List ℕ) ++ ([5, 29, 197, 19707683773] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 49) = 0 → r % 8 = 5 → r ∈ ([197, 19707683773] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 49) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 49) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([4981857697937] : List ℕ), ∀ b ∈ ([197, 19707683773] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    subst ha
    rcases hb with rfl | rfl
    · exact not_sq_add_four (s := 31327718) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact not_sq_add_four (s := 313338277446) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_57 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 57 ∣ p - 1) (hdq : 4 * 57 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 57 - 2 ^ ((57 + 1) / 2) + 1 ∨ p ∣ 2 ^ 57 + 2 ^ ((57 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 57 - 2 ^ ((57 + 1) / 2) + 1 ∨ q ∣ 2 ^ 57 + 2 ^ ((57 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([13, 131101, 160969, 525313] : List ℕ).prod = 2 ^ 57 - 2 ^ ((57 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([5, 229, 457, 275415303169] : List ℕ).prod = 2 ^ 57 + 2 ^ ((57 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([13, 131101, 160969, 525313] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_131101
    · exact prime_160969
    · exact prime_525313
  have hM_pr : ∀ r ∈ ([5, 229, 457, 275415303169] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_229
    · exact prime_457
    · exact prime_275415303169
  have hp_mem : p ∈ ([13, 131101, 160969, 525313] : List ℕ) ++ ([5, 229, 457, 275415303169] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([13, 131101, 160969, 525313] : List ℕ) ++ ([5, 229, 457, 275415303169] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([13, 131101, 160969, 525313] : List ℕ) ++ ([5, 229, 457, 275415303169] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 57) = 0 → r % 8 = 1 → r ∈ ([457, 160969, 525313, 275415303169] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([13, 131101, 160969, 525313] : List ℕ) ++ ([5, 229, 457, 275415303169] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 57) = 0 → r % 8 = 5 → r ∈ ([229, 131101] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 57) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 57) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([457, 160969, 525313, 275415303169] : List ℕ), ∀ b ∈ ([229, 131101] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl
    · rcases hb with rfl | rfl
      · exact not_sq_add_four (s := 323) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 7740) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rcases hb with rfl | rfl
      · exact not_sq_add_four (s := 6071) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 145269) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rcases hb with rfl | rfl
      · exact not_sq_add_four (s := 10967) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 262429) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rcases hb with rfl | rfl
      · exact not_sq_add_four (s := 7941668) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 190019003) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_61 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 61 ∣ p - 1) (hdq : 4 * 61 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 61 - 2 ^ ((61 + 1) / 2) + 1 ∨ p ∣ 2 ^ 61 + 2 ^ ((61 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 61 - 2 ^ ((61 + 1) / 2) + 1 ∨ q ∣ 2 ^ 61 + 2 ^ ((61 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([5, 733, 1709, 368140581013] : List ℕ).prod = 2 ^ 61 - 2 ^ ((61 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([3456749, 667055378149] : List ℕ).prod = 2 ^ 61 + 2 ^ ((61 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([5, 733, 1709, 368140581013] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_733
    · exact prime_1709
    · exact prime_368140581013
  have hM_pr : ∀ r ∈ ([3456749, 667055378149] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_3456749
    · exact prime_667055378149
  have hp_mem : p ∈ ([5, 733, 1709, 368140581013] : List ℕ) ++ ([3456749, 667055378149] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([5, 733, 1709, 368140581013] : List ℕ) ++ ([3456749, 667055378149] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([5, 733, 1709, 368140581013] : List ℕ) ++ ([3456749, 667055378149] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 61) = 0 → r % 8 = 1 → r ∈ ([] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([5, 733, 1709, 368140581013] : List ℕ) ++ ([3456749, 667055378149] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 61) = 0 → r % 8 = 5 → r ∈ ([733, 1709, 3456749, 368140581013, 667055378149] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 61) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 61) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  rcases hmod8 with ⟨hp8, _⟩ | ⟨_, hq8⟩
  · exact absurd (hfilt1 p hp_mem h100 hp_blk hp_div hp8) (by simp)
  · exact absurd (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) (by simp)

private theorem case_d_67 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 67 ∣ p - 1) (hdq : 4 * 67 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 67 - 2 ^ ((67 + 1) / 2) + 1 ∨ p ∣ 2 ^ 67 + 2 ^ ((67 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 67 - 2 ^ ((67 + 1) / 2) + 1 ∨ q ∣ 2 ^ 67 + 2 ^ ((67 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([5, 269, 42875177, 2559066073] : List ℕ).prod = 2 ^ 67 - 2 ^ ((67 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([15152453, 9739278030221] : List ℕ).prod = 2 ^ 67 + 2 ^ ((67 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([5, 269, 42875177, 2559066073] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_269
    · exact prime_42875177
    · exact prime_2559066073
  have hM_pr : ∀ r ∈ ([15152453, 9739278030221] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_15152453
    · exact prime_9739278030221
  have hp_mem : p ∈ ([5, 269, 42875177, 2559066073] : List ℕ) ++ ([15152453, 9739278030221] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([5, 269, 42875177, 2559066073] : List ℕ) ++ ([15152453, 9739278030221] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([5, 269, 42875177, 2559066073] : List ℕ) ++ ([15152453, 9739278030221] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 67) = 0 → r % 8 = 1 → r ∈ ([42875177, 2559066073] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([5, 269, 42875177, 2559066073] : List ℕ) ++ ([15152453, 9739278030221] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 67) = 0 → r % 8 = 5 → r ∈ ([269, 15152453, 9739278030221] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 67) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 67) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([42875177, 2559066073] : List ℕ), ∀ b ∈ ([269, 15152453, 9739278030221] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl | rfl
      · exact not_sq_add_four (s := 107393) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 25488509) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 20434609597) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rcases hb with rfl | rfl | rfl
      · exact not_sq_add_four (s := 829691) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 196916551) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 157871644010) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_73 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 73 ∣ p - 1) (hdq : 4 * 73 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 73 - 2 ^ ((73 + 1) / 2) + 1 ∨ p ∣ 2 ^ 73 + 2 ^ ((73 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 73 - 2 ^ ((73 + 1) / 2) + 1 ∨ q ∣ 2 ^ 73 + 2 ^ ((73 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([9444732965601851473921] : List ℕ).prod = 2 ^ 73 - 2 ^ ((73 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([5, 293, 9929, 649301712182209] : List ℕ).prod = 2 ^ 73 + 2 ^ ((73 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([9444732965601851473921] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; exact prime_9444732965601851473921
  have hM_pr : ∀ r ∈ ([5, 293, 9929, 649301712182209] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_293
    · exact prime_9929
    · exact prime_649301712182209
  have hp_mem : p ∈ ([9444732965601851473921] : List ℕ) ++ ([5, 293, 9929, 649301712182209] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([9444732965601851473921] : List ℕ) ++ ([5, 293, 9929, 649301712182209] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([9444732965601851473921] : List ℕ) ++ ([5, 293, 9929, 649301712182209] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 73) = 0 → r % 8 = 1 → r ∈ ([9929, 649301712182209, 9444732965601851473921] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([9444732965601851473921] : List ℕ) ++ ([5, 293, 9929, 649301712182209] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 73) = 0 → r % 8 = 5 → r ∈ ([293] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 73) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 73) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([9929, 649301712182209, 9444732965601851473921] : List ℕ), ∀ b ∈ ([293] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl
    · subst hb; exact not_sq_add_four (s := 1705) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · subst hb; exact not_sq_add_four (s := 436171298) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · subst hb; exact not_sq_add_four (s := 1663522395076) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_79 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 79 ∣ p - 1) (hdq : 4 * 79 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 79 - 2 ^ ((79 + 1) / 2) + 1 ∨ p ∣ 2 ^ 79 + 2 ^ ((79 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 79 - 2 ^ ((79 + 1) / 2) + 1 ∨ q ∣ 2 ^ 79 + 2 ^ ((79 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([604462909806215075725313] : List ℕ).prod = 2 ^ 79 - 2 ^ ((79 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([5, 317, 381364611866507317969] : List ℕ).prod = 2 ^ 79 + 2 ^ ((79 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([604462909806215075725313] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; exact prime_604462909806215075725313
  have hM_pr : ∀ r ∈ ([5, 317, 381364611866507317969] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_5
    · exact prime_317
    · exact prime_381364611866507317969
  have hp_mem : p ∈ ([604462909806215075725313] : List ℕ) ++ ([5, 317, 381364611866507317969] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([604462909806215075725313] : List ℕ) ++ ([5, 317, 381364611866507317969] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([604462909806215075725313] : List ℕ) ++ ([5, 317, 381364611866507317969] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 79) = 0 → r % 8 = 1 → r ∈ ([381364611866507317969, 604462909806215075725313] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([604462909806215075725313] : List ℕ) ++ ([5, 317, 381364611866507317969] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 79) = 0 → r % 8 = 5 → r ∈ ([317] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 79) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 79) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([381364611866507317969, 604462909806215075725313] : List ℕ), ∀ b ∈ ([317] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl
    · subst hb; exact not_sq_add_four (s := 347696105761) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · subst hb; exact not_sq_add_four (s := 13842497694006) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_91 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 91 ∣ p - 1) (hdq : 4 * 91 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 91 - 2 ^ ((91 + 1) / 2) + 1 ∨ p ∣ 2 ^ 91 + 2 ^ ((91 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 91 - 2 ^ ((91 + 1) / 2) + 1 ∨ q ∣ 2 ^ 91 + 2 ^ ((91 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([5, 29, 1093, 1093, 1613, 8861085190774909] : List ℕ).prod = 2 ^ 91 - 2 ^ ((91 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([53, 113, 157, 4733, 556338525912325157] : List ℕ).prod = 2 ^ 91 + 2 ^ ((91 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([5, 29, 1093, 1093, 1613, 8861085190774909] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_1093
    · exact prime_1093
    · exact prime_1613
    · exact prime_8861085190774909
  have hM_pr : ∀ r ∈ ([53, 113, 157, 4733, 556338525912325157] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_53
    · exact prime_113
    · exact prime_157
    · exact prime_4733
    · exact prime_556338525912325157
  have hp_mem : p ∈ ([5, 29, 1093, 1093, 1613, 8861085190774909] : List ℕ) ++ ([53, 113, 157, 4733, 556338525912325157] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([5, 29, 1093, 1093, 1613, 8861085190774909] : List ℕ) ++ ([53, 113, 157, 4733, 556338525912325157] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([5, 29, 1093, 1093, 1613, 8861085190774909] : List ℕ) ++ ([53, 113, 157, 4733, 556338525912325157] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 91) = 0 → r % 8 = 1 → r ∈ ([] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([5, 29, 1093, 1093, 1613, 8861085190774909] : List ℕ) ++ ([53, 113, 157, 4733, 556338525912325157] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 91) = 0 → r % 8 = 5 → r ∈ ([1093, 4733, 8861085190774909, 556338525912325157] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 91) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 91) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  rcases hmod8 with ⟨hp8, _⟩ | ⟨_, hq8⟩
  · exact absurd (hfilt1 p hp_mem h100 hp_blk hp_div hp8) (by simp)
  · exact absurd (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) (by simp)

private theorem case_d_93 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 93 ∣ p - 1) (hdq : 4 * 93 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 93 - 2 ^ ((93 + 1) / 2) + 1 ∨ p ∣ 2 ^ 93 + 2 ^ ((93 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 93 - 2 ^ ((93 + 1) / 2) + 1 ∨ q ∣ 2 ^ 93 + 2 ^ ((93 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([5, 8681, 49477, 4611545283086450689] : List ℕ).prod = 2 ^ 93 - 2 ^ ((93 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([13, 373, 5581, 384773, 951088215727633] : List ℕ).prod = 2 ^ 93 + 2 ^ ((93 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([5, 8681, 49477, 4611545283086450689] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_8681
    · exact prime_49477
    · exact prime_4611545283086450689
  have hM_pr : ∀ r ∈ ([13, 373, 5581, 384773, 951088215727633] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_373
    · exact prime_5581
    · exact prime_384773
    · exact prime_951088215727633
  have hp_mem : p ∈ ([5, 8681, 49477, 4611545283086450689] : List ℕ) ++ ([13, 373, 5581, 384773, 951088215727633] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([5, 8681, 49477, 4611545283086450689] : List ℕ) ++ ([13, 373, 5581, 384773, 951088215727633] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([5, 8681, 49477, 4611545283086450689] : List ℕ) ++ ([13, 373, 5581, 384773, 951088215727633] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 93) = 0 → r % 8 = 1 → r ∈ ([951088215727633, 4611545283086450689] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([5, 8681, 49477, 4611545283086450689] : List ℕ) ++ ([13, 373, 5581, 384773, 951088215727633] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 93) = 0 → r % 8 = 5 → r ∈ ([373, 5581, 49477] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 93) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 93) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([951088215727633, 4611545283086450689] : List ℕ), ∀ b ∈ ([373, 5581, 49477] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl | rfl
      · exact not_sq_add_four (s := 595613888) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 2303914784) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 6859809884) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rcases hb with rfl | rfl | rfl
      · exact not_sq_add_four (s := 41474165339) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 160427660410) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 477666647329) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_97 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 97 ∣ p - 1) (hdq : 4 * 97 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 97 - 2 ^ ((97 + 1) / 2) + 1 ∨ p ∣ 2 ^ 97 + 2 ^ ((97 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 97 - 2 ^ ((97 + 1) / 2) + 1 ∨ q ∣ 2 ^ 97 + 2 ^ ((97 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([389, 4657, 4959325597, 17637260034881] : List ℕ).prod = 2 ^ 97 - 2 ^ ((97 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([5, 3881, 5821, 3555339061, 394563864677] : List ℕ).prod = 2 ^ 97 + 2 ^ ((97 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([389, 4657, 4959325597, 17637260034881] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_389
    · exact prime_4657
    · exact prime_4959325597
    · exact prime_17637260034881
  have hM_pr : ∀ r ∈ ([5, 3881, 5821, 3555339061, 394563864677] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_3881
    · exact prime_5821
    · exact prime_3555339061
    · exact prime_394563864677
  have hp_mem : p ∈ ([389, 4657, 4959325597, 17637260034881] : List ℕ) ++ ([5, 3881, 5821, 3555339061, 394563864677] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([389, 4657, 4959325597, 17637260034881] : List ℕ) ++ ([5, 3881, 5821, 3555339061, 394563864677] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([389, 4657, 4959325597, 17637260034881] : List ℕ) ++ ([5, 3881, 5821, 3555339061, 394563864677] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 97) = 0 → r % 8 = 1 → r ∈ ([3881, 4657, 17637260034881] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([389, 4657, 4959325597, 17637260034881] : List ℕ) ++ ([5, 3881, 5821, 3555339061, 394563864677] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 97) = 0 → r % 8 = 5 → r ∈ ([389, 5821, 3555339061, 4959325597, 394563864677] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 97) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 97) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([3881, 4657, 17637260034881] : List ℕ), ∀ b ∈ ([389, 5821, 3555339061, 4959325597, 394563864677] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl
    · rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact not_sq_add_four (s := 1228) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 4753) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 3714602) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 4387156) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 39131858) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact not_sq_add_four (s := 1345) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 5206) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 4069055) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 4805786) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 42865882) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact not_sq_add_four (s := 82830514) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 320416121) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 250412538685) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 295751441504) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 2637996490080) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_103 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 103 ∣ p - 1) (hdq : 4 * 103 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 103 - 2 ^ ((103 + 1) / 2) + 1 ∨ p ∣ 2 ^ 103 + 2 ^ ((103 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 103 - 2 ^ ((103 + 1) / 2) + 1 ∨ q ∣ 2 ^ 103 + 2 ^ ((103 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([41201, 520379897, 473000157711296729] : List ℕ).prod = 2 ^ 103 - 2 ^ ((103 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([5, 17325013, 117070097457656623005977] : List ℕ).prod = 2 ^ 103 + 2 ^ ((103 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([41201, 520379897, 473000157711296729] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_41201
    · exact prime_520379897
    · exact prime_473000157711296729
  have hM_pr : ∀ r ∈ ([5, 17325013, 117070097457656623005977] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_5
    · exact prime_17325013
    · exact prime_117070097457656623005977
  have hp_mem : p ∈ ([41201, 520379897, 473000157711296729] : List ℕ) ++ ([5, 17325013, 117070097457656623005977] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([41201, 520379897, 473000157711296729] : List ℕ) ++ ([5, 17325013, 117070097457656623005977] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([41201, 520379897, 473000157711296729] : List ℕ) ++ ([5, 17325013, 117070097457656623005977] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 103) = 0 → r % 8 = 1 → r ∈ ([41201, 520379897, 473000157711296729, 117070097457656623005977] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([41201, 520379897, 473000157711296729] : List ℕ) ++ ([5, 17325013, 117070097457656623005977] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 103) = 0 → r % 8 = 5 → r ∈ ([17325013] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 103) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 103) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([41201, 520379897, 473000157711296729, 117070097457656623005977] : List ℕ), ∀ b ∈ ([17325013] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl
    · subst hb; exact not_sq_add_four (s := 844871) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · subst hb; exact not_sq_add_four (s := 94950452) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · subst hb; exact not_sq_add_four (s := 2862644560777) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · subst hb; exact not_sq_add_four (s := 1424163249197636) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_109 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 109 ∣ p - 1) (hdq : 4 * 109 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 109 - 2 ^ ((109 + 1) / 2) + 1 ∨ p ∣ 2 ^ 109 + 2 ^ ((109 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 109 - 2 ^ ((109 + 1) / 2) + 1 ∨ q ∣ 2 ^ 109 + 2 ^ ((109 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([5, 74323515777853, 1746518852140345553] : List ℕ).prod = 2 ^ 109 - 2 ^ ((109 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([5669, 666184021, 171857646012809566969] : List ℕ).prod = 2 ^ 109 + 2 ^ ((109 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([5, 74323515777853, 1746518852140345553] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_5
    · exact prime_74323515777853
    · exact prime_1746518852140345553
  have hM_pr : ∀ r ∈ ([5669, 666184021, 171857646012809566969] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact prime_5669
    · exact prime_666184021
    · exact prime_171857646012809566969
  have hp_mem : p ∈ ([5, 74323515777853, 1746518852140345553] : List ℕ) ++ ([5669, 666184021, 171857646012809566969] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([5, 74323515777853, 1746518852140345553] : List ℕ) ++ ([5669, 666184021, 171857646012809566969] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([5, 74323515777853, 1746518852140345553] : List ℕ) ++ ([5669, 666184021, 171857646012809566969] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 109) = 0 → r % 8 = 1 → r ∈ ([1746518852140345553, 171857646012809566969] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([5, 74323515777853, 1746518852140345553] : List ℕ) ++ ([5669, 666184021, 171857646012809566969] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 109) = 0 → r % 8 = 5 → r ∈ ([5669, 666184021, 74323515777853] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 109) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 109) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([1746518852140345553, 171857646012809566969] : List ℕ), ∀ b ∈ ([5669, 666184021, 74323515777853] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl | rfl
      · exact not_sq_add_four (s := 99503846020) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 34110159068394) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 11393305993581085) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rcases hb with rfl | rfl | rfl
      · exact not_sq_add_four (s := 987046602368) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 338361962490478) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 113017982927398450) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_111 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 111 ∣ p - 1) (hdq : 4 * 111 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 111 - 2 ^ ((111 + 1) / 2) + 1 ∨ p ∣ 2 ^ 111 + 2 ^ ((111 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 111 - 2 ^ ((111 + 1) / 2) + 1 ∨ q ∣ 2 ^ 111 + 2 ^ ((111 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([13, 593, 231769777, 1453030298001690873541] : List ℕ).prod = 2 ^ 111 - 2 ^ ((111 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([5, 149, 3109, 184481113, 1398316729, 4345052821] : List ℕ).prod = 2 ^ 111 + 2 ^ ((111 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([13, 593, 231769777, 1453030298001690873541] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_593
    · exact prime_231769777
    · exact prime_1453030298001690873541
  have hM_pr : ∀ r ∈ ([5, 149, 3109, 184481113, 1398316729, 4345052821] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_149
    · exact prime_3109
    · exact prime_184481113
    · exact prime_1398316729
    · exact prime_4345052821
  have hp_mem : p ∈ ([13, 593, 231769777, 1453030298001690873541] : List ℕ) ++ ([5, 149, 3109, 184481113, 1398316729, 4345052821] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([13, 593, 231769777, 1453030298001690873541] : List ℕ) ++ ([5, 149, 3109, 184481113, 1398316729, 4345052821] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([13, 593, 231769777, 1453030298001690873541] : List ℕ) ++ ([5, 149, 3109, 184481113, 1398316729, 4345052821] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 111) = 0 → r % 8 = 1 → r ∈ ([184481113, 231769777, 1398316729] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([13, 593, 231769777, 1453030298001690873541] : List ℕ) ++ ([5, 149, 3109, 184481113, 1398316729, 4345052821] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 111) = 0 → r % 8 = 5 → r ∈ ([3109, 4345052821, 1453030298001690873541] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 111) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 111) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([184481113, 231769777, 1398316729] : List ℕ), ∀ b ∈ ([3109, 4345052821, 1453030298001690873541] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl
    · rcases hb with rfl | rfl | rfl
      · exact not_sq_add_four (s := 757332) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 895310102) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 517741872556270) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rcases hb with rfl | rfl | rfl
      · exact not_sq_add_four (s := 848865) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 1003519767) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 580317592480268) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rcases hb with rfl | rfl | rfl
      · exact not_sq_add_four (s := 2085033) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 2464905687) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 1425411019123824) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_127 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 127 ∣ p - 1) (hdq : 4 * 127 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 127 - 2 ^ ((127 + 1) / 2) + 1 ∨ p ∣ 2 ^ 127 + 2 ^ ((127 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 127 - 2 ^ ((127 + 1) / 2) + 1 ∨ q ∣ 2 ^ 127 + 2 ^ ((127 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([509, 26417, 140385293, 90133566917913517709497] : List ℕ).prod = 2 ^ 127 - 2 ^ ((127 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([5, 18797, 72118729, 2792688414613, 8988357880501] : List ℕ).prod = 2 ^ 127 + 2 ^ ((127 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([509, 26417, 140385293, 90133566917913517709497] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact prime_509
    · exact prime_26417
    · exact prime_140385293
    · exact prime_90133566917913517709497
  have hM_pr : ∀ r ∈ ([5, 18797, 72118729, 2792688414613, 8988357880501] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_18797
    · exact prime_72118729
    · exact prime_2792688414613
    · exact prime_8988357880501
  have hp_mem : p ∈ ([509, 26417, 140385293, 90133566917913517709497] : List ℕ) ++ ([5, 18797, 72118729, 2792688414613, 8988357880501] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([509, 26417, 140385293, 90133566917913517709497] : List ℕ) ++ ([5, 18797, 72118729, 2792688414613, 8988357880501] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([509, 26417, 140385293, 90133566917913517709497] : List ℕ) ++ ([5, 18797, 72118729, 2792688414613, 8988357880501] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 127) = 0 → r % 8 = 1 → r ∈ ([26417, 72118729, 90133566917913517709497] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([509, 26417, 140385293, 90133566917913517709497] : List ℕ) ++ ([5, 18797, 72118729, 2792688414613, 8988357880501] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 127) = 0 → r % 8 = 5 → r ∈ ([509, 18797, 140385293, 2792688414613, 8988357880501] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 127) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 127) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([26417, 72118729, 90133566917913517709497] : List ℕ), ∀ b ∈ ([509, 18797, 140385293, 2792688414613, 8988357880501] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl
    · rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact not_sq_add_four (s := 3666) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 22283) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 1925761) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 271614524) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 487283747) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact not_sq_add_four (s := 191594) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 1164309) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 100620121) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 14191727835) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 25460340652) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact not_sq_add_four (s := 6773328986637) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 41161154713589) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 3557165613364999) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 501712037028615296) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 900084860723860968) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_129 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 129 ∣ p - 1) (hdq : 4 * 129 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 129 - 2 ^ ((129 + 1) / 2) + 1 ∨ p ∣ 2 ^ 129 + 2 ^ ((129 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 129 - 2 ^ ((129 + 1) / 2) + 1 ∨ q ∣ 2 ^ 129 + 2 ^ ((129 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([13, 173, 101653, 500177, 5951631966296685834686149] : List ℕ).prod = 2 ^ 129 - 2 ^ ((129 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([5, 17029, 46957, 1759217765581, 96758771543686753] : List ℕ).prod = 2 ^ 129 + 2 ^ ((129 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([13, 173, 101653, 500177, 5951631966296685834686149] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_173
    · exact prime_101653
    · exact prime_500177
    · exact prime_5951631966296685834686149
  have hM_pr : ∀ r ∈ ([5, 17029, 46957, 1759217765581, 96758771543686753] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_17029
    · exact prime_46957
    · exact prime_1759217765581
    · exact prime_96758771543686753
  have hp_mem : p ∈ ([13, 173, 101653, 500177, 5951631966296685834686149] : List ℕ) ++ ([5, 17029, 46957, 1759217765581, 96758771543686753] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([13, 173, 101653, 500177, 5951631966296685834686149] : List ℕ) ++ ([5, 17029, 46957, 1759217765581, 96758771543686753] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([13, 173, 101653, 500177, 5951631966296685834686149] : List ℕ) ++ ([5, 17029, 46957, 1759217765581, 96758771543686753] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 129) = 0 → r % 8 = 1 → r ∈ ([96758771543686753] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([13, 173, 101653, 500177, 5951631966296685834686149] : List ℕ) ++ ([5, 17029, 46957, 1759217765581, 96758771543686753] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 129) = 0 → r % 8 = 5 → r ∈ ([17029, 46957, 101653, 1759217765581, 5951631966296685834686149] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 129) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 129) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([96758771543686753] : List ℕ), ∀ b ∈ ([17029, 46957, 101653, 1759217765581, 5951631966296685834686149] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    subst ha
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact not_sq_add_four (s := 40591934181) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact not_sq_add_four (s := 67405501521) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact not_sq_add_four (s := 99175699663) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact not_sq_add_four (s := 412576962366352) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact not_sq_add_four (s := 758862700189569339426) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_133 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 133 ∣ p - 1) (hdq : 4 * 133 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 133 - 2 ^ ((133 + 1) / 2) + 1 ∨ p ∣ 2 ^ 133 + 2 ^ ((133 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 133 - 2 ^ ((133 + 1) / 2) + 1 ∨ q ∣ 2 ^ 133 + 2 ^ ((133 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([5, 29, 229, 457, 1597, 449329386292232535250647435097] : List ℕ).prod = 2 ^ 133 - 2 ^ ((133 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([113, 2129, 525313, 126848469231149, 679253585011429] : List ℕ).prod = 2 ^ 133 + 2 ^ ((133 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([5, 29, 229, 457, 1597, 449329386292232535250647435097] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_229
    · exact prime_457
    · exact prime_1597
    · exact prime_449329386292232535250647435097
  have hM_pr : ∀ r ∈ ([113, 2129, 525313, 126848469231149, 679253585011429] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_113
    · exact prime_2129
    · exact prime_525313
    · exact prime_126848469231149
    · exact prime_679253585011429
  have hp_mem : p ∈ ([5, 29, 229, 457, 1597, 449329386292232535250647435097] : List ℕ) ++ ([113, 2129, 525313, 126848469231149, 679253585011429] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([5, 29, 229, 457, 1597, 449329386292232535250647435097] : List ℕ) ++ ([113, 2129, 525313, 126848469231149, 679253585011429] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([5, 29, 229, 457, 1597, 449329386292232535250647435097] : List ℕ) ++ ([113, 2129, 525313, 126848469231149, 679253585011429] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 133) = 0 → r % 8 = 1 → r ∈ ([2129, 449329386292232535250647435097] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([5, 29, 229, 457, 1597, 449329386292232535250647435097] : List ℕ) ++ ([113, 2129, 525313, 126848469231149, 679253585011429] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 133) = 0 → r % 8 = 5 → r ∈ ([1597, 126848469231149, 679253585011429] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 133) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 133) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([2129, 449329386292232535250647435097] : List ℕ), ∀ b ∈ ([1597, 126848469231149, 679253585011429] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl | rfl
      · exact not_sq_add_four (s := 1843) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 519673350) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 1202551821) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rcases hb with rfl | rfl | rfl
      · exact not_sq_add_four (s := 26787665630074886) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 7549618853408516410664) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 17470220275943408744532) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_139 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 139 ∣ p - 1) (hdq : 4 * 139 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 139 - 2 ^ ((139 + 1) / 2) + 1 ∨ p ∣ 2 ^ 139 + 2 ^ ((139 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 139 - 2 ^ ((139 + 1) / 2) + 1 ∨ q ∣ 2 ^ 139 + 2 ^ ((139 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([5, 1408349, 15736774913, 492717674609, 12763660054721] : List ℕ).prod = 2 ^ 139 - 2 ^ ((139 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([557, 1251163891299967635860272509229764287909] : List ℕ).prod = 2 ^ 139 + 2 ^ ((139 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([5, 1408349, 15736774913, 492717674609, 12763660054721] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_1408349
    · exact prime_15736774913
    · exact prime_492717674609
    · exact prime_12763660054721
  have hM_pr : ∀ r ∈ ([557, 1251163891299967635860272509229764287909] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact prime_557
    · exact prime_1251163891299967635860272509229764287909
  have hp_mem : p ∈ ([5, 1408349, 15736774913, 492717674609, 12763660054721] : List ℕ) ++ ([557, 1251163891299967635860272509229764287909] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([5, 1408349, 15736774913, 492717674609, 12763660054721] : List ℕ) ++ ([557, 1251163891299967635860272509229764287909] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([5, 1408349, 15736774913, 492717674609, 12763660054721] : List ℕ) ++ ([557, 1251163891299967635860272509229764287909] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 139) = 0 → r % 8 = 1 → r ∈ ([15736774913, 492717674609, 12763660054721] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([5, 1408349, 15736774913, 492717674609, 12763660054721] : List ℕ) ++ ([557, 1251163891299967635860272509229764287909] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 139) = 0 → r % 8 = 5 → r ∈ ([557, 1408349, 1251163891299967635860272509229764287909] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 139) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 139) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([15736774913, 492717674609, 12763660054721] : List ℕ), ∀ b ∈ ([557, 1408349, 1251163891299967635860272509229764287909] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl
    · rcases hb with rfl | rfl | rfl
      · exact not_sq_add_four (s := 2960639) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 148871996) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 4437260927268171103728056) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rcases hb with rfl | rfl | rfl
      · exact not_sq_add_four (s := 16566343) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 833017673) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 24828825245590410325566818) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rcases hb with rfl | rfl | rfl
      · exact not_sq_add_four (s := 84317012) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 4239774507) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact not_sq_add_four (s := 126370212397125788050592821) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

private theorem case_d_147 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h100 : 100 < p) (hpq : p < q)
    (hp_blk : p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hq_blk : q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ))
    (hmod8 : (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1))
    (hdp : 4 * 147 ∣ p - 1) (hdq : 4 * 147 ∣ q - 1)
    (hp_aur : p ∣ 2 ^ 147 - 2 ^ ((147 + 1) / 2) + 1 ∨ p ∣ 2 ^ 147 + 2 ^ ((147 + 1) / 2) + 1)
    (hq_aur : q ∣ 2 ^ 147 - 2 ^ ((147 + 1) / 2) + 1 ∨ q ∣ 2 ^ 147 + 2 ^ ((147 + 1) / 2) + 1) :
    p * q ≠ 4 + n ^ 2 := by
  have hL_prod : ([5, 29, 197, 14449, 540961, 19707683773, 40544859693521152369] : List ℕ).prod = 2 ^ 147 - 2 ^ ((147 + 1) / 2) + 1 := by decide +kernel
  have hM_prod : ([13, 113, 1429, 4981857697937, 17059410504738323992180849] : List ℕ).prod = 2 ^ 147 + 2 ^ ((147 + 1) / 2) + 1 := by decide +kernel
  have hL_pr : ∀ r ∈ ([5, 29, 197, 14449, 540961, 19707683773, 40544859693521152369] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_197
    · exact prime_14449
    · exact prime_540961
    · exact prime_19707683773
    · exact prime_40544859693521152369
  have hM_pr : ∀ r ∈ ([13, 113, 1429, 4981857697937, 17059410504738323992180849] : List ℕ), r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_113
    · exact prime_1429
    · exact prime_4981857697937
    · exact prime_17059410504738323992180849
  have hp_mem : p ∈ ([5, 29, 197, 14449, 540961, 19707683773, 40544859693521152369] : List ℕ) ++ ([13, 113, 1429, 4981857697937, 17059410504738323992180849] : List ℕ) := by
    rcases hp_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hp hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hp hM_pr (hM_prod.symm ▸ h))
  have hq_mem : q ∈ ([5, 29, 197, 14449, 540961, 19707683773, 40544859693521152369] : List ℕ) ++ ([13, 113, 1429, 4981857697937, 17059410504738323992180849] : List ℕ) := by
    rcases hq_aur with h | h
    · exact List.mem_append_left _ (prime_mem_of_dvd_prod hq hL_pr (hL_prod.symm ▸ h))
    · exact List.mem_append_right _ (prime_mem_of_dvd_prod hq hM_pr (hM_prod.symm ▸ h))
  have hfilt1 : ∀ r ∈ ([5, 29, 197, 14449, 540961, 19707683773, 40544859693521152369] : List ℕ) ++ ([13, 113, 1429, 4981857697937, 17059410504738323992180849] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 147) = 0 → r % 8 = 1 → r ∈ ([540961, 40544859693521152369, 17059410504738323992180849] : List ℕ) := by decide +kernel
  have hfilt5 : ∀ r ∈ ([5, 29, 197, 14449, 540961, 19707683773, 40544859693521152369] : List ℕ) ++ ([13, 113, 1429, 4981857697937, 17059410504738323992180849] : List ℕ), 100 < r → r ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) → (r - 1) % (4 * 147) = 0 → r % 8 = 5 → r ∈ ([19707683773] : List ℕ) := by decide +kernel
  have hp_div : (p - 1) % (4 * 147) = 0 := Nat.mod_eq_zero_of_dvd hdp
  have hq_div : (q - 1) % (4 * 147) = 0 := Nat.mod_eq_zero_of_dvd hdq
  have hq100 : 100 < q := by omega
  have hpair_ok : ∀ a ∈ ([540961, 40544859693521152369, 17059410504738323992180849] : List ℕ), ∀ b ∈ ([19707683773] : List ℕ), a * b ≠ 4 + n ^ 2 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl
    · subst hb; exact not_sq_add_four (s := 103252546) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · subst hb; exact not_sq_add_four (s := 893893323311326) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · subst hb; exact not_sq_add_four (s := 579828826104029780) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
  · exact hpair_ok p (hfilt1 p hp_mem h100 hp_blk hp_div hp8) q (hfilt5 q hq_mem hq100 hq_blk hq_div hq8)
  · rw [Nat.mul_comm]; exact hpair_ok q (hfilt1 q hq_mem hq100 hq_blk hq_div hq8) p (hfilt5 p hp_mem h100 hp_blk hp_div hp8)

end OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro d hd13 hd150 hdodd hdnot9 hdpr3 p q n hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur _
  have hd_mem := OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.admissible_d_cover
    ⟨d, by omega⟩ hd13 hdodd hdnot9 (fun r hr => hdpr3 r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr))
  change d ∈ _ at hd_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
  rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_13 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_19 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_21 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_31 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_37 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_39 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_43 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_49 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_57 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_61 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_67 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_73 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_79 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_91 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_93 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_97 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_103 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_109 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_111 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_127 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_129 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_133 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_139 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H1.case_d_147 hp hq h100 hpq hp_blk hq_blk hmod8 hdp hdq hp_aur hq_aur
