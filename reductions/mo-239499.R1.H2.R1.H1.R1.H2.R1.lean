import OMAReductions.R_mo_239499_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Exact least-common-exponent, Aurifeuillean branch, and cofactor reduction
for MO 239499 semiprimes with smaller prime above 100.

For any passing semiprime candidate 4 + n^2 = p * q with odd n and 100 < p < q,
the primes lie in opposite residue classes mod 8, and the multiplicative orders
of 2 mod p and mod q are 4 * d_p and 4 * d_q for odd d_p, d_q dividing both
(p - 1) / 4 and (q - 1) / 4. Setting d = lcm(d_p, d_q) gives an odd exponent
d >= 13 with 9 not dividing d, every prime divisor of d equal to 3 or 1 mod 3,
4 * d dividing p - 1, q - 1, and n^2 + 3, and p * q dividing 4^d + 1 = L(d) * M(d).
The cofactor c = (4^d + 1) / (p * q) satisfies c mod 40 = 5, 25 not dividing c,
(3 | d -> 65 | c), and c >= 565. We split into the finite range 13 <= d <= 150 (H1)
and the tail d > 150 by whether p and q lie in the same Aurifeuillean branch (H2,
where L(d) <= c and p * q <= M(d)) or opposite branches (H3).
-/

namespace OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R1

private theorem candidate_mod_eight {n : ℕ} (hn : n % 2 = 1) : (4 + n ^ 2) % 8 = 5 := by
  have h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rw [Nat.add_mod, Nat.pow_mod]
  rcases h with h | h | h | h <;> norm_num [h]

private theorem mod_eight_split {n p q : ℕ} (hn : n % 2 = 1) (hN : 4 + n ^ 2 = p * q)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) :
    (p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1) := by
  have h8 : (p * q) % 8 = 5 := by rw [← hN]; exact candidate_mod_eight hn
  have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  have hq8 : q % 8 = 1 ∨ q % 8 = 5 := by omega
  rw [Nat.mul_mod] at h8
  rcases hp8 with hp8 | hp8 <;> rcases hq8 with hq8 | hq8 <;> simp_all

private theorem two_ne_zero {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : (2 : ZMod r) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using hz)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have := hr.two_le
  omega

private theorem euler_two_five {r : ℕ} (hr : r.Prime) (hr8 : r % 8 = 5) :
    (2 : ZMod r) ^ ((r - 1) / 2) = -1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by omega
  have htwo := two_ne_zero hr hr2
  have hns : ¬ IsSquare (2 : ZMod r) := by
    intro hs
    have h := (ZMod.exists_sq_eq_two_iff hr2).mp hs
    omega
  have hneg : (2 : ZMod r) ^ (r / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one r htwo with h | h
    · exact (hns ((ZMod.euler_criterion r htwo).mpr h)).elim
    · exact h
  rwa [show (r - 1) / 2 = r / 2 by omega]

private theorem order_from_neg_pow {r k : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (hk : k % 2 = 1) (hneg : (2 : ZMod r) ^ (2 * k) = -1) :
    4 ∣ orderOf (2 : ZMod r) ∧
      orderOf (2 : ZMod r) / 4 ∣ k ∧
      r ∣ 4 ^ (orderOf (2 : ZMod r) / 4) + 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have htwo := two_ne_zero hr (by omega)
  have h4k : (2 : ZMod r) ^ (4 * k) = 1 := by
    rw [show 4 * k = 2 * k * 2 by ring, pow_mul, hneg, neg_one_sq]
  set o := orderOf (2 : ZMod r)
  have ho_dvd : o ∣ 4 * k := orderOf_dvd_of_pow_eq_one h4k
  have ho_not : ¬ (o ∣ 2 * k) := by
    intro h
    have h1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hneg] at h1
    exact htwo (by linear_combination -h1)
  have h4o : 4 ∣ o := by
    by_contra hnot4
    have hmod : o % 4 = 1 ∨ o % 4 = 2 ∨ o % 4 = 3 := by omega
    rcases hmod with h1 | h2 | h3
    · have hcop : Nat.Coprime o 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
      exact ho_not (hcop.dvd_of_dvd_mul_left (by rwa [show 4 * k = 2 * (2 * k) by ring] at ho_dvd))
    · obtain ⟨u, hu⟩ : 2 ∣ o := Nat.dvd_of_mod_eq_zero (by omega)
      have huodd : u % 2 = 1 := by omega
      have hcop : Nat.Coprime u 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
      have hu2k : u ∣ 2 * k := by
        have : 2 * u ∣ 2 * (2 * k) := by
          rw [← hu]
          rwa [show 4 * k = 2 * (2 * k) by ring] at ho_dvd
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) this
      have huk : u ∣ k := hcop.dvd_of_dvd_mul_left hu2k
      exact ho_not (hu ▸ Nat.mul_dvd_mul_left 2 huk)
    · have hcop : Nat.Coprime o 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
      exact ho_not (hcop.dvd_of_dvd_mul_left (by rwa [show 4 * k = 2 * (2 * k) by ring] at ho_dvd))
  have ho_eq : o = 4 * (o / 4) := by omega
  have hdk : o / 4 ∣ k := by
    have : 4 * (o / 4) ∣ 4 * k := by rwa [← ho_eq]
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) this
  have hpos : 0 < o := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0] at ho_dvd
    have hk0 : 4 * k = 0 := zero_dvd_iff.mp ho_dvd
    omega
  have hsq : ((2 : ZMod r) ^ (2 * (o / 4))) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * (o / 4) * 2 = o by omega]
    exact pow_orderOf_eq_one _
  have hne1 : (2 : ZMod r) ^ (2 * (o / 4)) ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    have hle := Nat.le_of_dvd (by omega : 0 < 2 * (o / 4)) hd
    omega
  have hneg_o : (2 : ZMod r) ^ (2 * (o / 4)) = -1 :=
    (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hdvd4 : r ∣ 4 ^ (o / 4) + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    have h4 : (4 : ZMod r) ^ (o / 4) = (2 : ZMod r) ^ (2 * (o / 4)) := by
      rw [pow_mul]
      norm_num
    rw [h4, hneg_o, neg_add_cancel]
  exact ⟨h4o, hdk, hdvd4⟩

private theorem extract_orders {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hr8 : r % 8 = 1) (hs8 : s % 8 = 5)
    (hcr : (2 : ZMod r) ^ ((s - 1) / 2) = -1)
    (hcs : (2 : ZMod s) ^ ((r - 1) / 2) = 1) :
    (orderOf (2 : ZMod r) / 4) % 2 = 1 ∧
      orderOf (2 : ZMod r) / 4 ∣ (r - 1) / 4 ∧
      orderOf (2 : ZMod r) / 4 ∣ (s - 1) / 4 ∧
      r ∣ 4 ^ (orderOf (2 : ZMod r) / 4) + 1 ∧
    (orderOf (2 : ZMod s) / 4) % 2 = 1 ∧
      orderOf (2 : ZMod s) / 4 ∣ (r - 1) / 4 ∧
      orderOf (2 : ZMod s) / 4 ∣ (s - 1) / 4 ∧
      s ∣ 4 ^ (orderOf (2 : ZMod s) / 4) + 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : Fact s.Prime := ⟨hs⟩
  have hr2 : 2 < r := by have := hr.two_le; omega
  have hs2 : 2 < s := by have := hs.two_le; omega
  have hvodd : ((s - 1) / 4) % 2 = 1 := by omega
  have hcr' : (2 : ZMod r) ^ (2 * ((s - 1) / 4)) = -1 := by
    rwa [show 2 * ((s - 1) / 4) = (s - 1) / 2 by omega]
  obtain ⟨h4r, hdr_s, hr_dvd4⟩ := order_from_neg_pow hr hr2 hvodd hcr'
  have hdr_odd : (orderOf (2 : ZMod r) / 4) % 2 = 1 := by
    obtain ⟨t, ht⟩ := hdr_s
    have hmod : ((orderOf (2 : ZMod r) / 4) * t) % 2 = 1 := by rw [← ht]; exact hvodd
    rw [Nat.mul_mod] at hmod
    by_contra hne
    have h0 : (orderOf (2 : ZMod r) / 4) % 2 = 0 := by omega
    simp [h0] at hmod
  have hdr_r : orderOf (2 : ZMod r) / 4 ∣ (r - 1) / 4 := by
    have hferm : orderOf (2 : ZMod r) ∣ r - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (two_ne_zero hr (by omega)))
    have h4eq : 4 * (orderOf (2 : ZMod r) / 4) ∣ 4 * ((r - 1) / 4) := by
      rwa [show 4 * (orderOf (2 : ZMod r) / 4) = orderOf (2 : ZMod r) by omega,
           show 4 * ((r - 1) / 4) = r - 1 by omega]
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h4eq
  have heul := euler_two_five hs hs8
  have heul' : (2 : ZMod s) ^ (2 * ((s - 1) / 4)) = -1 := by
    rwa [show 2 * ((s - 1) / 4) = (s - 1) / 2 by omega]
  obtain ⟨h4s, hds_s, hs_dvd4⟩ := order_from_neg_pow hs hs2 hvodd heul'
  have hds_odd : (orderOf (2 : ZMod s) / 4) % 2 = 1 := by
    obtain ⟨t, ht⟩ := hds_s
    have hmod : ((orderOf (2 : ZMod s) / 4) * t) % 2 = 1 := by rw [← ht]; exact hvodd
    rw [Nat.mul_mod] at hmod
    by_contra hne
    have h0 : (orderOf (2 : ZMod s) / 4) % 2 = 0 := by omega
    simp [h0] at hmod
  have hds_r : orderOf (2 : ZMod s) / 4 ∣ (r - 1) / 4 := by
    have hord := orderOf_dvd_of_pow_eq_one hcs
    have h1 : 4 * (orderOf (2 : ZMod s) / 4) ∣ (r - 1) / 2 := by
      rwa [show 4 * (orderOf (2 : ZMod s) / 4) = orderOf (2 : ZMod s) by omega]
    have h2 : 4 * (orderOf (2 : ZMod s) / 4) ∣ 4 * ((r - 1) / 4) :=
      h1.trans (by
        refine ⟨2, ?_⟩
        omega)
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h2
  exact ⟨hdr_odd, hdr_r, hdr_s, hr_dvd4, hds_odd, hds_r, hds_s, hs_dvd4⟩

private theorem dvd_four_pow_add_one_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : b % 2 = 1) :
    4 ^ a + 1 ∣ 4 ^ b + 1 := by
  obtain ⟨t, ht⟩ := hab
  have htodd : Odd t := by
    rw [Nat.odd_iff]
    by_contra hne
    have ht0 : t % 2 = 0 := by omega
    have hb0 : b % 2 = 0 := by rw [ht, Nat.mul_mod, ht0]; simp
    omega
  rw [ht, pow_mul]
  simpa only [one_pow] using htodd.nat_add_dvd_pow_add_pow (4 ^ a) 1

private theorem aurifeuillean_mul {d : ℕ} (hd : d % 2 = 1) :
    (2 ^ d - 2 ^ ((d + 1) / 2) + 1) * (2 ^ d + 2 ^ ((d + 1) / 2) + 1) = 4 ^ d + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, d = 2 * t + 1 := ⟨d / 2, by omega⟩
  have hdiv : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  have hle : 2 ^ (t + 1) ≤ 2 ^ (2 * t + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  rw [hdiv]
  zify [hle]
  have h1 : (4 : ℤ) ^ (2 * t + 1) = ((2 : ℤ) ^ (2 * t + 1)) ^ 2 := by
    rw [← pow_mul, show (2 * t + 1) * 2 = 2 * (2 * t + 1) by ring, pow_mul]
    norm_num
  have h2 : ((2 : ℤ) ^ (t + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * t + 1) := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    ring
  rw [h1]
  linear_combination -h2

private theorem dvd_sq_add_three_of_params {n p q d : ℕ} (hN : 4 + n ^ 2 = p * q)
    (hdp : 4 * d ∣ p - 1) (hdq : 4 * d ∣ q - 1) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) :
    4 * d ∣ n ^ 2 + 3 := by
  obtain ⟨a, ha⟩ := hdp
  obtain ⟨b, hb⟩ := hdq
  have hpeq : p = 4 * d * a + 1 := by omega
  have hqeq : q = 4 * d * b + 1 := by omega
  refine ⟨4 * d * a * b + a + b, ?_⟩
  have hexp : p * q = 4 * d * (4 * d * a * b + a + b) + 1 := by
    rw [hpeq, hqeq]
    ring
  omega

private theorem valid_odd_d_of_dvd_sq_add_three {n d : ℕ} (hdodd : d % 2 = 1)
    (hd : d ∣ n ^ 2 + 3) :
    ¬ (9 ∣ d) ∧ ∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1 := by
  refine ⟨?_, ?_⟩
  · intro h9
    have hmod : (n ^ 2 + 3) % 9 = 0 := Nat.mod_eq_zero_of_dvd (h9.trans hd)
    rw [Nat.add_mod, Nat.pow_mod] at hmod
    have hlt : n % 9 < 9 := Nat.mod_lt n (by decide)
    interval_cases (n % 9) <;> norm_num at hmod
  · intro r hr hrd
    by_cases hr3 : r = 3
    · exact Or.inl hr3
    right
    have hr2 : r ≠ 2 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd hrd
      omega
    let _ : Fact r.Prime := ⟨hr⟩
    have hsq : (n : ZMod r) ^ 2 + 3 = 0 := by
      have hz := (ZMod.natCast_eq_zero_iff (n ^ 2 + 3) r).mpr (hrd.trans hd)
      push_cast at hz
      exact hz
    have h2ne := two_ne_zero hr hr2
    have h3ne : (3 : ZMod r) ≠ 0 := by
      intro h
      have h3r := (ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using h)
      have := Nat.le_of_dvd (by decide : 0 < 3) h3r
      have := hr.two_le
      omega
    let w : ZMod r := (-1 + (n : ZMod r)) / 2
    have hw3 : w ^ 3 = 1 := by
      dsimp [w]
      field_simp [h2ne]
      linear_combination ((n : ZMod r) - 3) * hsq
    have hwne1 : w ≠ 1 := by
      intro h
      have h1 : (-1 + (n : ZMod r)) = 2 := by
        dsimp [w] at h
        simpa using (div_eq_iff h2ne).mp h
      have hn3 : (n : ZMod r) = 3 := by linear_combination h1
      rw [hn3] at hsq
      have h12 : (2 : ZMod r) * (2 : ZMod r) * (3 : ZMod r) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp h12 with h4 | h3
      · rcases mul_eq_zero.mp h4 with h2 | h2 <;> exact h2ne h2
      · exact h3ne h3
    have hwne0 : w ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : 3 ≠ 0)] at hw3
      exact zero_ne_one hw3
    have hd3 : orderOf w ∣ 3 := orderOf_dvd_of_pow_eq_one hw3
    have hord_ne1 : orderOf w ≠ 1 := by
      intro h
      exact hwne1 (by simpa [h] using pow_orderOf_eq_one w)
    have hord3 : orderOf w = 3 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd3 with h | h
      · exact (hord_ne1 h).elim
      · exact h
    have hferm : w ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hwne0
    have hd_rm1 : 3 ∣ r - 1 := hord3 ▸ orderOf_dvd_of_pow_eq_one hferm
    have := hr.two_le
    omega

private theorem four_pow_mod_periodic {m P : ℕ} (h1 : 4 ^ P % m = 1 % m) (d : ℕ) :
    4 ^ d % m = 4 ^ (d % P) % m := by
  conv_lhs => rw [← Nat.div_add_mod d P]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h1, ← Nat.pow_mod, one_pow,
    ← Nat.mul_mod, one_mul]

private theorem not_25_dvd_four_pow_add_one {d : ℕ} (hdodd : d % 2 = 1) (h5 : ¬ 5 ∣ d) :
    ¬ 25 ∣ 4 ^ d + 1 := by
  intro hdvd
  have hmod : (4 ^ d + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hper : 4 ^ d % 25 = 4 ^ (d % 10) % 25 :=
    four_pow_mod_periodic (m := 25) (P := 10) (by decide) d
  rw [Nat.add_mod, hper] at hmod
  have hr : d % 10 = 1 ∨ d % 10 = 3 ∨ d % 10 = 7 ∨ d % 10 = 9 := by omega
  rcases hr with hr | hr | hr | hr <;> rw [hr] at hmod <;> norm_num at hmod

private theorem not_bad_prime_dvd_four_pow_add_one {d r : ℕ} (hdodd : d % 2 = 1) (h5 : ¬ 5 ∣ d)
    (hr : r ∈ ([17, 41, 73, 89, 97] : List ℕ)) : ¬ r ∣ 4 ^ d + 1 := by
  intro hdvd
  have hmod : (4 ^ d + 1) % r = 0 := Nat.mod_eq_zero_of_dvd hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · have hper := four_pow_mod_periodic (m := 17) (P := 4) (by decide) d
    rw [Nat.add_mod, hper] at hmod
    have h : d % 4 = 1 ∨ d % 4 = 3 := by omega
    rcases h with h | h <;> rw [h] at hmod <;> norm_num at hmod
  · have hper := four_pow_mod_periodic (m := 41) (P := 10) (by decide) d
    rw [Nat.add_mod, hper] at hmod
    have h : d % 10 = 1 ∨ d % 10 = 3 ∨ d % 10 = 7 ∨ d % 10 = 9 := by omega
    rcases h with h | h | h | h <;> rw [h] at hmod <;> norm_num at hmod
  · have hper := four_pow_mod_periodic (m := 73) (P := 9) (by decide) d
    rw [Nat.add_mod, hper] at hmod
    have hlt : d % 9 < 9 := Nat.mod_lt d (by decide)
    interval_cases (d % 9) <;> norm_num at hmod
  · have hper := four_pow_mod_periodic (m := 89) (P := 11) (by decide) d
    rw [Nat.add_mod, hper] at hmod
    have hlt : d % 11 < 11 := Nat.mod_lt d (by decide)
    interval_cases (d % 11) <;> norm_num at hmod
  · have hper := four_pow_mod_periodic (m := 97) (P := 24) (by decide) d
    rw [Nat.add_mod, hper] at hmod
    have hlt : d % 24 < 24 := Nat.mod_lt d (by decide)
    have hodd24 : (d % 24) % 2 = 1 := by omega
    interval_cases h : (d % 24) <;> simp_all

private theorem prime_factor_four_pow_add_one_mod_four {d r : ℕ} (hd : 0 < d) (hr : r.Prime)
    (hdvd : r ∣ 4 ^ d + 1) : r % 4 = 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hodd4 : (4 ^ d + 1) % 2 = 1 := by
    have : 2 ∣ 4 ^ d := (by decide : 2 ∣ 4).trans (dvd_pow_self 4 (by omega))
    have := Nat.mod_eq_zero_of_dvd this
    omega
  have hr2 : r ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hz := (ZMod.natCast_eq_zero_iff (4 ^ d + 1) r).mpr hdvd
  push_cast at hz
  have hsq : IsSquare (-1 : ZMod r) := by
    refine ⟨(2 : ZMod r) ^ d, ?_⟩
    have h4 : (4 : ZMod r) ^ d = (2 : ZMod r) ^ d * (2 : ZMod r) ^ d := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    linear_combination -hz + h4
  have hne3 := (ZMod.exists_sq_eq_neg_one_iff (p := r)).mp hsq
  have hrodd := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  omega

private theorem small_cofactor_check (k : Fin 113) (hk1 : 1 < (k : ℕ))
    (hk8 : (k : ℕ) % 8 = 1) (hk5 : ¬ 5 ∣ (k : ℕ))
    (hpr : ∀ r ∈ (k : ℕ).primeFactors,
      r % 4 = 1 ∧ r ∉ ([17, 41, 73, 89, 97] : List ℕ)) : False := by
  revert k
  decide +kernel

private theorem cofactor_div_five_ge {d k : ℕ} (hd : 0 < d) (hdodd : d % 2 = 1) (hnot5d : ¬ 5 ∣ d)
    (hk1 : 1 < k) (hk8 : k % 8 = 1) (hk5 : ¬ 5 ∣ k) (hk4d : k ∣ 4 ^ d + 1) : 113 ≤ k := by
  by_contra hlt
  have hk_lt : k < 113 := Nat.lt_of_not_ge hlt
  apply small_cofactor_check ⟨k, hk_lt⟩ hk1 hk8 hk5
  intro r hr
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr4d : r ∣ 4 ^ d + 1 := (Nat.dvd_of_mem_primeFactors hr).trans hk4d
  exact ⟨prime_factor_four_pow_add_one_mod_four hd hrp hr4d,
    fun hmem => not_bad_prime_dvd_four_pow_add_one hdodd hnot5d hmem hr4d⟩

private theorem five_sq_add_19_mod_9 (r : Fin 9) :
    (5 * (r : ℕ) ^ 2 + 19) % 9 = 0 ∨ (5 * (r : ℕ) ^ 2 + 19) % 9 = 1 ∨
    (5 * (r : ℕ) ^ 2 + 19) % 9 = 3 ∨ (5 * (r : ℕ) ^ 2 + 19) % 9 = 6 := by
  revert r
  decide

private theorem cofactor_ne_five {n d : ℕ} (hdodd : d % 2 = 1) (hN5 : (4 + n ^ 2) * 5 = 4 ^ d + 1)
    (h3_65 : 3 ∣ d → 65 ∣ 5) : False := by
  have heq : 5 * n ^ 2 + 19 = 4 ^ d := by omega
  have h3d : 3 ∣ d := by
    have h9 : (5 * n ^ 2 + 19) % 9 = 4 ^ d % 9 := congrArg (· % 9) heq
    have hper := four_pow_mod_periodic (m := 9) (P := 3) (by decide) d
    rw [hper] at h9
    have hLHS : (5 * n ^ 2 + 19) % 9 = 0 ∨ (5 * n ^ 2 + 19) % 9 = 1 ∨
        (5 * n ^ 2 + 19) % 9 = 3 ∨ (5 * n ^ 2 + 19) % 9 = 6 := by
      have hmod : (5 * n ^ 2 + 19) % 9 = (5 * (n % 9) ^ 2 + 19) % 9 := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [hmod]
      exact five_sq_add_19_mod_9 ⟨n % 9, Nat.mod_lt n (by decide)⟩
    have hd3 : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hd3 with h | h | h
    · exact Nat.dvd_of_mod_eq_zero h
    · rw [h] at h9; norm_num at h9; omega
    · rw [h] at h9; norm_num at h9; omega
  exact (by decide : ¬ 65 ∣ 5) (h3_65 h3d)

private theorem cofactor_mod_eight {p q c : ℕ} (hpq8 : (p * q) % 8 = 5)
    (hprod8 : (p * q * c) % 8 = 1) : c % 8 = 5 := by
  rw [Nat.mul_mod, hpq8] at hprod8
  have hlt : c % 8 < 8 := Nat.mod_lt c (by decide)
  omega

private theorem cofactor_properties {n p q d : ℕ} (hn : n % 2 = 1)
    (hp : p.Prime) (hq : q.Prime) (h100 : 100 < p) (hpq : p < q)
    (hN : 4 + n ^ 2 = p * q) (hdodd : d % 2 = 1) (hd13 : 13 ≤ d)
    (hpr3 : ∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1)
    (hdvd : p * q ∣ 4 ^ d + 1) :
    ((4 ^ d + 1) / (p * q)) % 40 = 5 ∧
      ¬ (25 ∣ (4 ^ d + 1) / (p * q)) ∧
      (3 ∣ d → 65 ∣ (4 ^ d + 1) / (p * q)) ∧
      565 ≤ (4 ^ d + 1) / (p * q) := by
  generalize hc_def : (4 ^ d + 1) / (p * q) = c
  have hc_mul : p * q * c = 4 ^ d + 1 := by rw [← hc_def]; exact Nat.mul_div_cancel' hdvd
  have h4d8 : (4 ^ d + 1) % 8 = 1 := by
    have hsplit : d = 2 + (d - 2) := by omega
    rw [hsplit, pow_add]
    norm_num [Nat.add_mod, Nat.mul_mod]
  have hpq8 : (p * q) % 8 = 5 := by rw [← hN]; exact candidate_mod_eight hn
  have hc8 : c % 8 = 5 := cofactor_mod_eight hpq8 (hc_mul.symm ▸ h4d8)
  have h5_4d : 5 ∣ 4 ^ d + 1 := by
    simpa only [pow_one] using dvd_four_pow_add_one_of_dvd (one_dvd d) hdodd
  have h5_pr : Nat.Prime 5 := by decide
  have h13_pr : Nat.Prime 13 := by decide
  have hcop5 : Nat.Coprime 5 (p * q) := by
    have h5p : Nat.Coprime 5 p := h5_pr.coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq h5_pr hp).mp h; omega
    have h5q : Nat.Coprime 5 q := h5_pr.coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq h5_pr hq).mp h; omega
    exact h5p.mul_right h5q
  have h5c : 5 ∣ c := hcop5.dvd_of_dvd_mul_left (hc_mul.symm ▸ h5_4d)
  have h5c_mod : c % 5 = 0 := Nat.mod_eq_zero_of_dvd h5c
  have hc40 : c % 40 = 5 := by omega
  have hnot5d : ¬ 5 ∣ d := fun h => by
    have := hpr3 5 h5_pr h
    omega
  have hnot25 : ¬ 25 ∣ c := fun h =>
    not_25_dvd_four_pow_add_one hdodd hnot5d (h.trans (hc_mul ▸ dvd_mul_left c (p * q)))
  have h3_65 : 3 ∣ d → 65 ∣ c := by
    intro h3
    have h65_4d : 65 ∣ 4 ^ d + 1 := by
      have := dvd_four_pow_add_one_of_dvd h3 hdodd
      simpa using this
    have h13p : Nat.Coprime 13 p := h13_pr.coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq h13_pr hp).mp h; omega
    have h13q : Nat.Coprime 13 q := h13_pr.coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq h13_pr hq).mp h; omega
    have hcop65 : Nat.Coprime 65 (p * q) := by
      rw [show (65 : ℕ) = 5 * 13 by decide]
      exact hcop5.mul_left (h13p.mul_right h13q)
    exact hcop65.dvd_of_dvd_mul_left (hc_mul.symm ▸ h65_4d)
  have hc_ne_5 : c ≠ 5 := by
    intro hc5
    exact cofactor_ne_five hdodd (by rw [hN, ← hc5]; exact hc_mul) (fun h3 => hc5 ▸ h3_65 h3)
  obtain ⟨k, hck⟩ := h5c
  have hk1 : 1 < k := by omega
  have hk8 : k % 8 = 1 := by omega
  have hk5 : ¬ 5 ∣ k := fun ⟨t, ht⟩ => hnot25 ⟨t, by omega⟩
  have hk4d : k ∣ 4 ^ d + 1 :=
    (hck ▸ dvd_mul_left k 5).trans (hc_mul ▸ dvd_mul_left c (p * q))
  have hk_ge : 113 ≤ k := cofactor_div_five_ge (by omega) hdodd hnot5d hk1 hk8 hk5 hk4d
  exact ⟨hc40, hnot25, h3_65, by omega⟩

private theorem same_branch_bounds {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hdodd : d % 2 = 1)
    (hsame : (p ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∧ q ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1) ∨
             (p ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1 ∧ q ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1)) :
    2 ^ d - 2 ^ ((d + 1) / 2) + 1 ≤ (4 ^ d + 1) / (p * q) ∧
      p * q ≤ 2 ^ d + 2 ^ ((d + 1) / 2) + 1 := by
  set L := 2 ^ d - 2 ^ ((d + 1) / 2) + 1
  set M := 2 ^ d + 2 ^ ((d + 1) / 2) + 1
  have hmul : L * M = 4 ^ d + 1 := aurifeuillean_mul hdodd
  have hLM : L ≤ M := by
    have hsub : 2 ^ d - 2 ^ ((d + 1) / 2) ≤ 2 ^ d := Nat.sub_le _ _
    have hadd : 2 ^ d ≤ 2 ^ d + 2 ^ ((d + 1) / 2) := Nat.le_add_right _ _
    exact Nat.add_le_add_right (hsub.trans hadd) 1
  have hLpos : 0 < L := by dsimp [L]; omega
  have hMpos : 0 < M := by dsimp [M]; omega
  have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h; omega
  have hpq_pos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  rcases hsame with ⟨hpL, hqL⟩ | ⟨hpM, hqM⟩
  · have hpqL : p * q ∣ L := hcop.mul_dvd_of_dvd_of_dvd hpL hqL
    obtain ⟨t, ht⟩ := hpqL
    have htpos : 1 ≤ t := by
      by_contra h0
      have : t = 0 := by omega
      rw [this, mul_zero] at ht
      omega
    have hdiv : (4 ^ d + 1) / (p * q) = t * M := by
      rw [← hmul, ht, mul_assoc, Nat.mul_div_cancel_left _ hpq_pos]
    have h1 : M ≤ t * M := Nat.le_mul_of_pos_left M htpos
    have h2 : p * q ≤ L := Nat.le_of_dvd hLpos ⟨t, ht⟩
    exact ⟨by rw [hdiv]; exact hLM.trans h1, h2.trans hLM⟩
  · have hpqM : p * q ∣ M := hcop.mul_dvd_of_dvd_of_dvd hpM hqM
    obtain ⟨t, ht⟩ := hpqM
    have htpos : 1 ≤ t := by
      by_contra h0
      have : t = 0 := by omega
      rw [this, mul_zero] at ht
      omega
    have hdiv : (4 ^ d + 1) / (p * q) = L * t := by
      rw [← hmul, ht, show L * (p * q * t) = p * q * (L * t) by ring,
        Nat.mul_div_cancel_left _ hpq_pos]
    have h1 : L ≤ L * t := Nat.le_mul_of_pos_right L htpos
    have h2 : p * q ≤ M := Nat.le_of_dvd hMpos ⟨t, ht⟩
    exact ⟨by rw [hdiv]; exact h1, h2⟩

/-- Finite range of admissible odd least-common-exponents 13 <= d <= 150 (24 values). -/
def H1 : Prop :=
  ∀ d : ℕ, 13 ≤ d → d ≤ 150 → d % 2 = 1 → ¬ (9 ∣ d) →
    (∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) →
    ∀ p q n : ℕ, p.Prime → q.Prime → 100 < p → p < q →
      p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) →
      q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * d ∣ p - 1 → 4 * d ∣ q - 1 →
      (p ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ p ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) →
      (q ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ q ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2

/-- Tail d > 150 when p and q lie in the same Aurifeuillean branch of 4^d + 1. -/
def H2 : Prop :=
  ∀ d : ℕ, 150 < d → d % 2 = 1 → ¬ (9 ∣ d) →
    (∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) →
    ∀ p q n : ℕ, p.Prime → q.Prime → 100 < p → p < q →
      p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) →
      q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      Nat.lcm (orderOf (2 : ZMod p) / 4) (orderOf (2 : ZMod q) / 4) = d →
      4 * d ∣ p - 1 → 4 * d ∣ q - 1 → p + 4 * d ≤ q →
      p * q ∣ 4 ^ d + 1 →
      ((p ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∧ q ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1) ∨
       (p ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1 ∧ q ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1)) →
      2 ^ d - 2 ^ ((d + 1) / 2) + 1 ≤ (4 ^ d + 1) / (p * q) →
      p * q ≤ 2 ^ d + 2 ^ ((d + 1) / 2) + 1 →
      ((4 ^ d + 1) / (p * q)) % 40 = 5 →
      ¬ (25 ∣ (4 ^ d + 1) / (p * q)) →
      (3 ∣ d → 65 ∣ (4 ^ d + 1) / (p * q)) →
      n % 2 = 1 → 4 * d ∣ n ^ 2 + 3 → p * q ≠ 4 + n ^ 2

/-- Tail d > 150 when p and q lie in opposite Aurifeuillean branches of 4^d + 1. -/
def H3 : Prop :=
  ∀ d : ℕ, 150 < d → d % 2 = 1 → ¬ (9 ∣ d) →
    (∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) →
    ∀ p q n : ℕ, p.Prime → q.Prime → 100 < p → p < q →
      p ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) →
      q ∉ ([17, 37, 41, 61, 73, 89, 97, 101, 109, 137, 181, 193] : List ℕ) →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      Nat.lcm (orderOf (2 : ZMod p) / 4) (orderOf (2 : ZMod q) / 4) = d →
      4 * d ∣ p - 1 → 4 * d ∣ q - 1 → p + 4 * d ≤ q →
      p * q ∣ 4 ^ d + 1 →
      ((p ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∧ q ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) ∨
       (p ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1 ∧ q ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1)) →
      565 ≤ (4 ^ d + 1) / (p * q) →
      ((4 ^ d + 1) / (p * q)) % 40 = 5 →
      ¬ (25 ∣ (4 ^ d + 1) / (p * q)) →
      (3 ∣ d → 65 ∣ (4 ^ d + 1) / (p * q)) →
      n % 2 = 1 → 4 * d ∣ n ^ 2 + 3 → p * q ≠ 4 + n ^ 2

theorem main : H1 → H2 → H3 → OMA.R_mo_239499_R1_H2_R1_H1_R1.H2 := by
  intro hsmall hsame hopp n p q hn hp hq
  dsimp only
  intro hp4 hq4 hp_blk hq_blk hpq h100 hN hcp hcq
  have hmod8 := mod_eight_split hn hN hp4 hq4
  set dp := orderOf (2 : ZMod p) / 4
  set dq := orderOf (2 : ZMod q) / 4
  have horders :
      dp % 2 = 1 ∧ dp ∣ (p - 1) / 4 ∧ dp ∣ (q - 1) / 4 ∧ p ∣ 4 ^ dp + 1 ∧
      dq % 2 = 1 ∧ dq ∣ (p - 1) / 4 ∧ dq ∣ (q - 1) / 4 ∧ q ∣ 4 ^ dq + 1 := by
    rcases hmod8 with ⟨hp8, hq8⟩ | ⟨hp8, hq8⟩
    · rw [if_pos hp8] at hcp
      rw [if_neg (by omega : ¬ q % 8 = 1)] at hcq
      exact extract_orders hp hq hp8 hq8 hcp hcq
    · rw [if_neg (by omega : ¬ p % 8 = 1)] at hcp
      rw [if_pos hq8] at hcq
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := extract_orders hq hp hq8 hp8 hcq hcp
      exact ⟨h5, h7, h6, h8, h1, h3, h2, h4⟩
  obtain ⟨hdp_odd, hdp_p, hdp_q, hp_4, hdq_odd, hdq_p, hdq_q, hq_4⟩ := horders
  set d := Nat.lcm dp dq
  have hd_odd : d % 2 = 1 := by
    have hdvd_prod : d ∣ dp * dq := Nat.lcm_dvd (dvd_mul_right dp dq) (dvd_mul_left dq dp)
    obtain ⟨t, ht⟩ := hdvd_prod
    have hprod_odd : (dp * dq) % 2 = 1 := by rw [Nat.mul_mod, hdp_odd, hdq_odd]
    rw [ht, Nat.mul_mod] at hprod_odd
    by_contra hne
    have h0 : d % 2 = 0 := by omega
    simp [h0] at hprod_odd
  have hdp_d : dp ∣ d := Nat.dvd_lcm_left dp dq
  have hdq_d : dq ∣ d := Nat.dvd_lcm_right dp dq
  have hdp4 : 4 * d ∣ p - 1 := by
    have := Nat.mul_dvd_mul_left 4 (Nat.lcm_dvd hdp_p hdq_p)
    rwa [show 4 * ((p - 1) / 4) = p - 1 by omega] at this
  have hdq4 : 4 * d ∣ q - 1 := by
    have := Nat.mul_dvd_mul_left 4 (Nat.lcm_dvd hdp_q hdq_q)
    rwa [show 4 * ((q - 1) / 4) = q - 1 by omega] at this
  have hp_4d : p ∣ 4 ^ d + 1 := hp_4.trans (dvd_four_pow_add_one_of_dvd hdp_d hd_odd)
  have hq_4d : q ∣ 4 ^ d + 1 := hq_4.trans (dvd_four_pow_add_one_of_dvd hdq_d hd_odd)
  have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h; omega
  have hpq_4d : p * q ∣ 4 ^ d + 1 := hcop.mul_dvd_of_dvd_of_dvd hp_4d hq_4d
  have h4d_n : 4 * d ∣ n ^ 2 + 3 := dvd_sq_add_three_of_params hN hdp4 hdq4 (by omega) (by omega)
  have ⟨hnot9, hpr3⟩ := valid_odd_d_of_dvd_sq_add_three hd_odd ((dvd_mul_left d 4).trans h4d_n)
  have h5_4d : 5 ∣ 4 ^ d + 1 := by
    simpa only [pow_one] using dvd_four_pow_add_one_of_dvd (one_dvd d) hd_odd
  have hcop5 : Nat.Coprime 5 (p * q) := by
    have h5p : Nat.Coprime 5 p := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp h; omega
    have h5q : Nat.Coprime 5 q := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp h; omega
    exact h5p.mul_right h5q
  have h5pq_4d : 5 * (p * q) ∣ 4 ^ d + 1 := hcop5.mul_dvd_of_dvd_of_dvd h5_4d hpq_4d
  have hd13 : 13 ≤ d := by
    by_contra hlt13
    have hcases : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9 ∨ d = 11 := by omega
    rcases hcases with hd1 | hd3 | hd5 | hd7 | hd9 | hd11
    · rw [hd1] at h5pq_4d
      have := Nat.le_of_dvd (by decide : 0 < 4 ^ 1 + 1) h5pq_4d; nlinarith
    · rw [hd3] at h5pq_4d
      have := Nat.le_of_dvd (by decide : 0 < 4 ^ 3 + 1) h5pq_4d; nlinarith
    · have := hpr3 5 (by decide) ⟨1, by omega⟩; omega
    · rw [hd7] at h5pq_4d
      have := Nat.le_of_dvd (by decide : 0 < 4 ^ 7 + 1) h5pq_4d; nlinarith
    · exact hnot9 ⟨1, by omega⟩
    · have := hpr3 11 (by decide) ⟨1, by omega⟩; omega
  have haur := aurifeuillean_mul hd_odd
  have hp_aur : p ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ p ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1 :=
    hp.dvd_mul.mp (haur.symm ▸ hp_4d)
  have hq_aur : q ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ q ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1 :=
    hq.dvd_mul.mp (haur.symm ▸ hq_4d)
  rcases le_or_gt d 150 with hd_le | hd_gt
  · exact hsmall d hd13 hd_le hd_odd hnot9 hpr3 p q n hp hq h100 hpq hp_blk hq_blk
      hmod8 hdp4 hdq4 hp_aur hq_aur hn hN.symm
  · have hgap : p + 4 * d ≤ q := by
      obtain ⟨a, ha⟩ := hdp4
      obtain ⟨b, hb⟩ := hdq4
      have hpeq : p = 4 * d * a + 1 := by omega
      have hqeq : q = 4 * d * b + 1 := by omega
      have hlt_ab : a < b := by nlinarith
      nlinarith
    obtain ⟨hc40, hnot25, h3_65, hc565⟩ :=
      cofactor_properties hn hp hq h100 hpq hN hd_odd hd13 hpr3 hpq_4d
    rcases hp_aur with hpL | hpM
    · rcases hq_aur with hqL | hqM
      · have ⟨hLc, hpqM⟩ := same_branch_bounds hp hq hpq hd_odd (Or.inl ⟨hpL, hqL⟩)
        exact hsame d hd_gt hd_odd hnot9 hpr3 p q n hp hq h100 hpq hp_blk hq_blk
          hmod8 rfl hdp4 hdq4 hgap hpq_4d (Or.inl ⟨hpL, hqL⟩) hLc hpqM
          hc40 hnot25 h3_65 hn h4d_n hN.symm
      · exact hopp d hd_gt hd_odd hnot9 hpr3 p q n hp hq h100 hpq hp_blk hq_blk
          hmod8 rfl hdp4 hdq4 hgap hpq_4d (Or.inl ⟨hpL, hqM⟩) hc565
          hc40 hnot25 h3_65 hn h4d_n hN.symm
    · rcases hq_aur with hqL | hqM
      · exact hopp d hd_gt hd_odd hnot9 hpr3 p q n hp hq h100 hpq hp_blk hq_blk
          hmod8 rfl hdp4 hdq4 hgap hpq_4d (Or.inr ⟨hpM, hqL⟩) hc565
          hc40 hnot25 h3_65 hn h4d_n hN.symm
      · have ⟨hLc, hpqM⟩ := same_branch_bounds hp hq hpq hd_odd (Or.inr ⟨hpM, hqM⟩)
        exact hsame d hd_gt hd_odd hnot9 hpr3 p q n hp hq h100 hpq hp_blk hq_blk
          hmod8 rfl hdp4 hdq4 hgap hpq_4d (Or.inr ⟨hpM, hqM⟩) hLc hpqM
          hc40 hnot25 h3_65 hn h4d_n hN.symm

end OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R1
