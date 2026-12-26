import OMAReductions.R_mo_239499_R2_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Exact least-common-exponent, cofactor, and congruence reduction for MO 239499 semiprimes
with odd half-gcd m > 150.

Given a putative passing semiprime p * q = 4 + n ^ 2 with m = gcd((p - 1) / 4, (q - 1) / 4) > 150,
each prime has multiplicative order of 2 equal to 4 * d_p, 4 * d_q dividing 4 * m.
Setting d = lcm(d_p, d_q) yields an admissible odd divisor d of m with 13 <= d, p * q | 4 ^ d + 1,
605 <= p, p + 4 * d <= q, 4 * d | n ^ 2 + 3, (p * q) mod 5 in {3, 4}, and cofactor
c = (4 ^ d + 1) / (p * q) satisfying c mod 40 = 5, not 25 | c, (3 | d -> 65 | c), and 1005 <= c.
We split into d <= 150 (H1), 150 < d <= 192 (H2), and d > 192 (H3).
-/

namespace OMA.R_mo_239499_R2_H1_R2_H2_R1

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

private theorem four_pow_mod_periodic {M P : ℕ} (h1 : powMod 4 P M = 1 % M) (d : ℕ) :
    4 ^ d % M = powMod 4 (d % P) M := by
  rw [powMod_eq] at h1 ⊢
  conv_lhs => rw [← Nat.div_add_mod d P]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h1, ← Nat.pow_mod, one_pow,
    ← Nat.mul_mod, one_mul]

private theorem aurifeuillean_mul {m : ℕ} (hm : m % 2 = 1) :
    (2 ^ m - 2 ^ ((m + 1) / 2) + 1) * (2 ^ m + 2 ^ ((m + 1) / 2) + 1) = 4 ^ m + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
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

private theorem order_four_mul {r m : ℕ} (hr : r.Prime) (h2 : 2 < r)
    (hm : m % 2 = 1) (hd : r ∣ 4 ^ m + 1) :
    4 ∣ orderOf (2 : ZMod r) ∧
      orderOf (2 : ZMod r) / 4 ∣ m ∧
      r ∣ 4 ^ (orderOf (2 : ZMod r) / 4) + 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have htwo_ne : (2 : ZMod r) ≠ 0 := by
    intro h
    have h2r := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) h2r
    omega
  have hz := (ZMod.natCast_eq_zero_iff (4 ^ m + 1) r).mpr hd
  push_cast at hz
  have h2m : (2 : ZMod r) ^ (2 * m) = -1 := by
    have h4 : (4 : ZMod r) ^ m = (2 : ZMod r) ^ (2 * m) := by
      rw [pow_mul]
      norm_num
    linear_combination hz - h4
  have h4m : (2 : ZMod r) ^ (4 * m) = 1 := by
    rw [show 4 * m = 2 * m * 2 by ring, pow_mul, h2m]
    norm_num
  set o := orderOf (2 : ZMod r)
  have ho_dvd : o ∣ 4 * m := orderOf_dvd_of_pow_eq_one h4m
  have ho_not : ¬ (o ∣ 2 * m) := by
    intro h
    have h1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [h2m] at h1
    exact htwo_ne (by linear_combination -h1)
  have h4o : 4 ∣ o := by
    by_contra hnot4
    have hmod : o % 4 = 1 ∨ o % 4 = 2 ∨ o % 4 = 3 := by omega
    rcases hmod with h1 | h2o | h3
    · have hcop : Nat.Coprime o 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
      exact ho_not (hcop.dvd_of_dvd_mul_left (by rwa [show 4 * m = 2 * (2 * m) by ring] at ho_dvd))
    · obtain ⟨u, hu⟩ : 2 ∣ o := Nat.dvd_of_mod_eq_zero (by omega)
      have huodd : u % 2 = 1 := by omega
      have hcop : Nat.Coprime u 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
      have hu2m : u ∣ 2 * m := by
        have : 2 * u ∣ 2 * (2 * m) := by
          rw [← hu]
          rwa [show 4 * m = 2 * (2 * m) by ring] at ho_dvd
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) this
      have hum : u ∣ m := hcop.dvd_of_dvd_mul_left hu2m
      exact ho_not (hu ▸ Nat.mul_dvd_mul_left 2 hum)
    · have hcop : Nat.Coprime o 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
      exact ho_not (hcop.dvd_of_dvd_mul_left (by rwa [show 4 * m = 2 * (2 * m) by ring] at ho_dvd))
  have ho_eq : o = 4 * (o / 4) := by omega
  have hdm : o / 4 ∣ m := by
    rw [ho_eq] at ho_dvd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) ho_dvd
  have hd_pos : 0 < o / 4 := by
    by_contra h0
    have hz0 : o / 4 = 0 := by omega
    rw [hz0] at hdm
    have hm0 := zero_dvd_iff.mp hdm
    omega
  have hsq : ((2 : ZMod r) ^ (2 * (o / 4))) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * (o / 4) * 2 = o by omega]
    exact pow_orderOf_eq_one (2 : ZMod r)
  have hne1 : (2 : ZMod r) ^ (2 * (o / 4)) ≠ 1 := by
    intro h
    have hdiv := orderOf_dvd_of_pow_eq_one h
    have := Nat.le_of_dvd (by omega : 0 < 2 * (o / 4)) hdiv
    omega
  have hneg : (2 : ZMod r) ^ (2 * (o / 4)) = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hr_dvd : r ∣ 4 ^ (o / 4) + 1 := by
    apply (ZMod.natCast_eq_zero_iff (4 ^ (o / 4) + 1) r).mp
    push_cast
    have h4 : (4 : ZMod r) ^ (o / 4) = (2 : ZMod r) ^ (2 * (o / 4)) := by
      rw [pow_mul]; norm_num
    rw [h4, hneg, neg_add_cancel]
  exact ⟨h4o, hdm, hr_dvd⟩

private theorem prime_mod_four_of_dvd_four_pow_add_one {r d : ℕ} (hr : r.Prime)
    (hd_pos : 0 < d) (hd : r ∣ 4 ^ d + 1) : r % 4 = 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hmod : (4 ^ d + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
    have h4 : 4 ^ d % 2 = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      rw [pow_succ, Nat.mul_mod]
      norm_num
    omega
  have hz := (ZMod.natCast_eq_zero_iff (4 ^ d + 1) r).mpr hd
  push_cast at hz
  have hsq : IsSquare (-1 : ZMod r) := by
    refine ⟨(2 : ZMod r) ^ d, ?_⟩
    have h4 : (4 : ZMod r) ^ d = ((2 : ZMod r) ^ d) * ((2 : ZMod r) ^ d) := by
      rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination -hz + h4
  have hne3 := (ZMod.exists_sq_eq_neg_one_iff (p := r)).mp hsq
  have hodd := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  omega

private theorem not_dvd_25_four_pow_add_one {d : ℕ} (hd_odd : d % 2 = 1) (hnot5 : ¬ (5 ∣ d)) :
    ¬ (25 ∣ 4 ^ d + 1) := by
  intro h25
  have hmod : (4 ^ d + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd h25
  have hper := four_pow_mod_periodic (M := 25) (P := 10) (by decide +kernel) d
  have hrem : d % 10 = 1 ∨ d % 10 = 3 ∨ d % 10 = 7 ∨ d % 10 = 9 := by omega
  have hcheck : ∀ x : Fin 10, (x.val = 1 ∨ x.val = 3 ∨ x.val = 7 ∨ x.val = 9) →
      (powMod 4 x.val 25 + 1) % 25 ≠ 0 := by decide +kernel
  have hc := hcheck ⟨d % 10, Nat.mod_lt d (by decide)⟩ hrem
  rw [Nat.add_mod, hper] at hmod
  exact hc (by simpa [Nat.add_mod] using hmod)

private theorem cofactor_ge_1005 {d p q n : ℕ}
    (hd_odd : d % 2 = 1) (hprim3 : ∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1)
    (hp : p.Prime) (hq : q.Prime) (hp605 : 605 ≤ p) (hlt : p < q)
    (hN : 4 + n ^ 2 = p * q) (hn : n % 2 = 1) (hdvd : p * q ∣ 4 ^ d + 1) :
    (4 ^ d + 1) / (p * q) % 40 = 5 ∧
      ¬ (25 ∣ (4 ^ d + 1) / (p * q)) ∧
      (3 ∣ d → 65 ∣ (4 ^ d + 1) / (p * q)) ∧
      1005 ≤ (4 ^ d + 1) / (p * q) := by
  set c := (4 ^ d + 1) / (p * q)
  have hc_mul : p * q * c = 4 ^ d + 1 := Nat.mul_div_cancel' hdvd
  have hc_dvd : c ∣ 4 ^ d + 1 := ⟨p * q, by rw [← hc_mul, mul_comm]⟩
  have hnot5d : ¬ (5 ∣ d) := by
    intro h5
    have := hprim3 5 (by decide) h5
    omega
  have hnot17d : ¬ (17 ∣ d) := by
    intro h17
    have := hprim3 17 (by decide) h17
    omega
  have hd_ge_2 : 2 ≤ d := by
    by_contra hlt2
    have hd1 : d = 1 := by omega
    rw [hd1] at hdvd
    have := Nat.le_of_dvd (by decide : 0 < 4 ^ 1 + 1) (dvd_trans (dvd_mul_right p q) hdvd)
    omega
  have h4d8 : (4 ^ d + 1) % 8 = 1 := by
    have hsplit : d = 2 + (d - 2) := by omega
    rw [hsplit, pow_add]
    norm_num [Nat.add_mod, Nat.mul_mod]
  have hpq8 : (p * q) % 8 = 5 := by
    rw [← hN]
    have h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
    rw [Nat.add_mod, Nat.pow_mod]
    rcases h with h | h | h | h <;> norm_num [h]
  have hc8 : c % 8 = 5 := by
    have hmod : (p * q * c) % 8 = 1 := by rw [hc_mul]; exact h4d8
    rw [Nat.mul_mod, hpq8] at hmod
    have hlt8 : c % 8 < 8 := Nat.mod_lt c (by decide)
    interval_cases h : c % 8 <;> simp_all
  have hprime_dvd_c : ∀ r : ℕ, r.Prime → r < 605 → r ∣ 4 ^ d + 1 → r ∣ c := by
    intro r hr hrlt hr4
    rw [← hc_mul] at hr4
    rcases hr.dvd_mul.mp hr4 with hrpq | hrc
    · rcases hr.dvd_mul.mp hrpq with hrp | hrq
      · have := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp; omega
      · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq; omega
    · exact hrc
  have h5_4d : 5 ∣ 4 ^ d + 1 := by
    have hodd : Odd d := Nat.odd_iff.mpr hd_odd
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow 4 1
  have h5c : 5 ∣ c := hprime_dvd_c 5 (by decide) (by omega) h5_4d
  have hc40 : c % 40 = 5 := by omega
  have hnot25c : ¬ (25 ∣ c) := fun h25 => not_dvd_25_four_pow_add_one hd_odd hnot5d (h25.trans hc_dvd)
  have h3_65 : 3 ∣ d → 65 ∣ c := by
    intro h3
    obtain ⟨s, hs⟩ := h3
    have hsodd : Odd s := Nat.odd_iff.mpr (by omega)
    have h65_4d : 65 ∣ 4 ^ d + 1 := by
      rw [hs, pow_mul]
      have htmp : 4 ^ 3 + 1 ∣ (4 ^ 3) ^ s + 1 := by
        simpa only [one_pow] using hsodd.nat_add_dvd_pow_add_pow (4 ^ 3) 1
      exact htmp
    have h13c : 13 ∣ c := hprime_dvd_c 13 (by decide) (by omega) ((by decide : 13 ∣ 65).trans h65_4d)
    exact (by decide : Nat.Coprime 5 13).mul_dvd_of_dvd_of_dvd h5c h13c
  refine ⟨hc40, hnot25c, h3_65, ?_⟩
  by_contra hlt1005
  obtain ⟨u, hu⟩ := h5c
  have hu8 : u % 8 = 1 := by omega
  have hu5 : u % 5 ≠ 0 := by
    intro h0
    apply hnot25c
    obtain ⟨v, hv⟩ : 5 ∣ u := Nat.dvd_of_mod_eq_zero h0
    exact ⟨v, by rw [hu, hv]; ring⟩
  have hu_lt : u < 201 := by omega
  have hu_mem : u ∈ ([1, 9, 17, 33, 41, 49, 57, 73, 81, 89, 97, 113, 121, 129, 137, 153, 161, 169, 177, 193] : List ℕ) := by
    have hcheck : ∀ x : Fin 201, x.val % 8 = 1 → x.val % 5 ≠ 0 →
        x.val ∈ ([1, 9, 17, 33, 41, 49, 57, 73, 81, 89, 97, 113, 121, 129, 137, 153, 161, 169, 177, 193] : List ℕ) := by
      decide +kernel
    exact hcheck ⟨u, hu_lt⟩ hu8 hu5
  have hmod4_bad : ∀ r : ℕ, r.Prime → r % 4 = 3 → ¬ (r ∣ u) := by
    intro r hr hr3 hru
    have hr4 : r ∣ 4 ^ d + 1 := (hru.trans (hu ▸ dvd_mul_left u 5)).trans hc_dvd
    have := prime_mod_four_of_dvd_four_pow_add_one hr (by omega) hr4
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_mem
  rcases hu_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hc5 : c = 5 := by omega
    rw [hc5, ← hN] at hc_mul
    have heq : 5 * n ^ 2 + 19 = 4 ^ d := by omega
    have h3d : 3 ∣ d := by
      have h9 : (5 * n ^ 2 + 19) % 9 = 4 ^ d % 9 := congrArg (· % 9) heq
      have hper := four_pow_mod_periodic (M := 9) (P := 3) (by decide +kernel) d
      rw [hper] at h9
      have hLHS : (5 * n ^ 2 + 19) % 9 = 0 ∨ (5 * n ^ 2 + 19) % 9 = 1 ∨
          (5 * n ^ 2 + 19) % 9 = 3 ∨ (5 * n ^ 2 + 19) % 9 = 6 := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
        have : n % 9 < 9 := Nat.mod_lt n (by decide)
        interval_cases (n % 9) <;> decide
      have : d % 3 < 3 := Nat.mod_lt d (by decide)
      interval_cases h3 : d % 3
      · exact Nat.dvd_of_mod_eq_zero h3
      · have hval : powMod 4 1 9 = 4 := by decide +kernel
        rw [hval] at h9; omega
      · have hval : powMod 4 2 9 = 7 := by decide +kernel
        rw [hval] at h9; omega
    have h65 := h3_65 h3d
    rw [hc5] at h65
    exact (by decide : ¬ 65 ∣ 5) h65
  · exact hmod4_bad 3 (by decide) (by decide) (by decide)
  · have h17 : (4 ^ d + 1) % 17 = 0 := Nat.mod_eq_zero_of_dvd ((hu ▸ dvd_mul_left 17 5).trans hc_dvd)
    have hper := four_pow_mod_periodic (M := 17) (P := 4) (by decide +kernel) d
    have hc : ∀ x : Fin 4, x.val % 2 = 1 → (powMod 4 x.val 17 + 1) % 17 ≠ 0 := by decide +kernel
    rw [Nat.add_mod, hper] at h17
    exact hc ⟨d % 4, Nat.mod_lt d (by decide)⟩ (show d % 4 % 2 = 1 by omega) (by simpa [Nat.add_mod] using h17)
  · exact hmod4_bad 3 (by decide) (by decide) (by decide)
  · have h41 : (4 ^ d + 1) % 41 = 0 := Nat.mod_eq_zero_of_dvd ((hu ▸ dvd_mul_left 41 5).trans hc_dvd)
    have hper := four_pow_mod_periodic (M := 41) (P := 10) (by decide +kernel) d
    have hc : ∀ x : Fin 10, x.val % 2 = 1 → (powMod 4 x.val 41 + 1) % 41 = 0 → x.val = 5 := by decide +kernel
    rw [Nat.add_mod, hper] at h41
    have hd5 : d % 10 = 5 := hc ⟨d % 10, Nat.mod_lt d (by decide)⟩ (show d % 10 % 2 = 1 by omega) (by simpa [Nat.add_mod] using h41)
    exact hnot5d (Nat.dvd_of_mod_eq_zero (by omega))
  · exact hmod4_bad 7 (by decide) (by decide) (by decide)
  · exact hmod4_bad 3 (by decide) (by decide) (by decide)
  · have h73 : (4 ^ d + 1) % 73 = 0 := Nat.mod_eq_zero_of_dvd ((hu ▸ dvd_mul_left 73 5).trans hc_dvd)
    have hper := four_pow_mod_periodic (M := 73) (P := 9) (by decide +kernel) d
    have hc : ∀ x : Fin 9, (powMod 4 x.val 73 + 1) % 73 ≠ 0 := by decide +kernel
    rw [Nat.add_mod, hper] at h73
    exact hc ⟨d % 9, Nat.mod_lt d (by decide)⟩ (by simpa [Nat.add_mod] using h73)
  · exact hmod4_bad 3 (by decide) (by decide) (by decide)
  · have h89 : (4 ^ d + 1) % 89 = 0 := Nat.mod_eq_zero_of_dvd ((hu ▸ dvd_mul_left 89 5).trans hc_dvd)
    have hper := four_pow_mod_periodic (M := 89) (P := 11) (by decide +kernel) d
    have hc : ∀ x : Fin 11, (powMod 4 x.val 89 + 1) % 89 ≠ 0 := by decide +kernel
    rw [Nat.add_mod, hper] at h89
    exact hc ⟨d % 11, Nat.mod_lt d (by decide)⟩ (by simpa [Nat.add_mod] using h89)
  · have h97 : (4 ^ d + 1) % 97 = 0 := Nat.mod_eq_zero_of_dvd ((hu ▸ dvd_mul_left 97 5).trans hc_dvd)
    have hper := four_pow_mod_periodic (M := 97) (P := 24) (by decide +kernel) d
    have hc : ∀ x : Fin 24, x.val % 2 = 1 → (powMod 4 x.val 97 + 1) % 97 ≠ 0 := by decide +kernel
    rw [Nat.add_mod, hper] at h97
    exact hc ⟨d % 24, Nat.mod_lt d (by decide)⟩ (show d % 24 % 2 = 1 by omega) (by simpa [Nat.add_mod] using h97)
  · have h113 : (4 ^ d + 1) % 113 = 0 := Nat.mod_eq_zero_of_dvd ((hu ▸ dvd_mul_left 113 5).trans hc_dvd)
    have hper := four_pow_mod_periodic (M := 113) (P := 14) (by decide +kernel) d
    have hc : ∀ x : Fin 14, x.val % 2 = 1 → (powMod 4 x.val 113 + 1) % 113 = 0 → x.val = 7 := by decide +kernel
    rw [Nat.add_mod, hper] at h113
    have hd7_rem : d % 14 = 7 := hc ⟨d % 14, Nat.mod_lt d (by decide)⟩ (show d % 14 % 2 = 1 by omega) (by simpa [Nat.add_mod] using h113)
    have h7d : 7 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨s, hs⟩ := h7d
    have hsodd : Odd s := Nat.odd_iff.mpr (by omega)
    have h47 : 4 ^ 7 + 1 ∣ 4 ^ d + 1 := by
      rw [hs, pow_mul]
      simpa only [one_pow] using hsodd.nat_add_dvd_pow_add_pow (4 ^ 7) 1
    have h29c : 29 ∣ c := hprime_dvd_c 29 (by decide) (by omega) ((by decide : 29 ∣ 4 ^ 7 + 1).trans h47)
    rw [hu] at h29c
    exact (by decide : ¬ 29 ∣ 5 * 113) h29c
  · exact hmod4_bad 11 (by decide) (by decide) (by decide)
  · exact hmod4_bad 3 (by decide) (by decide) (by decide)
  · have h137 : (4 ^ d + 1) % 137 = 0 := Nat.mod_eq_zero_of_dvd ((hu ▸ dvd_mul_left 137 5).trans hc_dvd)
    have hper := four_pow_mod_periodic (M := 137) (P := 34) (by decide +kernel) d
    have hc : ∀ x : Fin 34, x.val % 2 = 1 → (powMod 4 x.val 137 + 1) % 137 = 0 → x.val = 17 := by decide +kernel
    rw [Nat.add_mod, hper] at h137
    have hd17 : d % 34 = 17 := hc ⟨d % 34, Nat.mod_lt d (by decide)⟩ (show d % 34 % 2 = 1 by omega) (by simpa [Nat.add_mod] using h137)
    exact hnot17d (Nat.dvd_of_mod_eq_zero (by omega))
  · exact hmod4_bad 3 (by decide) (by decide) (by decide)
  · exact hmod4_bad 7 (by decide) (by decide) (by decide)
  · have h169 : (4 ^ d + 1) % 169 = 0 := Nat.mod_eq_zero_of_dvd ((hu ▸ dvd_mul_left 169 5).trans hc_dvd)
    have hper := four_pow_mod_periodic (M := 169) (P := 78) (by decide +kernel) d
    have hc : ∀ x : Fin 78, x.val % 2 = 1 → (powMod 4 x.val 169 + 1) % 169 = 0 → x.val = 39 := by decide +kernel
    rw [Nat.add_mod, hper] at h169
    have hd39 : d % 78 = 39 := hc ⟨d % 78, Nat.mod_lt d (by decide)⟩ (show d % 78 % 2 = 1 by omega) (by simpa [Nat.add_mod] using h169)
    have h13d : 13 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨s, hs⟩ := h13d
    have hsodd : Odd s := Nat.odd_iff.mpr (by omega)
    have h413 : 4 ^ 13 + 1 ∣ 4 ^ d + 1 := by
      rw [hs, pow_mul]
      simpa only [one_pow] using hsodd.nat_add_dvd_pow_add_pow (4 ^ 13) 1
    have h53c : 53 ∣ c := hprime_dvd_c 53 (by decide) (by omega) ((by decide : 53 ∣ 4 ^ 13 + 1).trans h413)
    rw [hu] at h53c
    exact (by decide : ¬ 53 ∣ 5 * 169) h53c
  · exact hmod4_bad 3 (by decide) (by decide) (by decide)
  · have h193 : (4 ^ d + 1) % 193 = 0 := Nat.mod_eq_zero_of_dvd ((hu ▸ dvd_mul_left 193 5).trans hc_dvd)
    have hper := four_pow_mod_periodic (M := 193) (P := 48) (by decide +kernel) d
    have hc : ∀ x : Fin 48, x.val % 2 = 1 → (powMod 4 x.val 193 + 1) % 193 ≠ 0 := by decide +kernel
    rw [Nat.add_mod, hper] at h193
    exact hc ⟨d % 48, Nat.mod_lt d (by decide)⟩ (show d % 48 % 2 = 1 by omega) (by simpa [Nat.add_mod] using h193)

/-- Non-primitive / small-order range 13 <= d <= 150 where d = lcm(ord_p(2)/4, ord_q(2)/4). -/
def H1 : Prop :=
  ∀ d : ℕ, 13 ≤ d → d ≤ 150 → d % 2 = 1 → ¬ (9 ∣ d) →
    (∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) →
    ∀ p q n : ℕ, p.Prime → q.Prime → 605 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * d ∣ p - 1 → 4 * d ∣ q - 1 →
      (p ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ p ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) →
      (q ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ q ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2

/-- Intermediate least-common-exponent range 150 < d <= 192 (6 admissible values: 151..183). -/
def H2 : Prop :=
  ∀ d : ℕ, 150 < d → d ≤ 192 → d % 2 = 1 → ¬ (9 ∣ d) →
    (∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) →
    ∀ p q n : ℕ, p.Prime → q.Prime → 605 ≤ p → p < q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      4 * d ∣ p - 1 → 4 * d ∣ q - 1 →
      (p ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ p ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) →
      (q ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ q ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2

/-- Remaining least-common-exponent tail d > 192 with strengthened order, cofactor, and congruence bounds. -/
def H3 : Prop :=
  ∀ d : ℕ, 192 < d → d % 2 = 1 → ¬ (9 ∣ d) →
    (∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) →
    ∀ p q n : ℕ, p.Prime → q.Prime → 773 ≤ p → p + 4 * d ≤ q →
      ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
      (p * q) % 5 = 3 ∨ (p * q) % 5 = 4 →
      4 * d ∣ p - 1 → 4 * d ∣ q - 1 → 4 * d ∣ n ^ 2 + 3 →
      Nat.lcm (orderOf (2 : ZMod p) / 4) (orderOf (2 : ZMod q) / 4) = d →
      p * q ∣ 4 ^ d + 1 →
      (4 ^ d + 1) / (p * q) % 40 = 5 →
      ¬ (25 ∣ (4 ^ d + 1) / (p * q)) →
      (3 ∣ d → 65 ∣ (4 ^ d + 1) / (p * q)) →
      1005 ≤ (4 ^ d + 1) / (p * q) →
      (p ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ p ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) →
      (q ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ q ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) →
      n % 2 = 1 → p * q ≠ 4 + n ^ 2

theorem main : H1 → H2 → H3 → OMA.R_mo_239499_R2_H1_R2.H2 := by
  intro h1 h2 h3 m hm150 hmodd hnot9 hprim3 p q n hp hq h73 hlt hmod8 hgcd hpq_m _ _ _ _ hn hEq
  have hp4 : p % 4 = 1 := by omega
  have hq4 : q % 4 = 1 := by omega
  have hmp : 4 * m ∣ p - 1 := by
    have h1d : 4 * m ∣ 4 * ((p - 1) / 4) := Nat.mul_dvd_mul_left 4 (hgcd ▸ Nat.gcd_dvd_left _ _)
    rwa [show 4 * ((p - 1) / 4) = p - 1 by omega] at h1d
  have hmq : 4 * m ∣ q - 1 := by
    have h1d : 4 * m ∣ 4 * ((q - 1) / 4) := Nat.mul_dvd_mul_left 4 (hgcd ▸ Nat.gcd_dvd_right _ _)
    rwa [show 4 * ((q - 1) / 4) = q - 1 by omega] at h1d
  have hp605 : 605 ≤ p := by
    have hle := Nat.le_of_dvd (by omega : 0 < p - 1) hmp
    omega
  have hp_m : p ∣ 4 ^ m + 1 := (dvd_mul_right p q).trans hpq_m
  have hq_m : q ∣ 4 ^ m + 1 := (dvd_mul_left q p).trans hpq_m
  obtain ⟨_, hdp_m, hp_dp⟩ := order_four_mul hp (by omega) hmodd hp_m
  obtain ⟨_, hdq_m, hq_dq⟩ := order_four_mul hq (by omega) hmodd hq_m
  set d_p := orderOf (2 : ZMod p) / 4
  set d_q := orderOf (2 : ZMod q) / 4
  set d := Nat.lcm d_p d_q
  have hd_m : d ∣ m := Nat.lcm_dvd hdp_m hdq_m
  have hd_odd : d % 2 = 1 := by
    obtain ⟨k, hk⟩ := hd_m
    have hmk : (d * k) % 2 = 1 := by rw [← hk]; exact hmodd
    rw [Nat.mul_mod] at hmk
    by_contra hne
    have hd0 : d % 2 = 0 := by omega
    simp [hd0] at hmk
  have hd_not9 : ¬ (9 ∣ d) := fun h9 => hnot9 (h9.trans hd_m)
  have hd_prim3 : ∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1 :=
    fun r hr hrd => hprim3 r hr (hrd.trans hd_m)
  have hp_d : p ∣ 4 ^ d + 1 := by
    obtain ⟨t, ht⟩ := Nat.dvd_lcm_left d_p d_q
    have htodd : Odd t := Nat.odd_iff.mpr (by
      have hmt : (d_p * t) % 2 = 1 := by rw [← ht]; exact hd_odd
      rw [Nat.mul_mod] at hmt
      by_contra hne
      have ht0 : t % 2 = 0 := by omega
      simp [ht0] at hmt)
    have hpow : 4 ^ d_p + 1 ∣ 4 ^ d + 1 := by
      have ht' : d = d_p * t := ht
      rw [ht', pow_mul]
      simpa only [one_pow] using htodd.nat_add_dvd_pow_add_pow (4 ^ d_p) 1
    exact hp_dp.trans hpow
  have hq_d : q ∣ 4 ^ d + 1 := by
    obtain ⟨t, ht⟩ := Nat.dvd_lcm_right d_p d_q
    have htodd : Odd t := Nat.odd_iff.mpr (by
      have hmt : (d_q * t) % 2 = 1 := by rw [← ht]; exact hd_odd
      rw [Nat.mul_mod] at hmt
      by_contra hne
      have ht0 : t % 2 = 0 := by omega
      simp [ht0] at hmt)
    have hpow : 4 ^ d_q + 1 ∣ 4 ^ d + 1 := by
      have ht' : d = d_q * t := ht
      rw [ht', pow_mul]
      simpa only [one_pow] using htodd.nat_add_dvd_pow_add_pow (4 ^ d_q) 1
    exact hq_dq.trans hpow
  have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
    omega
  have hpq_d : p * q ∣ 4 ^ d + 1 := hcop.mul_dvd_of_dvd_of_dvd hp_d hq_d
  have hdp_sub : 4 * d ∣ p - 1 := (Nat.mul_dvd_mul_left 4 hd_m).trans hmp
  have hdq_sub : 4 * d ∣ q - 1 := (Nat.mul_dvd_mul_left 4 hd_m).trans hmq
  have hd_ge_13 : 13 ≤ d := by
    by_contra hlt13
    have hcases : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9 ∨ d = 11 := by omega
    rcases hcases with hd1 | hd3 | hd5 | hd7 | hd9 | hd11
    · rw [hd1] at hp_d
      have := Nat.le_of_dvd (by decide : 0 < 4 ^ 1 + 1) hp_d; omega
    · rw [hd3] at hp_d
      have := Nat.le_of_dvd (by decide : 0 < 4 ^ 3 + 1) hp_d; omega
    · have := hd_prim3 5 (by decide) (by rw [hd5]); omega
    · rw [hd7] at hp_d
      have hfac : 4 ^ 7 + 1 = 5 * (29 * 113) := by decide
      rw [hfac] at hp_d
      rcases hp.dvd_mul.mp hp_d with h5 | h29_113
      · have := Nat.le_of_dvd (by decide : 0 < 5) h5; omega
      · rcases hp.dvd_mul.mp h29_113 with h29 | h113
        · have := Nat.le_of_dvd (by decide : 0 < 29) h29; omega
        · have := Nat.le_of_dvd (by decide : 0 < 113) h113; omega
    · exact hd_not9 (by rw [hd9])
    · have := hd_prim3 11 (by decide) (by rw [hd11]); omega
  have haur := aurifeuillean_mul hd_odd
  have hp_aur : p ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ p ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1 :=
    hp.dvd_mul.mp (haur.symm ▸ hp_d)
  have hq_aur : q ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∨ q ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1 :=
    hq.dvd_mul.mp (haur.symm ▸ hq_d)
  by_cases hle150 : d ≤ 150
  · exact h1 d hd_ge_13 hle150 hd_odd hd_not9 hd_prim3 p q n hp hq hp605 hlt hmod8
      hdp_sub hdq_sub hp_aur hq_aur hn hEq
  by_cases hle192 : d ≤ 192
  · exact h2 d (by omega) hle192 hd_odd hd_not9 hd_prim3 p q n hp hq hp605 hlt hmod8
      hdp_sub hdq_sub hp_aur hq_aur hn hEq
  have hd192 : 192 < d := by omega
  have hp773 : 773 ≤ p := by
    have hle := Nat.le_of_dvd (by omega : 0 < p - 1) hdp_sub
    omega
  have hq_gap : p + 4 * d ≤ q := by
    obtain ⟨a, ha⟩ := hdp_sub
    obtain ⟨b, hb⟩ := hdq_sub
    have hpe : p = 4 * d * a + 1 := by omega
    have hqe : q = 4 * d * b + 1 := by omega
    have hab : a < b := by
      by_contra hba
      have hle : b ≤ a := Nat.le_of_not_lt hba
      have := Nat.mul_le_mul_left (4 * d) hle
      omega
    have hmul : 4 * d * (a + 1) ≤ 4 * d * b := Nat.mul_le_mul_left (4 * d) hab
    have hdist : 4 * d * (a + 1) = 4 * d * a + 4 * d := by ring
    omega
  have hpq5 : (p * q) % 5 = 3 ∨ (p * q) % 5 = 4 := by
    have hp5 : ¬ 5 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp h
      omega
    have hq5 : ¬ 5 ∣ q := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp h
      omega
    have hpq_ne0 : (p * q) % 5 ≠ 0 := by
      intro h0
      rcases (by decide : Nat.Prime 5).dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with h | h
      · exact hp5 h
      · exact hq5 h
    have hsq5 : (4 + n ^ 2) % 5 = 0 ∨ (4 + n ^ 2) % 5 = 3 ∨ (4 + n ^ 2) % 5 = 4 := by
      rw [Nat.add_mod, Nat.pow_mod]
      have : n % 5 < 5 := Nat.mod_lt n (by decide)
      interval_cases (n % 5) <;> decide
    rw [hEq] at hpq_ne0 ⊢
    omega
  have h4d_n : 4 * d ∣ n ^ 2 + 3 := by
    obtain ⟨a, ha⟩ := hdp_sub
    obtain ⟨b, hb⟩ := hdq_sub
    refine ⟨4 * d * a * b + a + b, ?_⟩
    have hpe : p = 4 * d * a + 1 := by omega
    have hqe : q = 4 * d * b + 1 := by omega
    have hprod : p * q = 4 * d * (4 * d * a * b + a + b) + 1 := by
      rw [hpe, hqe]
      ring
    omega
  have ⟨hc40, hnot25c, h3_65, hc1005⟩ :=
    cofactor_ge_1005 hd_odd hd_prim3 hp hq hp605 hlt hEq.symm hn hpq_d
  exact h3 d hd192 hd_odd hd_not9 hd_prim3 p q n hp hq hp773 hq_gap hmod8 hpq5
    hdp_sub hdq_sub h4d_n rfl hpq_d hc40 hnot25c h3_65 hc1005 hp_aur hq_aur hn hEq

end OMA.R_mo_239499_R2_H1_R2_H2_R1
