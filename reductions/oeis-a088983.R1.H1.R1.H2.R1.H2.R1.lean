import OMAReductions.R_oeis_a088983_R1_H1_R1_H2_R1

namespace OMA.R_oeis_a088983_R1_H1_R1_H2_R1_H2_R1

/-- A prime divisible by a smaller prime r does not exist. -/
theorem j_no_prime {P r : ℕ} (hP : P.Prime) (hr : r.Prime) (h : P % r = 0) (hbig : r < P) :
    False := by
  have := (Nat.prime_dvd_prime_iff_eq hr hP).mp (Nat.dvd_of_mod_eq_zero h)
  omega

/-- A prime power divisible by a prime p is a power of p. -/
theorem j_pow_of_dvd {p M : ℕ} (hp : p.Prime) (hpp : IsPrimePow M) (hd : p ∣ M) :
    ∃ j, M = p ^ j := by
  obtain ⟨q, j, hq, -, rfl⟩ := (isPrimePow_nat_iff M).mp hpp
  have e : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  exact ⟨j, by rw [e]⟩

/-- Residues of a power through a period: a^d = 1 mod M gives a^k mod M = a^(k mod d) mod M. -/
theorem j_pmod {a M d : ℕ} (h : a ^ d ≡ 1 [MOD M]) (k : ℕ) : a ^ k % M = a ^ (k % d) % M :=
  R_oeis_a088983_R1_H1_R1_H2_R1.cyc h k

/-- Square obstruction: X^2 = 2^x*3^y + 1 with x, y ≥ 1 only for X = 5, 7, 17
(X = 2m+1, 4m(m+1) = 2^x*3^y, so m and m+1 are a power of 2 and a power of 3). -/
theorem j_nosq {X x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : X ^ 2 = 2 ^ x * 3 ^ y + 1) :
    X = 5 ∨ X = 7 ∨ X = 17 := by
  have h2M : 2 ∣ 2 ^ x * 3 ^ y := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have h3M : 3 ∣ 2 ^ x * 3 ^ y := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have hpos : 0 < 2 ^ x * 3 ^ y := by positivity
  have hXo : X % 2 = 1 := by
    rcases Nat.even_or_odd X with ⟨k, hk⟩ | hk
    · subst hk
      have e : (k + k) ^ 2 = 4 * (k * k) := by ring
      omega
    · exact Nat.odd_iff.mp hk
  obtain ⟨m, rfl⟩ : ∃ m, X = 2 * m + 1 := ⟨X / 2, by omega⟩
  have hprod : 4 * (m * (m + 1)) = 2 ^ x * 3 ^ y := by
    have e : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp at hprod
    · exact h0
  have dm : m ∣ 2 ^ x * 3 ^ y := ⟨4 * (m + 1), by rw [← hprod]; ring⟩
  have dm1 : m + 1 ∣ 2 ^ x * 3 ^ y := ⟨4 * m, by rw [← hprod]; ring⟩
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | hk
  · obtain ⟨j, hj⟩ := R_oeis_a088983_R1_H1_R1_H2_R1.odd_dvd_smooth dm1 (by omega)
    have hj1 : j ≠ 0 := by
      rintro rfl
      simp at hj
      omega
    have h3m1 : 3 ∣ m + 1 := by rw [hj]; exact dvd_pow_self 3 hj1
    obtain ⟨n, hn⟩ := R_oeis_a088983_R1_H1_R1_H2_R1.not3_dvd_smooth dm (by omega)
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        simp at hn
        omega
      · exact h0
    rcases R_oeis_a088983_R1_H1_R1_H2_R1.catalan_plus hn1 (by rw [← hn]; exact hj) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      norm_num at hn
      omega
    · right; right
      norm_num at hn
      omega
  · obtain ⟨j, hj⟩ := R_oeis_a088983_R1_H1_R1_H2_R1.odd_dvd_smooth dm (Nat.odd_iff.mp hk)
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      simp at hj
      subst hj
      omega
    · have h3m : 3 ∣ m := by rw [hj]; exact dvd_pow_self 3 (by omega)
      obtain ⟨n, hn⟩ := R_oeis_a088983_R1_H1_R1_H2_R1.not3_dvd_smooth dm1 (by omega)
      obtain ⟨-, rfl⟩ := R_oeis_a088983_R1_H1_R1_H2_R1.catalan_minus hj0 (by rw [← hn, ← hj])
      right; left
      norm_num at hj
      omega

/-- Writing n = 5^u * 7^v when 5 and 7 divide n and ω(n) = 2. -/
theorem j_five_seven {n : ℕ} (hn : n ≠ 0) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (hω : n.primeFactors.card = 2) : ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ n = 5 ^ u * 7 ^ v := by
  obtain ⟨u, w, hw5, hnw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 5 (by norm_num)
  have hu : u ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hnw
    exact hw5 (hnw ▸ h5)
  have hpp : IsPrimePow w :=
    R_oeis_a088983_R1_H1_R1_H2_R1.h4_cofactor Nat.prime_five hu hw5 (hnw ▸ hω)
  have h7w : 7 ∣ w :=
    (Nat.Coprime.pow_left u (by norm_num : Nat.Coprime 5 7)).symm.dvd_of_dvd_mul_left (hnw ▸ h7)
  obtain ⟨v, rfl⟩ := j_pow_of_dvd (by norm_num) hpp h7w
  have hv : v ≠ 0 := by
    rintro rfl
    norm_num at h7w
  exact ⟨u, v, hu, hv, hnw⟩

/-- S-unit, plus side: 5 and 7 cannot both divide 2^A*3^B + 1 (A ≥ 3, B ≥ 1) when ω = 2.
Mod 3 and mod 8 force both exponents even, and then a square contradicts `j_nosq`. -/
theorem j_sunit_plus {A B : ℕ} (hA : 3 ≤ A) (hB : 1 ≤ B) (h5 : 5 ∣ 2 ^ A * 3 ^ B + 1)
    (h7 : 7 ∣ 2 ^ A * 3 ^ B + 1) (hω : (2 ^ A * 3 ^ B + 1).primeFactors.card = 2) : False := by
  obtain ⟨u, v, hu, hv, he⟩ := j_five_seven (by omega) h5 h7 hω
  clear hω h5 h7
  have h8 : 8 ∣ 2 ^ A * 3 ^ B :=
    dvd_mul_of_dvd_left (by rw [show (8:ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 hA) _
  have h3 : 3 ∣ 2 ^ A * 3 ^ B := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have m3 : 5 ^ u * 7 ^ v % 3 = 1 := by omega
  have m8 : 5 ^ u * 7 ^ v % 8 = 1 := by omega
  have c3 := j_pmod (a := 5) (M := 3) (d := 2) (by decide) u
  have c8 := j_pmod (a := 5) (M := 8) (d := 2) (by decide) u
  have d8 := j_pmod (a := 7) (M := 8) (d := 2) (by decide) v
  have d3 : 7 ^ v % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [Nat.mul_mod] at m3 m8
  have hu2 : u % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one u with h | h
    · exact h
    · rw [h] at c3
      rw [c3, d3] at m3
      norm_num at m3
  have hv2 : v % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    · exact h
    · rw [h] at d8
      rw [hu2] at c8
      rw [c8, d8] at m8
      norm_num at m8
  obtain ⟨u', hu'⟩ : ∃ u', u = 2 * u' := ⟨u / 2, by omega⟩
  obtain ⟨v', hv'⟩ : ∃ v', v = 2 * v' := ⟨v / 2, by omega⟩
  have hsq : (5 ^ u' * 7 ^ v') ^ 2 = 2 ^ A * 3 ^ B + 1 := by
    rw [he, hu', hv']; ring
  have h35 : 35 ≤ 5 ^ u' * 7 ^ v' := by
    have a1 : 5 ≤ 5 ^ u' := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 5) (show 1 ≤ u' by omega)
    have a2 : 7 ≤ 7 ^ v' := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 7) (show 1 ≤ v' by omega)
    calc 35 = 5 * 7 := by norm_num
      _ ≤ 5 ^ u' * 7 ^ v' := Nat.mul_le_mul a1 a2
  rcases j_nosq (by omega) hB hsq with h | h | h <;> omega

/-- S-unit, minus side: 5 and 7 cannot both divide 2^A*3^B - 1 (A ≥ 3, B ≥ 1) when ω = 2
(mod 3 forces the exponent of 5 odd, and then the residue mod 8 is 5 or 3, never 7). -/
theorem j_sunit_minus {A B : ℕ} (hA : 3 ≤ A) (hB : 1 ≤ B) (h5 : 5 ∣ 2 ^ A * 3 ^ B - 1)
    (h7 : 7 ∣ 2 ^ A * 3 ^ B - 1) (hω : (2 ^ A * 3 ^ B - 1).primeFactors.card = 2) : False := by
  have h8 : 8 ∣ 2 ^ A * 3 ^ B :=
    dvd_mul_of_dvd_left (by rw [show (8:ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 hA) _
  have h3 : 3 ∣ 2 ^ A * 3 ^ B := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have hpos : 0 < 2 ^ A * 3 ^ B := by positivity
  obtain ⟨u, v, hu, hv, he⟩ := j_five_seven (by omega) h5 h7 hω
  clear hω h5 h7
  have m3 : 5 ^ u * 7 ^ v % 3 = 2 := by omega
  have m8 : 5 ^ u * 7 ^ v % 8 = 7 := by omega
  have c3 := j_pmod (a := 5) (M := 3) (d := 2) (by decide) u
  have c8 := j_pmod (a := 5) (M := 8) (d := 2) (by decide) u
  have d8 := j_pmod (a := 7) (M := 8) (d := 2) (by decide) v
  have d3 : 7 ^ v % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [Nat.mul_mod] at m3 m8
  have hu2 : u % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one u with h | h
    · rw [h] at c3
      rw [c3, d3] at m3
      norm_num at m3
    · exact h
  rw [hu2] at c8
  rw [c8] at m8
  rcases Nat.mod_two_eq_zero_or_one v with h | h <;> rw [h] at d8 <;> rw [d8] at m8 <;> norm_num at m8

/-- Square split: for Y = 2^α*3^β (α, β ≥ 1) with ω(Y^2 - 1) = 2, a prime r dividing Y^2 - 1
is Y - 1 or Y + 1, or (Y, r) is (24, 5), (48, 7) or (288, 17). -/
theorem j_sq {α β r : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hr : r.Prime)
    (hd : r ∣ (2 ^ α * 3 ^ β) ^ 2 - 1) (hω : ((2 ^ α * 3 ^ β) ^ 2 - 1).primeFactors.card = 2) :
    2 ^ α * 3 ^ β = r + 1 ∨ 2 ^ α * 3 ^ β + 1 = r ∨ (2 ^ α * 3 ^ β = 24 ∧ r = 5) ∨
      (2 ^ α * 3 ^ β = 48 ∧ r = 7) ∨ (2 ^ α * 3 ^ β = 288 ∧ r = 17) := by
  have h2 : 2 ∣ 2 ^ α * 3 ^ β := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have h3 : 3 ∣ 2 ^ α * 3 ^ β := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have hpos : 0 < 2 ^ α * 3 ^ β := by positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, 2 ^ α * 3 ^ β = Z + 1 := ⟨2 ^ α * 3 ^ β - 1, by omega⟩
  have hZ5 : 5 ≤ Z := by omega
  have hfac : (2 ^ α * 3 ^ β) ^ 2 - 1 = Z * (Z + 2) := by
    rw [hZ]
    have e : (Z + 1) ^ 2 = Z * (Z + 2) + 1 := by ring
    omega
  have hcop : Nat.Coprime Z (Z + 2) := by
    apply Nat.coprime_of_dvd
    intro p hp h1 h2'
    have hp2 : p ∣ 2 := (Nat.dvd_add_right h1).mp h2'
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    subst this
    omega
  rw [hfac] at hω hd
  obtain ⟨pp1, pp2⟩ := R_oeis_a088983_R1_H1_R1_H2_R1.h4_split (by omega) (by omega) hcop hω
  have pZ : Z.Prime := by
    have e : Z = 2 ^ α * 3 ^ β - 1 := by omega
    rw [e] at pp1 ⊢
    exact R_oeis_a088983_R1_H1_R1_H2_R1.pp_minus hα hβ pp1
  have pZ2 : (Z + 2).Prime ∨ Z + 2 = 25 ∨ Z + 2 = 49 ∨ Z + 2 = 289 := by
    have e : Z + 2 = 2 ^ α * 3 ^ β + 1 := by omega
    rw [e] at pp2 ⊢
    exact R_oeis_a088983_R1_H1_R1_H2_R1.pp_plus hα hβ pp2
  rcases (Nat.Prime.dvd_mul hr).mp hd with hd1 | hd2
  · left
    have := (Nat.prime_dvd_prime_iff_eq hr pZ).mp hd1
    omega
  · rcases pZ2 with q | q | q | q
    · right; left
      have := (Nat.prime_dvd_prime_iff_eq hr q).mp hd2
      omega
    · right; right; left
      rw [q] at hd2
      have : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp
        (hr.dvd_of_dvd_pow (show r ∣ 5 ^ 2 by norm_num; exact hd2))
      exact ⟨by omega, this⟩
    · right; right; right; left
      rw [q] at hd2
      have : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp
        (hr.dvd_of_dvd_pow (show r ∣ 7 ^ 2 by norm_num; exact hd2))
      exact ⟨by omega, this⟩
    · right; right; right; right
      rw [q] at hd2
      have : r = 17 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp
        (hr.dvd_of_dvd_pow (show r ∣ 17 ^ 2 by norm_num; exact hd2))
      exact ⟨by omega, this⟩

/-- Cube, plus side: Y = 2^s*3^t (s, t ≥ 1), 5 ∣ Y^3 + 1 and ω(Y^3 + 1) = 2 is impossible.
Y^3 + 1 = (Y+1)(Y^2-Y+1) with coprime factors; 5 never divides Y^2 - Y + 1, so Y + 1 is a power
of 5, hence Y = 24 by PP+, and then Y^2 - Y + 1 = 553 = 7 * 79 is not a prime power. -/
theorem j_cube_plus {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (h5 : 5 ∣ (2 ^ s * 3 ^ t) ^ 3 + 1)
    (hω : ((2 ^ s * 3 ^ t) ^ 3 + 1).primeFactors.card = 2) : False := by
  have h2 : 2 ∣ 2 ^ s * 3 ^ t := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have h3 : 3 ∣ 2 ^ s * 3 ^ t := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have hpos : 0 < 2 ^ s * 3 ^ t := by positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, 2 ^ s * 3 ^ t = Z + 1 := ⟨2 ^ s * 3 ^ t - 1, by omega⟩
  have hfac : (2 ^ s * 3 ^ t) ^ 3 + 1 = (Z + 2) * (Z * (Z + 1) + 1) := by rw [hZ]; ring
  have hcop : Nat.Coprime (Z + 2) (Z * (Z + 1) + 1) := by
    apply Nat.coprime_of_dvd
    intro p hp h1 h2'
    have hsq : (Z + 2) ^ 2 = (Z * (Z + 1) + 1) + 3 * (Z + 1) := by ring
    have hp1 : p ∣ (Z * (Z + 1) + 1) + 3 * (Z + 1) := by
      rw [← hsq]; exact dvd_pow h1 (by norm_num)
    have hp3 : p ∣ 3 * (Z + 1) := (Nat.dvd_add_right h2').mp hp1
    rcases (Nat.Prime.dvd_mul hp).mp hp3 with q | q
    · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp q
      subst this
      omega
    · have : p ∣ 1 := by
        have e : Z + 2 = (Z + 1) + 1 := by ring
        rw [e] at h1
        exact (Nat.dvd_add_right q).mp h1
      exact hp.ne_one (Nat.dvd_one.mp this)
  rw [hfac] at hω h5
  have hZ5 : 5 ≤ Z := by omega
  have hZZ : 0 < Z * (Z + 1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨pp1, pp2⟩ := R_oeis_a088983_R1_H1_R1_H2_R1.h4_split (by omega)
    (by omega) hcop hω
  have hF5 : ¬ 5 ∣ Z * (Z + 1) + 1 := by
    intro hd
    have hz := Nat.mod_lt Z (show 5 > 0 by norm_num)
    have key : (Z * (Z + 1) + 1) % 5 = ((Z % 5) * ((Z % 5) + 1) + 1) % 5 := by
      simp [Nat.add_mod, Nat.mul_mod]
    interval_cases hzz : Z % 5 <;> omega
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h5 with q | q
  · have e : Z + 2 = 2 ^ s * 3 ^ t + 1 := by omega
    rw [e] at pp1 q
    rcases R_oeis_a088983_R1_H1_R1_H2_R1.pp_plus hs ht pp1 with r | r | r | r
    · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) r).mp q
      omega
    · have hZ23 : Z = 23 := by omega
      subst hZ23
      obtain ⟨j, hj⟩ := j_pow_of_dvd (by norm_num) pp2 (show 7 ∣ 23 * (23 + 1) + 1 by norm_num)
      have h79 : 79 ∣ 7 ^ j := by rw [← hj]; norm_num
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) (by norm_num)).mp
        ((show Nat.Prime 79 by norm_num).dvd_of_dvd_pow h79)
      omega
    · omega
    · omega
  · exact hF5 q

/-- Cube, minus side: Y = 2^s*3^t (s, t ≥ 1), 5 ∣ Y^3 - 1 and ω(Y^3 - 1) = 2 give Y = 6.
Y^3 - 1 = (Y-1)(Y^2+Y+1) with coprime factors; 5 never divides Y^2 + Y + 1, so Y - 1 is a power
of 5 and, by PP-, the prime 5. -/
theorem j_cube_minus {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (h5 : 5 ∣ (2 ^ s * 3 ^ t) ^ 3 - 1)
    (hω : ((2 ^ s * 3 ^ t) ^ 3 - 1).primeFactors.card = 2) : 2 ^ s * 3 ^ t = 6 := by
  have h2 : 2 ∣ 2 ^ s * 3 ^ t := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have h3 : 3 ∣ 2 ^ s * 3 ^ t := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have hpos : 0 < 2 ^ s * 3 ^ t := by positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, 2 ^ s * 3 ^ t = Z + 1 := ⟨2 ^ s * 3 ^ t - 1, by omega⟩
  have hfac : (2 ^ s * 3 ^ t) ^ 3 - 1 = Z * (Z * (Z + 3) + 3) := by
    rw [hZ]
    have e : (Z + 1) ^ 3 = Z * (Z * (Z + 3) + 3) + 1 := by ring
    omega
  have hcop : Nat.Coprime Z (Z * (Z + 3) + 3) := by
    apply Nat.coprime_of_dvd
    intro p hp h1 h2'
    have hm : p ∣ Z * (Z + 3) := dvd_mul_of_dvd_left h1 _
    have hp3 : p ∣ 3 := (Nat.dvd_add_right hm).mp h2'
    have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    subst this
    omega
  rw [hfac] at hω h5
  have hZ5 : 5 ≤ Z := by omega
  obtain ⟨pp1, -⟩ := R_oeis_a088983_R1_H1_R1_H2_R1.h4_split (by omega)
    (by omega) hcop hω
  have hG5 : ¬ 5 ∣ Z * (Z + 3) + 3 := by
    intro hd
    have hz := Nat.mod_lt Z (show 5 > 0 by norm_num)
    have key : (Z * (Z + 3) + 3) % 5 = ((Z % 5) * ((Z % 5) + 3) + 3) % 5 := by
      simp [Nat.add_mod, Nat.mul_mod]
    interval_cases hzz : Z % 5 <;> omega
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h5 with q | q
  · have e : Z = 2 ^ s * 3 ^ t - 1 := by omega
    rw [e] at pp1 q
    have pr := R_oeis_a088983_R1_H1_R1_H2_R1.pp_minus hs ht pp1
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) pr).mp q
    omega
  · exact absurd q hG5

/-- Neither 5 nor 7 divides 2^a*3^b. -/
theorem j_not5 (a b : ℕ) : ¬ 5 ∣ 2 ^ a * 3 ^ b := by
  intro h
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with q | q
  · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
      ((show Nat.Prime 5 by norm_num).dvd_of_dvd_pow q)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_three).mp
      ((show Nat.Prime 5 by norm_num).dvd_of_dvd_pow q)
    omega

theorem j_not7 (a b : ℕ) : ¬ 7 ∣ 2 ^ a * 3 ^ b := by
  intro h
  rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with q | q
  · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
      ((show Nat.Prime 7 by norm_num).dvd_of_dvd_pow q)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_three).mp
      ((show Nat.Prime 7 by norm_num).dvd_of_dvd_pow q)
    omega

/-- The centre 36N as 2^(a+2)*3^(b+2). -/
theorem j_centre (a b : ℕ) : 36 * (2 ^ a * 3 ^ b) = 2 ^ (a + 2) * 3 ^ (b + 2) := by ring

/-- The centre as a cube when 3 divides a + 2 and b + 2. -/
theorem j_cube_centre {a b s t : ℕ} (hs : a + 2 = 3 * s) (ht : b + 2 = 3 * t) :
    36 * (2 ^ a * 3 ^ b) = (2 ^ s * 3 ^ t) ^ 3 := by
  rw [j_centre, hs, ht]; ring

/-- The centre as a square when a and b are even. -/
theorem j_sq_centre (c d : ℕ) : 36 * (2 ^ (2 * c) * 3 ^ (2 * d)) = (2 ^ (c + 1) * 3 ^ (d + 1)) ^ 2 := by
  ring

/-- With 12N+1 and 18N+1 prime (N ≥ 33, 5 ∤ N), N is 1 or 4 mod 5. -/
theorem j_mod5 {N : ℕ} (h5 : ¬ 5 ∣ N) (big : 33 ≤ N) (p12 : (12 * N + 1).Prime)
    (p18 : (18 * N + 1).Prime) : N % 5 = 1 ∨ N % 5 = 4 := by
  have h : N % 5 = 1 ∨ N % 5 = 2 ∨ N % 5 = 3 ∨ N % 5 = 4 := by omega
  rcases h with h | h | h | h
  · left; exact h
  · exact (j_no_prime (r := 5) p12 (by norm_num) (by omega) (by omega)).elim
  · exact (j_no_prime (r := 5) p18 (by norm_num) (by omega) (by omega)).elim
  · right; exact h

/-- In the square family (a, b even, both ≥ 1) a prime r in {5, 7} dividing C - 1 contradicts
ω(C - 1) = 2: by `j_sq` it would be Y ± 1 or one of (24, 5), (48, 7), but Y ≥ 36 and 9 ∣ Y. -/
theorem j_sq_kill {a b r : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hea : 2 ∣ a) (heb : 2 ∣ b)
    (hr : r = 5 ∨ r = 7) (hd : r ∣ 36 * (2 ^ a * 3 ^ b) - 1)
    (hm : (36 * (2 ^ a * 3 ^ b) - 1).primeFactors.card = 2) : False := by
  obtain ⟨c, rfl⟩ := hea
  obtain ⟨d, rfl⟩ := heb
  rw [j_sq_centre] at hd hm
  have hc : 1 ≤ c := by omega
  have hd1 : 1 ≤ d := by omega
  have h4 : 4 ≤ 2 ^ (c + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have h9 : 9 ≤ 3 ^ (d + 1) := by
    have : 3 ^ 2 ≤ 3 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have h36 : 36 ≤ 2 ^ (c + 1) * 3 ^ (d + 1) := by
    calc 36 = 4 * 9 := by norm_num
      _ ≤ 2 ^ (c + 1) * 3 ^ (d + 1) := Nat.mul_le_mul h4 h9
  have h9d : 9 ∣ 2 ^ (c + 1) * 3 ^ (d + 1) :=
    dvd_mul_of_dvd_right (by rw [show (9:ℕ) = 3 ^ 2 by norm_num]; exact pow_dvd_pow 3 (by omega)) _
  have hrp : r.Prime := by rcases hr with rfl | rfl <;> norm_num
  rcases j_sq (by omega) (by omega) hrp hd hm with h | h | h | h | h <;> omega

/-- On the axis b = 0 with a even and 7 ∣ C - 1, ω(C - 1) = 2 forces a = 6 (N = 64):
C = (3*2^(a/2+1))^2 and `j_sq` with r = 7 leaves Y + 1 = 49. -/
theorem j_axis_b0_sq {a : ℕ} (ha7 : 7 ≤ a) (hev : a % 2 = 0) (h7 : 7 ∣ 36 * 2 ^ a - 1)
    (hm : (36 * 2 ^ a - 1).primeFactors.card = 2) : False := by
  obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
  have hY : 36 * 2 ^ (2 * c) = (2 ^ (c + 1) * 3 ^ 1) ^ 2 := by ring
  rw [hY] at hm h7
  have h32 : 32 ≤ 2 ^ (c + 1) := by
    have : 2 ^ 5 ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  rcases j_sq (by omega) le_rfl (by norm_num) h7 hm with q | q | q | q | q <;>
    rw [pow_one] at q <;> omega

/-- The exponent bounds on the axis b = 0: 33 ≤ 2^a and 2^a ≠ 64 give a ≥ 7. -/
theorem j_axis_b0_big {a : ℕ} (big : 33 ≤ 2 ^ a) (n64 : 2 ^ a ≠ 64) : 7 ≤ a := by
  have ha6 : 6 ≤ a := by
    by_contra h
    have : 2 ^ a ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this
    omega
  by_contra h
  have : a = 6 := by omega
  subst this
  norm_num at n64

/-- H2 on the axis b = 0 (N = 2^a, a ≥ 7): mod 5 gives a = 2 mod 4; mod 7 kills a = 2 mod 3,
mod 13 kills a = 1 mod 3 (then a = 10 mod 12 and 13 ∣ 9N+1), and a = 0 mod 3 gives 7 ∣ C - 1. -/
theorem j_axis_b0_h2 {a : ℕ} (big : 33 ≤ 2 ^ a) (n64 : 2 ^ a ≠ 64) (p9 : (9 * 2 ^ a + 1).Prime)
    (p12 : (12 * 2 ^ a + 1).Prime) (p18 : (18 * 2 ^ a + 1).Prime)
    (hm : (36 * 2 ^ a - 1).primeFactors.card = 2) : False := by
  have ha7 := j_axis_b0_big big n64
  have c5 := j_pmod (a := 2) (M := 5) (d := 4) (by decide) a
  have c7 := j_pmod (a := 2) (M := 7) (d := 3) (by decide) a
  have c13 := j_pmod (a := 2) (M := 13) (d := 12) (by decide) a
  have h42 : a % 4 = 2 := by
    have h4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases h4 with h | h | h | h
    · rw [h] at c5
      norm_num at c5
      exact (j_no_prime (r := 5) p9 (by norm_num) (by clear hm; omega) (by omega)).elim
    · rw [h] at c5
      norm_num at c5
      exact (j_no_prime (r := 5) p12 (by norm_num) (by clear hm; omega) (by omega)).elim
    · exact h
    · rw [h] at c5
      norm_num at c5
      exact (j_no_prime (r := 5) p18 (by norm_num) (by clear hm; omega) (by omega)).elim
  have h3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases h3 with h | h | h
  · rw [h] at c7
    norm_num at c7
    exact j_axis_b0_sq ha7 (by omega) (by clear hm; omega) hm
  · rw [show a % 12 = 10 by omega] at c13
    norm_num at c13
    exact j_no_prime (r := 13) p9 (by norm_num) (by clear hm; omega) (by omega)
  · rw [h] at c7
    norm_num at c7
    exact j_no_prime (r := 7) p12 (by norm_num) (by clear hm; omega) (by omega)

/-- N = 2^a*3^b is never divisible by 7, and the three primes 9N+1, 12N+1, 18N+1 leave
N = 1, 2 or 6 mod 7. -/
theorem j_mod7_h2 {N : ℕ} (h7 : ¬ 7 ∣ N) (big : 33 ≤ N) (p9 : (9 * N + 1).Prime)
    (p12 : (12 * N + 1).Prime) (p18 : (18 * N + 1).Prime) :
    N % 7 = 1 ∨ N % 7 = 2 ∨ N % 7 = 6 := by
  have h0 : N % 7 ≠ 0 := fun h => h7 (Nat.dvd_of_mod_eq_zero h)
  have h3 : N % 7 ≠ 3 := fun h => j_no_prime (r := 7) p9 (by norm_num) (by omega) (by omega)
  have h4 : N % 7 ≠ 4 := fun h => j_no_prime (r := 7) p12 (by norm_num) (by omega) (by omega)
  have h5 : N % 7 ≠ 5 := fun h => j_no_prime (r := 7) p18 (by norm_num) (by omega) (by omega)
  omega

/-- Interior of H2 with N = 1 mod 7 (7 divides 36N - 1 and 5 divides 36N + 1): the axis b = 0,
the cube family, the square family of this class and the 5*7 S-unit class are removed. -/
def H1 : Prop := ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → 33 ≤ 2^a*3^b →
    (2^a*3^b) % 5 = 4 → (2^a*3^b) % 7 = 1 →
    ¬ (3 ∣ a + 2 ∧ 3 ∣ b + 2) → ¬ (2 ∣ a ∧ 2 ∣ b) →
    (9*(2^a*3^b)+1).Prime → (12*(2^a*3^b)+1).Prime → (18*(2^a*3^b)+1).Prime →
    (36*(2^a*3^b)-1).primeFactors.card ≠ 2 ∨ (36*(2^a*3^b)+1).primeFactors.card ≠ 2

/-- Interior of H2 with N = 2 mod 7 (7 divides neither 36N - 1 nor 36N + 1; 5 divides 36N + 1),
with the axis b = 0 and the cube family removed. -/
def H2 : Prop := ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → 33 ≤ 2^a*3^b →
    (2^a*3^b) % 5 = 4 → (2^a*3^b) % 7 = 2 →
    ¬ (3 ∣ a + 2 ∧ 3 ∣ b + 2) →
    (9*(2^a*3^b)+1).Prime → (12*(2^a*3^b)+1).Prime → (18*(2^a*3^b)+1).Prime →
    (36*(2^a*3^b)-1).primeFactors.card ≠ 2 ∨ (36*(2^a*3^b)+1).primeFactors.card ≠ 2

theorem main : H1 → H2 → OMA.R_oeis_a088983_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a b ha big n64 p9 p12 p18
  by_cases hm : (36*(2^a*3^b)-1).primeFactors.card = 2
  swap
  · exact Or.inl hm
  by_cases hp : (36*(2^a*3^b)+1).primeFactors.card = 2
  swap
  · exact Or.inr hp
  exfalso
  rcases Nat.eq_zero_or_pos b with hb0 | hb
  · subst hb0
    simp only [pow_zero, mul_one] at big n64 p9 p12 p18 hm hp
    exact j_axis_b0_h2 big n64 p9 p12 p18 hm
  have h5 : (2^a*3^b) % 5 = 4 := by
    rcases j_mod5 (j_not5 a b) big p12 p18 with h | h
    · exact (j_no_prime (r := 5) p9 (by norm_num) (by omega) (by omega)).elim
    · exact h
  have h7 := j_mod7_h2 (j_not7 a b) big p9 p12 p18
  have e := j_centre a b
  have hnc : ¬ (3 ∣ a + 2 ∧ 3 ∣ b + 2) := by
    rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    have hs1 : 1 ≤ s := by omega
    have ht1 : 1 ≤ t := by omega
    have hC := j_cube_centre hs ht
    have d5 : 5 ∣ (2 ^ s * 3 ^ t) ^ 3 + 1 := by rw [← hC]; omega
    rw [hC] at hp
    exact j_cube_plus hs1 ht1 d5 hp
  rcases h7 with h7 | h7 | h7
  · have hns : ¬ (2 ∣ a ∧ 2 ∣ b) := fun ⟨ea, eb⟩ =>
      j_sq_kill ha hb ea eb (Or.inr rfl) (by omega) hm
    rcases h1 a b ha hb big h5 h7 hnc hns p9 p12 p18 with h | h
    · exact h hm
    · exact h hp
  · rcases h2 a b ha hb big h5 h7 hnc p9 p12 p18 with h | h
    · exact h hm
    · exact h hp
  · rw [e] at hp
    exact j_sunit_plus (by omega) (by omega) (by rw [← e]; omega) (by rw [← e]; omega) hp

end OMA.R_oeis_a088983_R1_H1_R1_H2_R1_H2_R1
