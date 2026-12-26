import OMAStatements.S_mo_506281

-- Problem: Are there primitive weird numbers divisible by the cube of an odd prime?
-- Upstream: formal-conjectures statements/mo-506281.lean
-- Credit: @TommyMaHaoKun
-- Proof by GPT 6.3 Astra

namespace WeirdCube

open ArithmeticFunction

/-- The sum of all positive divisors of n strictly below L. -/
def F (n L : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (· < L), d

/-- A positive excess that exceeds the sum of all divisors up to the excess
excludes a representation by a subset of the proper divisors. -/
theorem weird_of_gap {n E : ℕ} (hs : sigma 1 n = 2 * n + E)
    (hF : F n (E + 1) < E) : n.Weird := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  have hsum : (∑ i ∈ n.properDivisors, i) = n + E := by omega
  refine ⟨show n < ∑ i ∈ n.properDivisors, i by omega, ?_⟩
  rintro ⟨-, s, hs', he⟩
  let t := n.properDivisors \ s
  have htot : (∑ i ∈ t, i) = E := by
    have h : (∑ i ∈ t, i) + (∑ i ∈ s, i) = ∑ i ∈ n.properDivisors, i :=
      Finset.sum_sdiff hs'
    omega
  have ht : t ⊆ n.divisors.filter (· < E + 1) := by
    intro i hi
    have hl : i ≤ ∑ j ∈ t, j :=
      Finset.single_le_sum (f := fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hi
    exact Finset.mem_filter.mpr
      ⟨Nat.properDivisors_subset_divisors (Finset.mem_sdiff.mp hi).1, by omega⟩
  have hle : (∑ i ∈ t, i) ≤ F n (E + 1) := Finset.sum_le_sum_of_subset ht
  omega
end WeirdCube

namespace WeirdCube

open ArithmeticFunction

/-- A proper abundant divisor forces its complementary factor to divide
every divisor at least as large as the excess. -/
theorem quotient_dvd_large {n d k E a : ℕ}
    (he : n = d * k) (hk : 0 < k) (hd : d.Abundant)
    (hs : sigma 1 n = 2 * n + E) (ha : a ∣ n) (ha' : E ≤ a) : k ∣ a := by
  have hn : n ≠ 0 := he ▸ mul_ne_zero hd.pos.ne' hk.ne'
  let T := d.divisors.image (· * k)
  have ht : T ⊆ n.divisors := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hn⟩
    rw [he]
    exact Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hx).1 k
  have hsum : 2 * n < ∑ i ∈ T, i := by
    unfold T
    rw [Finset.sum_image]
    · rw [← Finset.sum_mul, he, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (Nat.abundant_iff_sum_divisors.mp hd) hk
    · exact (mul_left_injective₀ hk.ne').injOn
  by_contra h
  have hout : a ∉ T := by
    intro haT
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp haT
    exact h (Nat.dvd_mul_left k x)
  have hh : insert a T ⊆ n.divisors :=
    Finset.insert_subset (Nat.mem_divisors.mpr ⟨ha, hn⟩) ht
  have hle : (∑ i ∈ insert a T, i) ≤ ∑ i ∈ n.divisors, i :=
    Finset.sum_le_sum_of_subset hh
  rw [Finset.sum_insert hout, ← sigma_one_apply, hs] at hle
  omega

/-- Three large divisors of joint gcd one certify primitivity. -/
theorem direct {n E a b c : ℕ} (ha : a ∣ n) (hb : b ∣ n) (hc : c ∣ n)
    (ha' : E ≤ a) (hb' : E ≤ b) (hc' : E ≤ c)
    (hg : Nat.gcd a (Nat.gcd b c) = 1)
    (hs : sigma 1 n = 2 * n + E) (hF : F n (E + 1) < E) :
    n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird := by
  have hw := weird_of_gap hs hF
  refine ⟨hw, ?_⟩
  intro d hd hwd
  obtain ⟨k, hk, he⟩ := (Nat.mem_properDivisors_iff_exists hw.pos.ne').mp hd
  have hk' : 0 < k := by omega
  have hka := quotient_dvd_large he hk' hwd.1 hs ha ha'
  have hkb := quotient_dvd_large he hk' hwd.1 hs hb hb'
  have hkc := quotient_dvd_large he hk' hwd.1 hs hc hc'
  have h := Nat.dvd_gcd hka (Nat.dvd_gcd hkb hkc)
  rw [hg] at h
  have := Nat.eq_one_of_dvd_one h
  omega

end WeirdCube

namespace WeirdCube

/- The prime certificates use Lucas's criterion with a complete factorization
of each predecessor. Residues are computed by binary powering in ℕ. -/
private def binResidue (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, e =>
    let y := binResidue m a k (e / 2)
    if e % 2 = 0 then (y * y) % m else (y * y * a) % m

private theorem binResidue_spec (m a k e : ℕ) (he : e < 2 ^ k) :
    (binResidue m a k e : ZMod m) = (a : ZMod m) ^ e := by
  induction k generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    rw [he0, binResidue, Nat.cast_one, pow_zero]
  | succ k ih =>
    have h : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    rw [binResidue]
    split
    · rw [ZMod.natCast_mod, Nat.cast_mul, ih _ h, ← pow_add]
      congr 1
      omega
    · rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih _ h, ← pow_add, ← pow_succ]
      congr 1
      omega

private def prattChecks (m a k n : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ n → binResidue m a k ((m - 1) / q) % m ≠ 1

private theorem prattEnd {m a k : ℕ} : prattChecks m a k 1 :=
  fun _ h hd => False.elim (h.not_dvd_one hd)

private theorem prattStep {m a k : ℕ} (p e n : ℕ)
    (hp : p.Prime) (h : binResidue m a k ((m - 1) / p) % m ≠ 1)
    (hn : prattChecks m a k n) : prattChecks m a k (p ^ e * n) := by
  intro q hq hd
  rcases hq.dvd_mul.mp hd with hq' | hq'
  · have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq')
    exact he.symm ▸ h
  · exact hn q hq hq'

private theorem prattCert (m a k : ℕ) (hm : 1 < m) (hk : m ≤ 2 ^ k)
    (full : binResidue m a k (m - 1) = 1)
    (tests : prattChecks m a k (m - 1)) : m.Prime := by
  have he : m - 1 < 2 ^ k := by omega
  apply lucas_primality m (a : ZMod m)
  · rw [← binResidue_spec m a k _ he, full, Nat.cast_one]
  · intro q hq hd hpow
    apply tests q hq hd
    have ht := (Nat.div_le_self (m - 1) q).trans_lt he
    rw [← ZMod.val_natCast m, binResidue_spec m a k _ ht, hpow,
      ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm]

abbrev z : ℕ := 157521680413797391
abbrev p : ℕ := 1550817487524157389267302161965439
abbrev q : ℕ := 38175156819218096185821231569860842174532605217082289406447976449
abbrev r : ℕ := 582729901329043515914919636173570875626786853411869646116646802510915404676864548011936819981296832559710493212673

private theorem pratt_3 : Nat.Prime 3 := by norm_num

private theorem pratt_13 : Nat.Prime 13 := by norm_num

private theorem pratt_79 : Nat.Prime 79 := by norm_num

private theorem pratt_6163 : Nat.Prime 6163 :=
  prattCert 6163 3 13 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 3081 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 1027 pratt_3 (by decide +kernel)
    (prattStep 13 1 79 pratt_13 (by decide +kernel)
    (prattStep 79 1 1 pratt_79 (by decide +kernel)
      prattEnd))))

theorem prime_36979 : Nat.Prime 36979 :=
  prattCert 36979 3 16 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 18489 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 6163 pratt_3 (by decide +kernel)
    (prattStep 6163 1 1 pratt_6163 (by decide +kernel)
      prattEnd)))

private theorem pratt_163 : Nat.Prime 163 := by norm_num

theorem prime_41729 : Nat.Prime 41729 :=
  prattCert 41729 3 16 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 8 163 Nat.prime_two (by decide +kernel)
    (prattStep 163 1 1 pratt_163 (by decide +kernel)
      prattEnd))

private theorem pratt_17 : Nat.Prime 17 := by norm_num

private theorem pratt_733 : Nat.Prime 733 := by norm_num

theorem prime_99689 : Nat.Prime 99689 :=
  prattCert 99689 3 17 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 3 12461 Nat.prime_two (by decide +kernel)
    (prattStep 17 1 733 pratt_17 (by decide +kernel)
    (prattStep 733 1 1 pratt_733 (by decide +kernel)
      prattEnd)))

private theorem pratt_5 : Nat.Prime 5 := by norm_num

private theorem pratt_11 : Nat.Prime 11 := by norm_num

private theorem pratt_25169 : Nat.Prime 25169 :=
  prattCert 25169 3 15 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 4 1573 Nat.prime_two (by decide +kernel)
    (prattStep 11 2 13 pratt_11 (by decide +kernel)
    (prattStep 13 1 1 pratt_13 (by decide +kernel)
      prattEnd)))

private theorem pratt_109 : Nat.Prime 109 := by norm_num

private theorem pratt_701 : Nat.Prime 701 := by norm_num

private theorem pratt_56081 : Nat.Prime 56081 :=
  prattCert 56081 3 16 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 4 3505 Nat.prime_two (by decide +kernel)
    (prattStep 5 1 701 pratt_5 (by decide +kernel)
    (prattStep 701 1 1 pratt_701 (by decide +kernel)
      prattEnd)))

private theorem pratt_12225659 : Nat.Prime 12225659 :=
  prattCert 12225659 2 24 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 6112829 Nat.prime_two (by decide +kernel)
    (prattStep 109 1 56081 pratt_109 (by decide +kernel)
    (prattStep 56081 1 1 pratt_56081 (by decide +kernel)
      prattEnd)))

private theorem pratt_208618645177 : Nat.Prime 208618645177 :=
  prattCert 208618645177 10 38 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 3 26077330647 Nat.prime_two (by decide +kernel)
    (prattStep 3 3 965827061 pratt_3 (by decide +kernel)
    (prattStep 79 1 12225659 pratt_79 (by decide +kernel)
    (prattStep 12225659 1 1 pratt_12225659 (by decide +kernel)
      prattEnd))))

theorem prime_z : z.Prime :=
  prattCert 157521680413797391 15 58 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 78760840206898695 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 26253613402299565 pratt_3 (by decide +kernel)
    (prattStep 5 1 5250722680459913 pratt_5 (by decide +kernel)
    (prattStep 25169 1 208618645177 pratt_25169 (by decide +kernel)
    (prattStep 208618645177 1 1 pratt_208618645177 (by decide +kernel)
      prattEnd)))))

private theorem pratt_7 : Nat.Prime 7 := by norm_num

private theorem pratt_367 : Nat.Prime 367 := by norm_num

private theorem pratt_6607 : Nat.Prime 6607 :=
  prattCert 6607 3 13 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 3303 Nat.prime_two (by decide +kernel)
    (prattStep 3 2 367 pratt_3 (by decide +kernel)
    (prattStep 367 1 1 pratt_367 (by decide +kernel)
      prattEnd)))

private theorem pratt_31 : Nat.Prime 31 := by norm_num

private theorem pratt_317 : Nat.Prime 317 := by norm_num

private theorem pratt_432389 : Nat.Prime 432389 :=
  prattCert 432389 2 19 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 2 108097 Nat.prime_two (by decide +kernel)
    (prattStep 11 1 9827 pratt_11 (by decide +kernel)
    (prattStep 31 1 317 pratt_31 (by decide +kernel)
    (prattStep 317 1 1 pratt_317 (by decide +kernel)
      prattEnd))))

private theorem pratt_937 : Nat.Prime 937 := by norm_num

private theorem pratt_719 : Nat.Prime 719 := by norm_num

private theorem pratt_8629 : Nat.Prime 8629 :=
  prattCert 8629 6 14 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 2 2157 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 719 pratt_3 (by decide +kernel)
    (prattStep 719 1 1 pratt_719 (by decide +kernel)
      prattEnd)))

private theorem pratt_37 : Nat.Prime 37 := by norm_num

private theorem pratt_3671 : Nat.Prime 3671 :=
  prattCert 3671 13 12 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 1835 Nat.prime_two (by decide +kernel)
    (prattStep 5 1 367 pratt_5 (by decide +kernel)
    (prattStep 367 1 1 pratt_367 (by decide +kernel)
      prattEnd)))

private theorem pratt_132157 : Nat.Prime 132157 :=
  prattCert 132157 2 18 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 2 33039 Nat.prime_two (by decide +kernel)
    (prattStep 3 2 3671 pratt_3 (by decide +kernel)
    (prattStep 3671 1 1 pratt_3671 (by decide +kernel)
      prattEnd)))

private theorem pratt_528629 : Nat.Prime 528629 :=
  prattCert 528629 2 20 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 2 132157 Nat.prime_two (by decide +kernel)
    (prattStep 132157 1 1 pratt_132157 (by decide +kernel)
      prattEnd))

private theorem pratt_7400807 : Nat.Prime 7400807 :=
  prattCert 7400807 5 23 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 3700403 Nat.prime_two (by decide +kernel)
    (prattStep 7 1 528629 pratt_7 (by decide +kernel)
    (prattStep 528629 1 1 pratt_528629 (by decide +kernel)
      prattEnd)))

private theorem pratt_487964808739 : Nat.Prime 487964808739 :=
  prattCert 487964808739 2 39 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 243982404369 Nat.prime_two (by decide +kernel)
    (prattStep 3 4 3012128449 pratt_3 (by decide +kernel)
    (prattStep 11 1 273829859 pratt_11 (by decide +kernel)
    (prattStep 37 1 7400807 pratt_37 (by decide +kernel)
    (prattStep 7400807 1 1 pratt_7400807 (by decide +kernel)
      prattEnd)))))

private theorem pratt_615478888366442044933 : Nat.Prime 615478888366442044933 :=
  prattCert 615478888366442044933 5 70 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 2 153869722091610511233 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 51289907363870170411 pratt_3 (by decide +kernel)
    (prattStep 13 1 3945377489528474647 pratt_13 (by decide +kernel)
    (prattStep 937 1 4210648334608831 pratt_937 (by decide +kernel)
    (prattStep 8629 1 487964808739 pratt_8629 (by decide +kernel)
    (prattStep 487964808739 1 1 pratt_487964808739 (by decide +kernel)
      prattEnd))))))

theorem prime_p : p.Prime :=
  prattCert 1550817487524157389267302161965439 3 111 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 775408743762078694633651080982719 Nat.prime_two (by decide +kernel)
    (prattStep 3 2 86156527084675410514850120109191 pratt_3 (by decide +kernel)
    (prattStep 7 2 1758296471115824704384696328759 pratt_7 (by decide +kernel)
    (prattStep 6607 1 266126301061877509366534937 pratt_6607 (by decide +kernel)
    (prattStep 432389 1 615478888366442044933 pratt_432389 (by decide +kernel)
    (prattStep 615478888366442044933 1 1 pratt_615478888366442044933 (by decide +kernel)
      prattEnd))))))

private theorem pratt_47 : Nat.Prime 47 := by norm_num

private theorem pratt_1049 : Nat.Prime 1049 := by norm_num

private theorem pratt_443 : Nat.Prime 443 := by norm_num

private theorem pratt_2659 : Nat.Prime 2659 :=
  prattCert 2659 2 12 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 1329 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 443 pratt_3 (by decide +kernel)
    (prattStep 443 1 1 pratt_443 (by decide +kernel)
      prattEnd)))

private theorem pratt_349 : Nat.Prime 349 := by norm_num

private theorem pratt_30713 : Nat.Prime 30713 :=
  prattCert 30713 3 15 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 3 3839 Nat.prime_two (by decide +kernel)
    (prattStep 11 1 349 pratt_11 (by decide +kernel)
    (prattStep 349 1 1 pratt_349 (by decide +kernel)
      prattEnd)))

private theorem pratt_29 : Nat.Prime 29 := by norm_num

private theorem pratt_10379623 : Nat.Prime 10379623 :=
  prattCert 10379623 6 24 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 5189811 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 1729937 pratt_3 (by decide +kernel)
    (prattStep 11 2 14297 pratt_11 (by decide +kernel)
    (prattStep 17 1 841 pratt_17 (by decide +kernel)
    (prattStep 29 2 1 pratt_29 (by decide +kernel)
      prattEnd)))))

private theorem pratt_487 : Nat.Prime 487 := by norm_num

private theorem pratt_1811 : Nat.Prime 1811 := by norm_num

private theorem pratt_3623 : Nat.Prime 3623 :=
  prattCert 3623 5 12 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 1811 Nat.prime_two (by decide +kernel)
    (prattStep 1811 1 1 pratt_1811 (by decide +kernel)
      prattEnd))

private theorem pratt_3528803 : Nat.Prime 3528803 :=
  prattCert 3528803 2 22 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 1764401 Nat.prime_two (by decide +kernel)
    (prattStep 487 1 3623 pratt_487 (by decide +kernel)
    (prattStep 3623 1 1 pratt_3623 (by decide +kernel)
      prattEnd)))

private theorem pratt_191 : Nat.Prime 191 := by norm_num

private theorem pratt_649783 : Nat.Prime 649783 :=
  prattCert 649783 3 20 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 324891 Nat.prime_two (by decide +kernel)
    (prattStep 3 5 1337 pratt_3 (by decide +kernel)
    (prattStep 7 1 191 pratt_7 (by decide +kernel)
    (prattStep 191 1 1 pratt_191 (by decide +kernel)
      prattEnd))))

private theorem pratt_23392189 : Nat.Prime 23392189 :=
  prattCert 23392189 2 25 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 2 5848047 Nat.prime_two (by decide +kernel)
    (prattStep 3 2 649783 pratt_3 (by decide +kernel)
    (prattStep 649783 1 1 pratt_649783 (by decide +kernel)
      prattEnd)))

private theorem pratt_3571 : Nat.Prime 3571 :=
  prattCert 3571 2 12 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 1785 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 595 pratt_3 (by decide +kernel)
    (prattStep 5 1 119 pratt_5 (by decide +kernel)
    (prattStep 7 1 17 pratt_7 (by decide +kernel)
    (prattStep 17 1 1 pratt_17 (by decide +kernel)
      prattEnd)))))

private theorem pratt_1606951 : Nat.Prime 1606951 :=
  prattCert 1606951 3 21 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 803475 Nat.prime_two (by decide +kernel)
    (prattStep 3 2 89275 pratt_3 (by decide +kernel)
    (prattStep 5 2 3571 pratt_5 (by decide +kernel)
    (prattStep 3571 1 1 pratt_3571 (by decide +kernel)
      prattEnd))))

private theorem pratt_61 : Nat.Prime 61 := by norm_num

private theorem pratt_1129 : Nat.Prime 1129 := by norm_num

private theorem pratt_3821 : Nat.Prime 3821 :=
  prattCert 3821 3 12 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 2 955 Nat.prime_two (by decide +kernel)
    (prattStep 5 1 191 pratt_5 (by decide +kernel)
    (prattStep 191 1 1 pratt_191 (by decide +kernel)
      prattEnd)))

private theorem pratt_7643 : Nat.Prime 7643 :=
  prattCert 7643 2 13 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 3821 Nat.prime_two (by decide +kernel)
    (prattStep 3821 1 1 pratt_3821 (by decide +kernel)
      prattEnd))

private theorem pratt_15287 : Nat.Prime 15287 :=
  prattCert 15287 5 14 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 7643 Nat.prime_two (by decide +kernel)
    (prattStep 7643 1 1 pratt_7643 (by decide +kernel)
      prattEnd))

private theorem pratt_305741 : Nat.Prime 305741 :=
  prattCert 305741 2 19 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 2 76435 Nat.prime_two (by decide +kernel)
    (prattStep 5 1 15287 pratt_5 (by decide +kernel)
    (prattStep 15287 1 1 pratt_15287 (by decide +kernel)
      prattEnd)))

private theorem pratt_42112153859 : Nat.Prime 42112153859 :=
  prattCert 42112153859 2 36 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 21056076929 Nat.prime_two (by decide +kernel)
    (prattStep 61 1 345181589 pratt_61 (by decide +kernel)
    (prattStep 1129 1 305741 pratt_1129 (by decide +kernel)
    (prattStep 305741 1 1 pratt_305741 (by decide +kernel)
      prattEnd))))

private theorem pratt_947410348582234727 : Nat.Prime 947410348582234727 :=
  prattCert 947410348582234727 5 60 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 473705174291117363 Nat.prime_two (by decide +kernel)
    (prattStep 7 1 67672167755873909 pratt_7 (by decide +kernel)
    (prattStep 1606951 1 42112153859 pratt_1606951 (by decide +kernel)
    (prattStep 42112153859 1 1 pratt_42112153859 (by decide +kernel)
      prattEnd))))

private theorem pratt_90399914904590701054414882952068993922759264567 : Nat.Prime 90399914904590701054414882952068993922759264567 :=
  prattCert 90399914904590701054414882952068993922759264567 5 156 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 45199957452295350527207441476034496961379632283 Nat.prime_two (by decide +kernel)
    (prattStep 7 2 922448111271333684228723295429275448191421067 pratt_7 (by decide +kernel)
    (prattStep 37 1 24931030034360369844019548525115552653822191 pratt_37 (by decide +kernel)
    (prattStep 30713 1 811741934502014451340460017748691194407 pratt_30713 (by decide +kernel)
    (prattStep 10379623 1 78205338912792348174925044748609 pratt_10379623 (by decide +kernel)
    (prattStep 3528803 1 22162001934591516776347403 pratt_3528803 (by decide +kernel)
    (prattStep 23392189 1 947410348582234727 pratt_23392189 (by decide +kernel)
    (prattStep 947410348582234727 1 1 pratt_947410348582234727 (by decide +kernel)
      prattEnd))))))))

theorem prime_q : q.Prime :=
  prattCert 38175156819218096185821231569860842174532605217082289406447976449 17 215 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 30 35553385335223838860002562003080586134020802767092631577 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 11851128445074612953334187334360195378006934255697543859 pratt_3 (by decide +kernel)
    (prattStep 47 1 252151669044140701134769943284259476127807111823351997 pratt_47 (by decide +kernel)
    (prattStep 1049 1 240373373731306674103689173769551454840616884483653 pratt_1049 (by decide +kernel)
    (prattStep 2659 1 90399914904590701054414882952068993922759264567 pratt_2659 (by decide +kernel)
    (prattStep 90399914904590701054414882952068993922759264567 1 1 pratt_90399914904590701054414882952068993922759264567 (by decide +kernel)
      prattEnd))))))

private theorem pratt_1451 : Nat.Prime 1451 := by norm_num

private theorem pratt_269887 : Nat.Prime 269887 :=
  prattCert 269887 3 19 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 134943 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 44981 pratt_3 (by decide +kernel)
    (prattStep 31 1 1451 pratt_31 (by decide +kernel)
    (prattStep 1451 1 1 pratt_1451 (by decide +kernel)
      prattEnd))))

private theorem pratt_2267 : Nat.Prime 2267 := by norm_num

private theorem pratt_197 : Nat.Prime 197 := by norm_num

private theorem pratt_192667 : Nat.Prime 192667 :=
  prattCert 192667 2 18 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 96333 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 32111 pratt_3 (by decide +kernel)
    (prattStep 163 1 197 pratt_163 (by decide +kernel)
    (prattStep 197 1 1 pratt_197 (by decide +kernel)
      prattEnd))))

private theorem pratt_13103282671 : Nat.Prime 13103282671 :=
  prattCert 13103282671 3 34 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 6551641335 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 2183880445 pratt_3 (by decide +kernel)
    (prattStep 5 1 436776089 pratt_5 (by decide +kernel)
    (prattStep 2267 1 192667 pratt_2267 (by decide +kernel)
    (prattStep 192667 1 1 pratt_192667 (by decide +kernel)
      prattEnd)))))

private theorem pratt_53 : Nat.Prime 53 := by norm_num

private theorem pratt_113 : Nat.Prime 113 := by norm_num

private theorem pratt_13109 : Nat.Prime 13109 :=
  prattCert 13109 2 14 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 2 3277 Nat.prime_two (by decide +kernel)
    (prattStep 29 1 113 pratt_29 (by decide +kernel)
    (prattStep 113 1 1 pratt_113 (by decide +kernel)
      prattEnd)))

private theorem pratt_19 : Nat.Prime 19 := by norm_num

private theorem pratt_389 : Nat.Prime 389 := by norm_num

private theorem pratt_289417 : Nat.Prime 289417 :=
  prattCert 289417 10 19 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 3 36177 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 12059 pratt_3 (by decide +kernel)
    (prattStep 31 1 389 pratt_31 (by decide +kernel)
    (prattStep 389 1 1 pratt_389 (by decide +kernel)
      prattEnd))))

private theorem pratt_1157669 : Nat.Prime 1157669 :=
  prattCert 1157669 2 21 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 2 289417 Nat.prime_two (by decide +kernel)
    (prattStep 289417 1 1 pratt_289417 (by decide +kernel)
      prattEnd))

private theorem pratt_340354687 : Nat.Prime 340354687 :=
  prattCert 340354687 3 29 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 170177343 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 56725781 pratt_3 (by decide +kernel)
    (prattStep 7 2 1157669 pratt_7 (by decide +kernel)
    (prattStep 1157669 1 1 pratt_1157669 (by decide +kernel)
      prattEnd))))

private theorem pratt_142268259167 : Nat.Prime 142268259167 :=
  prattCert 142268259167 5 38 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 71134129583 Nat.prime_two (by decide +kernel)
    (prattStep 11 1 6466739053 pratt_11 (by decide +kernel)
    (prattStep 19 1 340354687 pratt_19 (by decide +kernel)
    (prattStep 340354687 1 1 pratt_340354687 (by decide +kernel)
      prattEnd))))

private theorem pratt_23 : Nat.Prime 23 := by norm_num

private theorem pratt_15733 : Nat.Prime 15733 :=
  prattCert 15733 6 14 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 2 3933 Nat.prime_two (by decide +kernel)
    (prattStep 3 2 437 pratt_3 (by decide +kernel)
    (prattStep 19 1 23 pratt_19 (by decide +kernel)
    (prattStep 23 1 1 pratt_23 (by decide +kernel)
      prattEnd))))

private theorem pratt_94399 : Nat.Prime 94399 :=
  prattCert 94399 3 17 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 47199 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 15733 pratt_3 (by decide +kernel)
    (prattStep 15733 1 1 pratt_15733 (by decide +kernel)
      prattEnd)))

private theorem pratt_59 : Nat.Prime 59 := by norm_num

private theorem pratt_97 : Nat.Prime 97 := by norm_num

private theorem pratt_10477 : Nat.Prime 10477 :=
  prattCert 10477 2 14 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 2 2619 Nat.prime_two (by decide +kernel)
    (prattStep 3 3 97 pratt_3 (by decide +kernel)
    (prattStep 97 1 1 pratt_97 (by decide +kernel)
      prattEnd)))

private theorem pratt_100139167 : Nat.Prime 100139167 :=
  prattCert 100139167 3 27 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 50069583 Nat.prime_two (by decide +kernel)
    (prattStep 3 4 618143 pratt_3 (by decide +kernel)
    (prattStep 59 1 10477 pratt_59 (by decide +kernel)
    (prattStep 10477 1 1 pratt_10477 (by decide +kernel)
      prattEnd))))

private theorem pratt_1409 : Nat.Prime 1409 := by norm_num

private theorem pratt_662231 : Nat.Prime 662231 :=
  prattCert 662231 11 20 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 331115 Nat.prime_two (by decide +kernel)
    (prattStep 5 1 66223 pratt_5 (by decide +kernel)
    (prattStep 47 1 1409 pratt_47 (by decide +kernel)
    (prattStep 1409 1 1 pratt_1409 (by decide +kernel)
      prattEnd))))

private theorem pratt_311248571 : Nat.Prime 311248571 :=
  prattCert 311248571 2 29 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 155624285 Nat.prime_two (by decide +kernel)
    (prattStep 5 1 31124857 pratt_5 (by decide +kernel)
    (prattStep 47 1 662231 pratt_47 (by decide +kernel)
    (prattStep 662231 1 1 pratt_662231 (by decide +kernel)
      prattEnd))))

private theorem pratt_211 : Nat.Prime 211 := by norm_num

private theorem pratt_383 : Nat.Prime 383 := by norm_num

private theorem pratt_33791 : Nat.Prime 33791 :=
  prattCert 33791 7 16 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 16895 Nat.prime_two (by decide +kernel)
    (prattStep 5 1 3379 pratt_5 (by decide +kernel)
    (prattStep 31 1 109 pratt_31 (by decide +kernel)
    (prattStep 109 1 1 pratt_109 (by decide +kernel)
      prattEnd))))

private theorem pratt_7299261493 : Nat.Prime 7299261493 :=
  prattCert 7299261493 5 33 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 2 1824815373 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 608271791 pratt_3 (by decide +kernel)
    (prattStep 47 1 12941953 pratt_47 (by decide +kernel)
    (prattStep 383 1 33791 pratt_383 (by decide +kernel)
    (prattStep 33791 1 1 pratt_33791 (by decide +kernel)
      prattEnd)))))

private theorem pratt_709 : Nat.Prime 709 := by norm_num

private theorem pratt_130457 : Nat.Prime 130457 :=
  prattCert 130457 3 17 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 3 16307 Nat.prime_two (by decide +kernel)
    (prattStep 23 1 709 pratt_23 (by decide +kernel)
    (prattStep 709 1 1 pratt_709 (by decide +kernel)
      prattEnd)))

private theorem pratt_157 : Nat.Prime 157 := by norm_num

private theorem pratt_67 : Nat.Prime 67 := by norm_num

private theorem pratt_75979 : Nat.Prime 75979 :=
  prattCert 75979 2 17 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 37989 Nat.prime_two (by decide +kernel)
    (prattStep 3 4 469 pratt_3 (by decide +kernel)
    (prattStep 7 1 67 pratt_7 (by decide +kernel)
    (prattStep 67 1 1 pratt_67 (by decide +kernel)
      prattEnd))))

private theorem pratt_613 : Nat.Prime 613 := by norm_num

private theorem pratt_13487 : Nat.Prime 13487 :=
  prattCert 13487 5 14 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 6743 Nat.prime_two (by decide +kernel)
    (prattStep 11 1 613 pratt_11 (by decide +kernel)
    (prattStep 613 1 1 pratt_613 (by decide +kernel)
      prattEnd)))

private theorem pratt_1294753 : Nat.Prime 1294753 :=
  prattCert 1294753 7 21 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 5 40461 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 13487 pratt_3 (by decide +kernel)
    (prattStep 13487 1 1 pratt_13487 (by decide +kernel)
      prattEnd)))

private theorem pratt_15537037 : Nat.Prime 15537037 :=
  prattCert 15537037 2 24 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 2 3884259 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 1294753 pratt_3 (by decide +kernel)
    (prattStep 1294753 1 1 pratt_1294753 (by decide +kernel)
      prattEnd)))

private theorem pratt_2224040398476133 : Nat.Prime 2224040398476133 :=
  prattCert 2224040398476133 5 51 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 2 556010099619033 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 185336699873011 pratt_3 (by decide +kernel)
    (prattStep 157 1 1180488534223 pratt_157 (by decide +kernel)
    (prattStep 75979 1 15537037 pratt_75979 (by decide +kernel)
    (prattStep 15537037 1 1 pratt_15537037 (by decide +kernel)
      prattEnd)))))

private theorem pratt_369060163871809122897433 : Nat.Prime 369060163871809122897433 :=
  prattCert 369060163871809122897433 10 79 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 3 46132520483976140362179 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 15377506827992046787393 pratt_3 (by decide +kernel)
    (prattStep 53 1 290141638264000882781 pratt_53 (by decide +kernel)
    (prattStep 130457 1 2224040398476133 pratt_130457 (by decide +kernel)
    (prattStep 2224040398476133 1 1 pratt_2224040398476133 (by decide +kernel)
      prattEnd)))))

private theorem pratt_278518872193898319044582161942413819911 : Nat.Prime 278518872193898319044582161942413819911 :=
  prattCert 278518872193898319044582161942413819911 7 128 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 139259436096949159522291080971206909955 Nat.prime_two (by decide +kernel)
    (prattStep 5 1 27851887219389831904458216194241381991 pratt_5 (by decide +kernel)
    (prattStep 7 2 568405861620200651111392167229415959 pratt_7 (by decide +kernel)
    (prattStep 211 1 2693866642749766119011337285447469 pratt_211 (by decide +kernel)
    (prattStep 7299261493 1 369060163871809122897433 pratt_7299261493 (by decide +kernel)
    (prattStep 369060163871809122897433 1 1 pratt_369060163871809122897433 (by decide +kernel)
      prattEnd))))))

private theorem pratt_298287288199986548588577415211762939905172056915999802623568573 : Nat.Prime 298287288199986548588577415211762939905172056915999802623568573 :=
  prattCert 298287288199986548588577415211762939905172056915999802623568573 2 208 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 2 74571822049996637147144353802940734976293014228999950655892143 Nat.prime_two (by decide +kernel)
    (prattStep 7 1 10653117435713805306734907686134390710899002032714278665127449 pratt_7 (by decide +kernel)
    (prattStep 13 1 819470571977985023594992898933414670069154002516482974240573 pratt_13 (by decide +kernel)
    (prattStep 94399 1 8680924289219006807222458913054319114282503019274388227 pratt_94399 (by decide +kernel)
    (prattStep 100139167 1 86688600966882486721928283196666885737950097181 pratt_100139167 (by decide +kernel)
    (prattStep 311248571 1 278518872193898319044582161942413819911 pratt_311248571 (by decide +kernel)
    (prattStep 278518872193898319044582161942413819911 1 1 pratt_278518872193898319044582161942413819911 (by decide +kernel)
      prattEnd)))))))

private theorem pratt_59970703703025701561010902638338034589204603914856866394900759409865035384942548839 : Nat.Prime 59970703703025701561010902638338034589204603914856866394900759409865035384942548839 :=
  prattCert 59970703703025701561010902638338034589204603914856866394900759409865035384942548839 3 275 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 1 29985351851512850780505451319169017294602301957428433197450379704932517692471274419 Nat.prime_two (by decide +kernel)
    (prattStep 3 2 3331705761279205642278383479907668588289144661936492577494486633881390854719030491 pratt_3 (by decide +kernel)
    (prattStep 53 1 62862372854324634759969499620899407326210276640311180707443144035497940655076047 pratt_53 (by decide +kernel)
    (prattStep 113 1 556304184551545440353712386025658471913365280002753811570293310048654342080319 pratt_113 (by decide +kernel)
    (prattStep 13109 1 42436813223857307220513569763190058121394864597051934668570700285960358691 pratt_13109 (by decide +kernel)
    (prattStep 142268259167 1 298287288199986548588577415211762939905172056915999802623568573 pratt_142268259167 (by decide +kernel)
    (prattStep 298287288199986548588577415211762939905172056915999802623568573 1 1 pratt_298287288199986548588577415211762939905172056915999802623568573 (by decide +kernel)
      prattEnd)))))))

theorem prime_r : r.Prime :=
  prattCert 582729901329043515914919636173570875626786853411869646116646802510915404676864548011936819981296832559710493212673 15 378 (by decide) (by decide +kernel) (by decide +kernel)
    (prattStep 2 40 529989757823426330937690760195956386839304153374423227539088477452346891984111196517857770214774820997 Nat.prime_two (by decide +kernel)
    (prattStep 3 1 176663252607808776979230253398652128946434717791474409179696159150782297328037065505952590071591606999 pratt_3 (by decide +kernel)
    (prattStep 7 2 3605372502200179122025107212217390386661933016152538962850942023485353006694633989917399797379420551 pratt_7 (by decide +kernel)
    (prattStep 17 1 212080735423539948354418071306905316862466648008972880167702471969726647452625528818670576316436503 pratt_17 (by decide +kernel)
    (prattStep 269887 1 785813082599532205532011809783002948872923290150962736877665363540024704608319514532639868969 pratt_269887 (by decide +kernel)
    (prattStep 13103282671 1 59970703703025701561010902638338034589204603914856866394900759409865035384942548839 pratt_13103282671 (by decide +kernel)
    (prattStep 59970703703025701561010902638338034589204603914856866394900759409865035384942548839 1 1 pratt_59970703703025701561010902638338034589204603914856866394900759409865035384942548839 (by decide +kernel)
      prattEnd)))))))

end WeirdCube
open Finset ArithmeticFunction
namespace WeirdCube

theorem Fle {n u : ℕ} : F n u ≤ sigma 1 n := by
  rw [F, sigma_one_apply]
  exact Finset.sum_le_sum_of_subset (filter_subset _ _)

theorem Fsmall {n u t : ℕ} (ht : t.Prime) (hu : u ≤ t) :
    F (n * t) u ≤ F n u := by
  apply Finset.sum_le_sum_of_subset
  intro d hd
  obtain ⟨hd, hdu⟩ := mem_filter.mp hd
  have hdpos := Nat.pos_of_mem_divisors hd
  obtain ⟨hdm, hn⟩ := Nat.mem_divisors.mp hd
  have htd : ¬ t ∣ d := fun h => (not_le_of_gt (lt_of_lt_of_le hdu hu)) (Nat.le_of_dvd hdpos h)
  have hc := (ht.coprime_iff_not_dvd.mpr htd).symm
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨hc.dvd_of_dvd_mul_right hdm, Nat.ne_zero_of_mul_ne_zero_left hn⟩, hdu⟩

theorem Fstep {n u t a b : ℕ} (ht : t.Prime) (ha : u ≤ a) (hb : u ≤ t*b) :
    F (n * t) u ≤ F n a + t * F n b := by
  let A := n.divisors.filter (· < a)
  let C := n.divisors.filter (· < b)
  let B := C.image (t * ·)
  have hsub : ((n*t).divisors.filter (· < u)) ⊆ A ∪ B := by
    intro d hd
    obtain ⟨hd, hdu⟩ := mem_filter.mp hd
    obtain ⟨hdm, hn⟩ := Nat.mem_divisors.mp hd
    have hn0 : n ≠ 0 := Nat.ne_zero_of_mul_ne_zero_left hn
    by_cases htd : t ∣ d
    · obtain ⟨e, rfl⟩ := htd
      have he : e ∣ n := by
        rw [mul_comm n t] at hdm
        exact Nat.dvd_of_mul_dvd_mul_left ht.pos hdm
      have heb : e < b := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hdu hb)
      exact mem_union_right _ (mem_image.mpr
        ⟨e, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he, hn0⟩, heb⟩, rfl⟩)
    · have hc := (ht.coprime_iff_not_dvd.mpr htd).symm
      exact mem_union_left _ (mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_right hdm, hn0⟩, lt_of_lt_of_le hdu ha⟩)
  have heq : (∑ d ∈ B, d) = t * F n b := by
    change (∑ d ∈ C.image (t * ·), d) = t * ∑ e ∈ C, e
    rw [Finset.sum_image, Finset.mul_sum]
    exact fun _ _ _ _ h => Nat.mul_left_cancel ht.pos h
  calc
    _ ≤ ∑ d ∈ A ∪ B, d := Finset.sum_le_sum_of_subset hsub
    _ ≤ (∑ d ∈ A, d) + (∑ d ∈ B, d) := by
      rw [← Finset.sum_union_inter]
      exact Nat.le_add_right _ _
    _ = _ := by rw [heq]; rfl

theorem Fgrow {n t u : ℕ} (ht : t.Prime) :
    F (n*t) (u*t) ≤ sigma 1 n + t * F n u :=
  (Fstep ht le_rfl (mul_comm u t).le).trans (Nat.add_le_add Fle le_rfl)

theorem Fthin {n t u : ℕ} (ht : t.Prime) (hu : u ≤ t*t) :
    F (n * t ^ 3) u ≤ F (n*t) u := by
  apply Finset.sum_le_sum_of_subset
  intro d hd
  obtain ⟨hd, hdu⟩ := mem_filter.mp hd
  have hdpos := Nat.pos_of_mem_divisors hd
  obtain ⟨hdm, hn⟩ := Nat.mem_divisors.mp hd
  have hn0 : n ≠ 0 := Nat.ne_zero_of_mul_ne_zero_left hn
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, Nat.mul_ne_zero hn0 ht.ne_zero⟩, hdu⟩
  by_cases htd : t ∣ d
  · obtain ⟨e, rfl⟩ := htd
    have elt : e < t := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hdu hu)
    have ep : 0 < e := Nat.pos_of_mul_pos_left hdpos
    have hte : ¬ t ∣ e := fun h => (not_le_of_gt elt) (Nat.le_of_dvd ep h)
    rw [pow_succ, ← mul_assoc, mul_comm (n * _), Nat.mul_dvd_mul_iff_left ht.pos] at hdm
    have he : e ∣ n := ((ht.coprime_iff_not_dvd.mpr hte).symm.pow_right 2).dvd_of_dvd_mul_right hdm
    rw [mul_comm n t]
    exact Nat.mul_dvd_mul_left t he
  · have hc := (ht.coprime_iff_not_dvd.mpr htd).symm.pow_right 3
    exact dvd_mul_of_dvd_left (hc.dvd_of_dvd_mul_right hdm) _
end WeirdCube

namespace WeirdCube

/- The starting integer B and primes z, p are from Amato, Hasler, Melfi and Parton,
   Hexagon 2612.06524v1, §§2 and 4. The repeated factor and the two final
   cutoffs below are specific to the cube construction. -/
abbrev u : ℕ := 36979
abbrev B : ℕ := 2 ^ 13 * 36979 * 41729 * 99689
abbrev S : ℕ := 16383 * 36980 * 41730 * 99690
abbrev m : ℕ := B * z
abbrev T : ℕ := S * (1+z)
abbrev A1 : ℕ := T * (1+p)
abbrev A2 : ℕ := T * (1+p+p^2)
abbrev A3 : ℕ := T * (1+p+p^2+p^3)
abbrev N : ℕ := m * p^3 * q * r
abbrev E : ℕ := A3 * (1+q) * (1+r) - 2*N
abbrev L : ℕ := u * p^3 * q
abbrev W : ℕ := u * z * p
abbrev V1 : ℕ := A3 + q * (A2 + p * (A1 + p * (T + p * 16383)))
abbrev V2 : ℕ := T + p * (S + z * 16383)

theorem sigprime {t : ℕ} (ht : t.Prime) : sigma 1 t = 1+t := by
  simpa [Finset.sum_range_succ] using (sigma_one_apply_prime_pow (i := 1) ht)

theorem sigbase : sigma 1 (2^13) = 16383 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  norm_num [Finset.sum_range_succ]

theorem sigmul (x y : ℕ) (h : Nat.gcd x y = 1) :
    sigma 1 (x*y) = sigma 1 x * sigma 1 y :=
  isMultiplicative_sigma.map_mul_of_coprime h

theorem sigB : sigma 1 B = S := by
  unfold B
  rw [sigmul (2^13*36979*41729) 99689 (by decide +kernel),
      sigmul (2^13*36979) 41729 (by decide +kernel),
      sigmul (2^13) 36979 (by decide +kernel),
      sigbase, sigprime prime_36979, sigprime prime_41729, sigprime prime_99689]

theorem sigm : sigma 1 m = T := by
  unfold m
  rw [sigmul B z (by decide +kernel), sigB, sigprime prime_z]

theorem sig1 : sigma 1 (m*p) = A1 := by
  rw [sigmul m p (by decide +kernel), sigm, sigprime prime_p]

theorem sig2 : sigma 1 (m*p^2) = A2 := by
  rw [sigmul m (p^2) (by decide +kernel), sigm,
      sigma_one_apply_prime_pow prime_p]
  simp [Finset.sum_range_succ, A2]

theorem sig3 : sigma 1 (m*p^3) = A3 := by
  rw [sigmul m (p^3) (by decide +kernel), sigm,
      sigma_one_apply_prime_pow prime_p]
  simp [Finset.sum_range_succ, A3]

theorem sigN : sigma 1 N = 2*N + E := by
  unfold N
  rw [sigmul (m*p^3*q) r (by decide +kernel),
      sigmul (m*p^3) q (by decide +kernel),
      sig3, sigprime prime_q, sigprime prime_r]
  decide +kernel

theorem Fb : F B u ≤ 16383 :=
  (Fsmall (n := 2^13*36979*41729) (u := u) prime_99689 (by decide)).trans <|
  (Fsmall (n := 2^13*36979) (u := u) prime_41729 (by decide)).trans <|
  (Fsmall (n := 2^13) (u := u) prime_36979 (by decide)).trans <| Fle.trans sigbase.le

theorem FL : F (m*p^3*q) L ≤ V1 := by
  have h0 : F m u ≤ 16383 := (Fsmall (n := B) (u := u) prime_z (by decide)).trans Fb
  have h1 : F (m*p) (u*p) ≤ T + p*16383 :=
    (Fgrow (n := m) (u := u) prime_p).trans (Nat.add_le_add sigm.le (Nat.mul_le_mul_left p h0))
  have h2 : F (m*p^2) (u*p^2) ≤ A1 + p*(T + p*16383) := by
    rw [sq, ← mul_assoc m, ← mul_assoc u]
    exact (Fgrow (n := m*p) (u := u*p) prime_p).trans (Nat.add_le_add sig1.le (Nat.mul_le_mul_left p h1))
  have h3 : F (m*p^3) (u*p^3) ≤ A2 + p*(A1 + p*(T + p*16383)) := by
    rw [show p^3 = p^2*p by rfl, ← mul_assoc m, ← mul_assoc u]
    exact (Fgrow (n := m*p^2) (u := u*p^2) prime_p).trans (Nat.add_le_add sig2.le (Nat.mul_le_mul_left p h2))
  exact (Fgrow (n := m*p^3) (u := u*p^3) prime_q).trans (Nat.add_le_add sig3.le (Nat.mul_le_mul_left q h3))

theorem FW : F (m*p^3*q) W ≤ V2 := by
  have hb : F m (u*z) ≤ S + z*16383 :=
    (Fgrow (n := B) (u := u) prime_z).trans (Nat.add_le_add sigB.le (Nat.mul_le_mul_left z Fb))
  have hm : F (m*p) W ≤ V2 :=
    (Fgrow (n := m) (u := u*z) prime_p).trans (Nat.add_le_add sigm.le (Nat.mul_le_mul_left p hb))
  exact (Fsmall (n := m*p^3) (u := W) prime_q (by decide +kernel)).trans <|
    (Fthin (n := m) (u := W) prime_p (by decide +kernel)).trans hm

theorem FE : F N (E+1) < E := by
  have h : F N (E+1) ≤ F (m*p^3*q) L + r * F (m*p^3*q) W :=
    Fstep (n := m*p^3*q) (u := E+1) (a := L) (b := W) prime_r (by decide +kernel) (by decide +kernel)
  exact lt_of_le_of_lt (h.trans (Nat.add_le_add FL (Nat.mul_le_mul_left r FW)))
    (by decide +kernel)

end WeirdCube

namespace WeirdCube

theorem explicit_witness : N.Weird ∧ ∀ d ∈ N.properDivisors, ¬ d.Weird :=
  direct (a := N/r) (b := N/p^3) (c := p^3*r)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) sigN FE

end WeirdCube

open WeirdCube
theorem OMA.solution : type_of% @OMA.S_mo_506281.main :=
  ⟨p, N, prime_p, Nat.odd_iff.mpr (by decide +kernel), by decide +kernel,
    by decide +kernel, explicit_witness⟩
