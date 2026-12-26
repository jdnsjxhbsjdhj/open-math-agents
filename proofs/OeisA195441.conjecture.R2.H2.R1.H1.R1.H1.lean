import OMAReductions.R_OeisA195441_conjecture_R2_H2_R1_H1_R1

namespace OeisA195441ThetaBound

private inductive NatTrie where
  | leaf (v : ℕ)
  | node (l r : NatTrie)

private def NatTrie.get : NatTrie → ℕ → ℕ
  | .leaf v, _ => v
  | .node l r, i => if i % 2 == 0 then l.get (i / 2) else r.get (i / 2)

private inductive PairTrie where
  | leaf (base mask : ℕ)
  | node (l r : PairTrie)

private def PairTrie.get : PairTrie → ℕ → ℕ × ℕ
  | .leaf b m, _ => (b, m)
  | .node l r, i => if i % 2 == 0 then l.get (i / 2) else r.get (i / 2)

private def popBits (mask : ℕ) : ℕ → ℕ
  | 0 => mask % 2
  | r + 1 => popBits (mask / 2) r + mask % 2

private lemma popBits_eq_sum (mask r : ℕ) :
    popBits mask r = ∑ j ∈ Finset.range (r + 1), (mask / 2 ^ j) % 2 := by
  induction r generalizing mask with
  | zero => simp [popBits]
  | succ r ih =>
    rw [popBits, ih (mask / 2)]
    conv_rhs => rw [Finset.sum_range_succ', pow_zero, Nat.div_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.div_div_eq_div_mul, pow_succ']

private def smallP157 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

private def wheel157 : ℕ := 168453176160559499241122700418817829581226526894714178202047

private def isPrimeSmall (m : ℕ) : Bool :=
  if m ≤ 157 then smallP157.contains m
  else m % 2 != 0 && m % 3 != 0 && m % 5 != 0 && m % 7 != 0 && Nat.gcd m wheel157 == 1

private lemma smallP157_prime : smallP157.all (fun p => decide p.Prime) = true := by
  decide +kernel

private lemma smallP157_complete :
    (List.range 158).all (fun m => decide (m.Prime ↔ smallP157.contains m = true)) = true := by
  decide +kernel

private lemma smallP157_dvd_wheel :
    smallP157.all (fun p => p ≤ 7 || wheel157 % p == 0) = true := by
  decide +kernel

private lemma wheel157_coprime_gt157 :
    ∀ p : ℕ, p.Prime → p ≤ 157 → p ∣ (2 * 3 * 5 * 7 * wheel157) := by
  intro p hp hle
  have hmem : smallP157.contains p = true := by
    have h := List.all_eq_true.mp smallP157_complete p (List.mem_range.mpr (by omega))
    exact (decide_eq_true_eq.mp h).mp hp
  have hp_in : p ∈ smallP157 := by simpa [List.contains_iff_mem] using hmem
  have hd := List.all_eq_true.mp smallP157_dvd_wheel p hp_in
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  rcases hd with h7 | hw
  · have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      have := hp.two_le
      interval_cases p
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exfalso; norm_num at hp
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exfalso; norm_num at hp
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases this with rfl | rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (by decide) _
    · exact dvd_mul_of_dvd_left (by decide) _
    · exact dvd_mul_of_dvd_left (by decide) _
    · exact dvd_mul_of_dvd_left (by decide) _
  · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hw) _

private lemma wheel157_minFac_le :
    ∀ p : ℕ, p.Prime → p ∣ wheel157 → p ≤ 157 := by
  intro p hp hpd
  by_contra hgt
  have h158 : 158 ≤ p := by omega
  have hcop : Nat.Coprime p wheel157 := by
    have hprod : wheel157 = (smallP157.filter (fun q => 7 < q)).prod := by decide +kernel
    rw [hprod]
    apply Nat.coprime_list_prod_right_iff.mpr
    intro q hq
    rw [List.mem_filter] at hq
    have hqp : q.Prime := decide_eq_true_eq.mp (List.all_eq_true.mp smallP157_prime q hq.1)
    have hqle : q ≤ 157 := by
      have h : smallP157.all (fun r => decide (r ≤ 157)) = true := by decide +kernel
      exact decide_eq_true_eq.mp (List.all_eq_true.mp h q hq.1)
    exact (Nat.coprime_primes hp hqp).mpr (by omega)
  have h1 : p ∣ 1 := by
    have := Nat.dvd_gcd (dvd_refl p) hpd
    rwa [hcop.gcd_eq_one] at this
  exact hp.ne_one (Nat.eq_one_of_dvd_one h1)

private lemma isPrimeSmall_iff {m : ℕ} (hm : m ≤ 25599) :
    isPrimeSmall m = true ↔ m.Prime := by
  unfold isPrimeSmall
  split_ifs with hle
  · have h := List.all_eq_true.mp smallP157_complete m (List.mem_range.mpr (by omega))
    exact (decide_eq_true_eq.mp h).symm
  · have hm158 : 158 ≤ m := by omega
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, hg⟩
      by_contra hnp
      have hmf_p : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_le : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
      have hmf_157 : m.minFac ≤ 157 := by
        by_contra h158
        have h158' : 158 ≤ m.minFac := by omega
        have h163 : 163 ≤ m.minFac := by
          by_contra hlt
          have hle162 : m.minFac ≤ 162 := by omega
          interval_cases m.minFac <;> norm_num at hmf_p
        nlinarith
      have hdv_prod := wheel157_coprime_gt157 m.minFac hmf_p hmf_157
      have hmf_dvd : m.minFac ∣ m := Nat.minFac_dvd m
      have hne2 : m.minFac ≠ 2 := fun he => h2 (Nat.mod_eq_zero_of_dvd (he ▸ hmf_dvd))
      have hne3 : m.minFac ≠ 3 := fun he => h3 (Nat.mod_eq_zero_of_dvd (he ▸ hmf_dvd))
      have hne5 : m.minFac ≠ 5 := fun he => h5 (Nat.mod_eq_zero_of_dvd (he ▸ hmf_dvd))
      have hne7 : m.minFac ≠ 7 := fun he => h7 (Nat.mod_eq_zero_of_dvd (he ▸ hmf_dvd))
      have hcop210 : Nat.Coprime m.minFac (2 * 3 * 5 * 7) := by
        have h1 : Nat.Coprime m.minFac 2 := (Nat.coprime_primes hmf_p Nat.prime_two).mpr hne2
        have h2' : Nat.Coprime m.minFac 3 := (Nat.coprime_primes hmf_p Nat.prime_three).mpr hne3
        have h3' : Nat.Coprime m.minFac 5 := (Nat.coprime_primes hmf_p (by decide)).mpr hne5
        have h4' : Nat.Coprime m.minFac 7 := (Nat.coprime_primes hmf_p (by decide)).mpr hne7
        exact ((h1.mul_right h2').mul_right h3').mul_right h4'
      have hmf_w : m.minFac ∣ wheel157 := hcop210.dvd_of_dvd_mul_left hdv_prod
      have h1 : m.minFac ∣ 1 := by
        rw [← hg]
        exact Nat.dvd_gcd hmf_dvd hmf_w
      exact hmf_p.ne_one (Nat.eq_one_of_dvd_one h1)
    · intro hp
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro h0
        have := (hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0))
        omega
      · intro h0
        have := (hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0))
        omega
      · intro h0
        have := (hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0))
        omega
      · intro h0
        have := (hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0))
        omega
      · by_contra hne
        have hgt1 : 1 < Nat.gcd m wheel157 := by
          have hpos : 0 < Nat.gcd m wheel157 := Nat.gcd_pos_of_pos_left _ (by omega)
          omega
        have hq := Nat.minFac_prime (by omega : Nat.gcd m wheel157 ≠ 1)
        have hqd : (Nat.gcd m wheel157).minFac ∣ Nat.gcd m wheel157 := Nat.minFac_dvd _
        have hqm : (Nat.gcd m wheel157).minFac ∣ m := dvd_trans hqd (Nat.gcd_dvd_left _ _)
        have hqw : (Nat.gcd m wheel157).minFac ∣ wheel157 := dvd_trans hqd (Nat.gcd_dvd_right _ _)
        have hqle : (Nat.gcd m wheel157).minFac ≤ 157 := wheel157_minFac_le _ hq hqw
        rcases hp.eq_one_or_self_of_dvd _ hqm with h1 | h2
        · exact hq.ne_one h1
        · omega

private def smallPiTrie : PairTrie := PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 0 10412) (PairTrie.leaf 1900 0)) (PairTrie.node (PairTrie.leaf 1028 0) (PairTrie.leaf 2725 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 564 32776) (PairTrie.leaf 2312 8)) (PairTrie.node (PairTrie.leaf 1469 8194) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 309 32800) (PairTrie.leaf 2110 2178)) (PairTrie.node (PairTrie.leaf 1254 8328) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 801 128) (PairTrie.leaf 2517 40968)) (PairTrie.node (PairTrie.leaf 1681 2080) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 172 33408) (PairTrie.leaf 2002 2560)) (PairTrie.node (PairTrie.leaf 1142 2080) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 685 0) (PairTrie.leaf 2413 8192)) (PairTrie.node (PairTrie.leaf 1580 32770) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 439 2176) (PairTrie.leaf 2205 41090)) (PairTrie.node (PairTrie.leaf 1362 33280) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 916 512) (PairTrie.leaf 2618 35360)) (PairTrie.node (PairTrie.leaf 1794 8194) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 97 2560) (PairTrie.leaf 1948 160)) (PairTrie.node (PairTrie.leaf 1084 33288) (PairTrie.leaf 2769 512))) (PairTrie.node (PairTrie.node (PairTrie.leaf 623 8192) (PairTrie.leaf 2360 512)) (PairTrie.node (PairTrie.leaf 1526 512) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 375 0) (PairTrie.leaf 2154 32776)) (PairTrie.node (PairTrie.leaf 1310 2) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 857 40) (PairTrie.leaf 2571 8194)) (PairTrie.node (PairTrie.leaf 1739 8) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 242 8320) (PairTrie.leaf 2053 522)) (PairTrie.node (PairTrie.leaf 1199 34848) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 739 33408) (PairTrie.leaf 2466 34816)) (PairTrie.node (PairTrie.leaf 1633 160) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 502 512) (PairTrie.leaf 2257 2080)) (PairTrie.node (PairTrie.leaf 1409 8330) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 973 2178) (PairTrie.leaf 2676 8320)) (PairTrie.node (PairTrie.leaf 1848 33312) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 54 41090) (PairTrie.leaf 1924 2560)) (PairTrie.node (PairTrie.leaf 1057 8192) (PairTrie.leaf 2745 33280))) (PairTrie.node (PairTrie.node (PairTrie.leaf 594 2080) (PairTrie.leaf 2334 10368)) (PairTrie.node (PairTrie.leaf 1498 520) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 342 160) (PairTrie.leaf 2133 8200)) (PairTrie.node (PairTrie.leaf 1283 40) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 834 0) (PairTrie.leaf 2546 8)) (PairTrie.node (PairTrie.leaf 1709 2) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 207 2568) (PairTrie.leaf 2029 32)) (PairTrie.node (PairTrie.leaf 1173 130) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 708 2080) (PairTrie.leaf 2441 8320)) (PairTrie.node (PairTrie.leaf 1605 512) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 468 32778) (PairTrie.leaf 2231 32800)) (PairTrie.node (PairTrie.leaf 1389 128) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 941 512) (PairTrie.leaf 2647 2080)) (PairTrie.node (PairTrie.leaf 1820 8200) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 135 34) (PairTrie.leaf 1975 32896)) (PairTrie.node (PairTrie.leaf 1113 2568) (PairTrie.leaf 2795 8224))) (PairTrie.node (PairTrie.node (PairTrie.leaf 651 8320) (PairTrie.leaf 2388 0)) (PairTrie.node (PairTrie.leaf 1555 128) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 409 8) (PairTrie.leaf 2176 10368)) (PairTrie.node (PairTrie.leaf 1336 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 889 32) (PairTrie.leaf 2597 32770)) (PairTrie.node (PairTrie.leaf 1764 8) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 278 512) (PairTrie.leaf 2082 32800)) (PairTrie.node (PairTrie.leaf 1229 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 775 33280) (PairTrie.leaf 2493 2210)) (PairTrie.node (PairTrie.leaf 1659 138) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 532 10368) (PairTrie.leaf 2286 640)) (PairTrie.node (PairTrie.leaf 1440 2592) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 1002 40962) (PairTrie.leaf 2701 512)) (PairTrie.node (PairTrie.leaf 1877 10240) (PairTrie.leaf 0 0)))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 31 2568) (PairTrie.leaf 1912 128)) (PairTrie.node (PairTrie.leaf 1044 512) (PairTrie.leaf 2735 32))) (PairTrie.node (PairTrie.node (PairTrie.leaf 578 160) (PairTrie.leaf 2323 8)) (PairTrie.node (PairTrie.leaf 1482 32) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 326 8) (PairTrie.leaf 2125 0)) (PairTrie.node (PairTrie.leaf 1271 2) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 816 32800) (PairTrie.leaf 2531 8192)) (PairTrie.node (PairTrie.leaf 1696 32768) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 190 2050) (PairTrie.leaf 2016 32776)) (PairTrie.node (PairTrie.leaf 1157 32) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 697 8192) (PairTrie.leaf 2429 32768)) (PairTrie.node (PairTrie.leaf 1592 2050) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 452 520) (PairTrie.leaf 2222 8192)) (PairTrie.node (PairTrie.leaf 1374 130) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 929 10242) (PairTrie.leaf 2635 640)) (PairTrie.node (PairTrie.leaf 1808 544) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 115 8330) (PairTrie.leaf 1962 552)) (PairTrie.node (PairTrie.leaf 1100 160) (PairTrie.leaf 2781 8200))) (PairTrie.node (PairTrie.node (PairTrie.leaf 639 32768) (PairTrie.leaf 2373 2)) (PairTrie.node (PairTrie.leaf 1540 8192) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 390 2082) (PairTrie.leaf 2165 33410)) (PairTrie.node (PairTrie.leaf 1322 2568) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 873 640) (PairTrie.leaf 2585 32)) (PairTrie.node (PairTrie.leaf 1753 128) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 261 40) (PairTrie.leaf 2068 10242)) (PairTrie.node (PairTrie.leaf 1215 32778) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 757 0) (PairTrie.leaf 2482 41480)) (PairTrie.node (PairTrie.leaf 1648 34816) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 518 32896) (PairTrie.leaf 2271 2080)) (PairTrie.node (PairTrie.leaf 1426 32) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 987 33280) (PairTrie.leaf 2692 2080)) (PairTrie.node (PairTrie.leaf 1862 130) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 76 8224) (PairTrie.leaf 1938 0)) (PairTrie.node (PairTrie.leaf 1068 32) (PairTrie.leaf 2757 2176))) (PairTrie.node (PairTrie.node (PairTrie.leaf 607 8202) (PairTrie.leaf 2346 33280)) (PairTrie.node (PairTrie.leaf 1514 0) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 360 33312) (PairTrie.leaf 2146 0)) (PairTrie.node (PairTrie.leaf 1295 32904) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 843 2) (PairTrie.leaf 2557 512)) (PairTrie.node (PairTrie.leaf 1722 2056) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 222 32770) (PairTrie.leaf 2042 32768)) (PairTrie.node (PairTrie.leaf 1184 8194) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 727 32776) (PairTrie.leaf 2455 32)) (PairTrie.node (PairTrie.leaf 1619 40962) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 482 10402) (PairTrie.leaf 2243 8202)) (PairTrie.node (PairTrie.leaf 1399 512) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 958 640) (PairTrie.leaf 2663 0)) (PairTrie.node (PairTrie.leaf 1836 32) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 154 34816) (PairTrie.leaf 1986 10240)) (PairTrie.node (PairTrie.leaf 1127 32776) (PairTrie.leaf 2810 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 667 2178) (PairTrie.leaf 2397 32906)) (PairTrie.node (PairTrie.leaf 1569 8) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 424 8704) (PairTrie.leaf 2190 32)) (PairTrie.node (PairTrie.leaf 1349 8192) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 905 8) (PairTrie.leaf 2608 128)) (PairTrie.node (PairTrie.leaf 1777 514) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 293 10240) (PairTrie.leaf 2097 648)) (PairTrie.node (PairTrie.leaf 1242 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 785 8192) (PairTrie.leaf 2507 512)) (PairTrie.node (PairTrie.leaf 1671 8192) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 549 0) (PairTrie.leaf 2298 162)) (PairTrie.node (PairTrie.leaf 1455 10) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 1013 32) (PairTrie.leaf 2714 0)) (PairTrie.node (PairTrie.leaf 1889 2048) (PairTrie.leaf 0 0))))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 18 33416) (PairTrie.leaf 1906 40)) (PairTrie.node (PairTrie.leaf 1035 8320) (PairTrie.leaf 2729 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 573 0) (PairTrie.leaf 2318 160)) (PairTrie.node (PairTrie.leaf 1475 0) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 318 2) (PairTrie.leaf 2118 128)) (PairTrie.node (PairTrie.leaf 1264 512) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 807 8712) (PairTrie.leaf 2524 0)) (PairTrie.node (PairTrie.leaf 1686 2178) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 181 33320) (PairTrie.leaf 2009 2080)) (PairTrie.node (PairTrie.leaf 1148 8202) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 690 8224) (PairTrie.leaf 2420 514)) (PairTrie.node (PairTrie.leaf 1586 32) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 445 2) (PairTrie.leaf 2214 2048)) (PairTrie.node (PairTrie.leaf 1369 2) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 924 34848) (PairTrie.leaf 2627 10368)) (PairTrie.node (PairTrie.leaf 1801 32776) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 105 2050) (PairTrie.leaf 1955 8)) (PairTrie.node (PairTrie.leaf 1093 34816) (PairTrie.leaf 2775 2050))) (PairTrie.node (PairTrie.node (PairTrie.leaf 631 130) (PairTrie.leaf 2367 2088)) (PairTrie.node (PairTrie.leaf 1532 0) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 381 512) (PairTrie.leaf 2159 34)) (PairTrie.node (PairTrie.leaf 1315 32768) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 867 8192) (PairTrie.leaf 2580 8192)) (PairTrie.node (PairTrie.leaf 1746 2048) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 251 8834) (PairTrie.leaf 2062 40)) (PairTrie.node (PairTrie.leaf 1208 2048) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 750 32800) (PairTrie.leaf 2475 10240)) (PairTrie.node (PairTrie.leaf 1641 40960) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 510 2048) (PairTrie.leaf 2266 32768)) (PairTrie.node (PairTrie.leaf 1421 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 982 41472) (PairTrie.leaf 2686 544)) (PairTrie.node (PairTrie.leaf 1857 2) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 66 2048) (PairTrie.leaf 1933 0)) (PairTrie.node (PairTrie.leaf 1060 33282) (PairTrie.leaf 2751 2048))) (PairTrie.node (PairTrie.node (PairTrie.leaf 600 160) (PairTrie.leaf 2342 640)) (PairTrie.node (PairTrie.leaf 1505 2088) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 350 41480) (PairTrie.leaf 2140 32)) (PairTrie.node (PairTrie.leaf 1289 128) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 838 544) (PairTrie.leaf 2550 10272)) (PairTrie.node (PairTrie.leaf 1716 8194) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 217 0) (PairTrie.leaf 2034 514)) (PairTrie.node (PairTrie.leaf 1180 34824) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 718 522) (PairTrie.leaf 2448 32768)) (PairTrie.node (PairTrie.leaf 1611 2) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 478 32768) (PairTrie.leaf 2238 2)) (PairTrie.node (PairTrie.leaf 1393 8712) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 948 2050) (PairTrie.leaf 2654 32898)) (PairTrie.node (PairTrie.leaf 1830 8) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 145 128) (PairTrie.leaf 1983 32768)) (PairTrie.node (PairTrie.leaf 1121 32) (PairTrie.leaf 2800 32778))) (PairTrie.node (PairTrie.node (PairTrie.leaf 657 33320) (PairTrie.leaf 2391 2210)) (PairTrie.node (PairTrie.leaf 1560 130) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 417 128) (PairTrie.leaf 2184 520)) (PairTrie.node (PairTrie.leaf 1342 34816) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 896 32898) (PairTrie.leaf 2604 2560)) (PairTrie.node (PairTrie.leaf 1771 32) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 283 34848) (PairTrie.leaf 2090 10240)) (PairTrie.node (PairTrie.leaf 1233 8192) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 780 2) (PairTrie.leaf 2500 8320)) (PairTrie.node (PairTrie.leaf 1664 33312) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 539 41096) (PairTrie.leaf 2292 512)) (PairTrie.node (PairTrie.leaf 1446 10274) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 1007 2560) (PairTrie.leaf 2707 128)) (PairTrie.node (PairTrie.leaf 1882 2) (PairTrie.leaf 0 0)))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 43 162) (PairTrie.leaf 1919 0)) (PairTrie.node (PairTrie.leaf 1049 40) (PairTrie.leaf 2740 8192))) (PairTrie.node (PairTrie.node (PairTrie.leaf 588 514) (PairTrie.leaf 2328 512)) (PairTrie.node (PairTrie.leaf 1489 2176) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 333 2056) (PairTrie.leaf 2129 8192)) (PairTrie.node (PairTrie.leaf 1276 2) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 824 130) (PairTrie.leaf 2538 130)) (PairTrie.node (PairTrie.leaf 1700 33312) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 198 41090) (PairTrie.leaf 2024 512)) (PairTrie.node (PairTrie.leaf 1163 10272) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 704 2048) (PairTrie.leaf 2434 32)) (PairTrie.node (PairTrie.leaf 1600 512) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 461 128) (PairTrie.leaf 2225 8192)) (PairTrie.node (PairTrie.leaf 1381 34816) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 937 512) (PairTrie.leaf 2640 520)) (PairTrie.node (PairTrie.leaf 1814 128) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 126 32800) (PairTrie.leaf 1969 2080)) (PairTrie.node (PairTrie.leaf 1108 0) (PairTrie.leaf 2788 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 646 8194) (PairTrie.leaf 2381 648)) (PairTrie.node (PairTrie.leaf 1547 35328) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 401 32770) (PairTrie.leaf 2170 40)) (PairTrie.node (PairTrie.leaf 1329 8224) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 881 33280) (PairTrie.leaf 2592 0)) (PairTrie.node (PairTrie.leaf 1757 8192) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 269 8224) (PairTrie.leaf 2074 33408)) (PairTrie.node (PairTrie.leaf 1222 2568) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 764 32776) (PairTrie.leaf 2489 0)) (PairTrie.node (PairTrie.leaf 1654 8192) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 525 8) (PairTrie.leaf 2280 8194)) (PairTrie.node (PairTrie.leaf 1434 8202) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 993 2210) (PairTrie.leaf 2699 0)) (PairTrie.node (PairTrie.leaf 1868 552) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 86 41474) (PairTrie.leaf 1943 2048)) (PairTrie.node (PairTrie.leaf 1075 130) (PairTrie.leaf 2763 8832))) (PairTrie.node (PairTrie.node (PairTrie.leaf 615 40) (PairTrie.leaf 2353 2050)) (PairTrie.node (PairTrie.leaf 1519 136) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 367 128) (PairTrie.leaf 2149 0)) (PairTrie.node (PairTrie.leaf 1303 8) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 852 32896) (PairTrie.leaf 2563 0)) (PairTrie.node (PairTrie.leaf 1733 8192) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 233 35328) (PairTrie.leaf 2047 128)) (PairTrie.node (PairTrie.leaf 1193 40960) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 734 8226) (PairTrie.leaf 2460 512)) (PairTrie.node (PairTrie.leaf 1628 8) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 491 8832) (PairTrie.leaf 2250 33280)) (PairTrie.node (PairTrie.leaf 1405 160) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 967 32) (PairTrie.leaf 2668 130)) (PairTrie.node (PairTrie.leaf 1844 33282) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 162 2176) (PairTrie.leaf 1994 32896)) (PairTrie.node (PairTrie.leaf 1134 544) (PairTrie.leaf 2811 34))) (PairTrie.node (PairTrie.node (PairTrie.leaf 676 8) (PairTrie.leaf 2406 0)) (PairTrie.node (PairTrie.leaf 1574 2050) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 431 34824) (PairTrie.leaf 2196 2048)) (PairTrie.node (PairTrie.leaf 1356 8192) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 910 32) (PairTrie.leaf 2612 512)) (PairTrie.node (PairTrie.leaf 1786 2056) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 299 41480) (PairTrie.leaf 2104 2056)) (PairTrie.node (PairTrie.leaf 1249 34) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 793 2560) (PairTrie.leaf 2512 32)) (PairTrie.node (PairTrie.leaf 1675 512) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 557 0) (PairTrie.leaf 2307 32768)) (PairTrie.node (PairTrie.leaf 1460 32776) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 1022 0) (PairTrie.leaf 2719 32800)) (PairTrie.node (PairTrie.leaf 1893 8192) (PairTrie.leaf 0 0)))))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 11 35360) (PairTrie.leaf 1901 2082)) (PairTrie.node (PairTrie.leaf 1031 8832) (PairTrie.leaf 2726 32776))) (PairTrie.node (PairTrie.node (PairTrie.leaf 567 2082) (PairTrie.leaf 2315 512)) (PairTrie.node (PairTrie.leaf 1471 520) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 312 650) (PairTrie.leaf 2116 0)) (PairTrie.node (PairTrie.leaf 1260 2) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 804 0) (PairTrie.leaf 2521 10368)) (PairTrie.node (PairTrie.leaf 1683 2) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 177 8352) (PairTrie.leaf 2005 520)) (PairTrie.node (PairTrie.leaf 1146 512) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 686 32770) (PairTrie.leaf 2417 0)) (PairTrie.node (PairTrie.leaf 1585 0) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 442 32800) (PairTrie.leaf 2211 8194)) (PairTrie.node (PairTrie.leaf 1365 32776) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 919 10368) (PairTrie.leaf 2623 33280)) (PairTrie.node (PairTrie.leaf 1799 512) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 100 8200) (PairTrie.leaf 1952 33288)) (PairTrie.node (PairTrie.leaf 1088 2082) (PairTrie.leaf 2772 130))) (PairTrie.node (PairTrie.node (PairTrie.leaf 626 2568) (PairTrie.leaf 2366 128)) (PairTrie.node (PairTrie.leaf 1530 512) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 377 2) (PairTrie.leaf 2157 8)) (PairTrie.node (PairTrie.leaf 1313 32800) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 861 40970) (PairTrie.leaf 2577 33280)) (PairTrie.node (PairTrie.leaf 1743 2176) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 247 34824) (PairTrie.leaf 2057 160)) (PairTrie.node (PairTrie.leaf 1203 640) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 746 32) (PairTrie.leaf 2470 32776)) (PairTrie.node (PairTrie.leaf 1636 8) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 505 32898) (PairTrie.leaf 2262 2048)) (PairTrie.node (PairTrie.leaf 1415 8224) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 978 34848) (PairTrie.leaf 2680 10370)) (PairTrie.node (PairTrie.leaf 1853 33288) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 61 32) (PairTrie.leaf 1928 2)) (PairTrie.node (PairTrie.leaf 1059 0) (PairTrie.leaf 2749 8192))) (PairTrie.node (PairTrie.node (PairTrie.leaf 597 8320) (PairTrie.leaf 2339 40)) (PairTrie.node (PairTrie.leaf 1501 8322) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 345 34856) (PairTrie.leaf 2137 2048)) (PairTrie.node (PairTrie.leaf 1286 10) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 836 0) (PairTrie.leaf 2549 2)) (PairTrie.node (PairTrie.leaf 1711 33320) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 214 33408) (PairTrie.leaf 2032 2048)) (PairTrie.node (PairTrie.leaf 1177 128) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 713 2592) (PairTrie.leaf 2444 2176)) (PairTrie.node (PairTrie.leaf 1608 8192) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 473 10242) (PairTrie.leaf 2234 33408)) (PairTrie.node (PairTrie.leaf 1392 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 943 10) (PairTrie.leaf 2652 0)) (PairTrie.node (PairTrie.leaf 1825 8194) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 139 2560) (PairTrie.leaf 1978 160)) (PairTrie.node (PairTrie.leaf 1116 33408) (PairTrie.leaf 2799 32768))) (PairTrie.node (PairTrie.node (PairTrie.leaf 654 8320) (PairTrie.leaf 2390 8)) (PairTrie.node (PairTrie.leaf 1556 34848) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 413 8712) (PairTrie.leaf 2181 32)) (PairTrie.node (PairTrie.leaf 1337 128) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 890 32808) (PairTrie.leaf 2601 2080)) (PairTrie.node (PairTrie.leaf 1767 8202) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 281 128) (PairTrie.leaf 2085 33288)) (PairTrie.node (PairTrie.leaf 1231 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 777 136) (PairTrie.leaf 2499 8)) (PairTrie.node (PairTrie.leaf 1663 0) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 536 544) (PairTrie.leaf 2289 8224)) (PairTrie.node (PairTrie.leaf 1444 640) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 1006 0) (PairTrie.leaf 2703 128)) (PairTrie.node (PairTrie.leaf 1879 0) (PairTrie.leaf 0 0)))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 37 8328) (PairTrie.leaf 1914 520)) (PairTrie.node (PairTrie.leaf 1045 2050) (PairTrie.leaf 2737 8192))) (PairTrie.node (PairTrie.node (PairTrie.leaf 583 32808) (PairTrie.leaf 2326 2)) (PairTrie.node (PairTrie.leaf 1485 520) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 329 8224) (PairTrie.leaf 2127 2)) (PairTrie.node (PairTrie.leaf 1274 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 820 8320) (PairTrie.leaf 2533 2568)) (PairTrie.node (PairTrie.leaf 1698 128) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 194 520) (PairTrie.leaf 2018 10274)) (PairTrie.node (PairTrie.leaf 1159 32770) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 700 2) (PairTrie.leaf 2432 512)) (PairTrie.node (PairTrie.leaf 1597 32800) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 457 0) (PairTrie.leaf 2225 0)) (PairTrie.node (PairTrie.leaf 1378 8192) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 933 40) (PairTrie.leaf 2637 128)) (PairTrie.node (PairTrie.leaf 1811 128) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 121 2082) (PairTrie.leaf 1968 0)) (PairTrie.node (PairTrie.leaf 1105 8) (PairTrie.leaf 2786 8224))) (PairTrie.node (PairTrie.node (PairTrie.leaf 641 32768) (PairTrie.leaf 2377 2080)) (PairTrie.node (PairTrie.leaf 1543 8320) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 397 2560) (PairTrie.leaf 2169 0)) (PairTrie.node (PairTrie.leaf 1327 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 876 10368) (PairTrie.leaf 2588 522)) (PairTrie.node (PairTrie.leaf 1754 544) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 264 8202) (PairTrie.leaf 2072 512)) (PairTrie.node (PairTrie.leaf 1220 8192) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 760 33280) (PairTrie.leaf 2487 8192)) (PairTrie.node (PairTrie.leaf 1650 40960) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 522 0) (PairTrie.leaf 2276 32770)) (PairTrie.node (PairTrie.leaf 1430 40) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 990 8194) (PairTrie.leaf 2695 32800)) (PairTrie.node (PairTrie.leaf 1864 2) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 80 32808) (PairTrie.leaf 1939 2048)) (PairTrie.node (PairTrie.leaf 1071 32770) (PairTrie.leaf 2762 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 611 2210) (PairTrie.leaf 2349 138)) (PairTrie.node (PairTrie.leaf 1517 512) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 364 8712) (PairTrie.leaf 2147 2048)) (PairTrie.node (PairTrie.leaf 1299 2178) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 847 2568) (PairTrie.leaf 2560 0)) (PairTrie.node (PairTrie.leaf 1727 32898) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 228 10368) (PairTrie.leaf 2043 40968)) (PairTrie.node (PairTrie.leaf 1190 2048) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 732 0) (PairTrie.leaf 2457 512)) (PairTrie.node (PairTrie.leaf 1624 2) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 487 2056) (PairTrie.leaf 2248 0)) (PairTrie.node (PairTrie.leaf 1401 514) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 963 160) (PairTrie.leaf 2664 8712)) (PairTrie.node (PairTrie.leaf 1840 34816) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 157 8706) (PairTrie.leaf 1989 33312)) (PairTrie.node (PairTrie.leaf 1130 8320) (PairTrie.leaf 2810 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 674 32768) (PairTrie.leaf 2404 2048)) (PairTrie.node (PairTrie.leaf 1570 8202) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 429 0) (PairTrie.leaf 2191 8192)) (PairTrie.node (PairTrie.leaf 1352 552) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 908 128) (PairTrie.leaf 2610 8)) (PairTrie.node (PairTrie.leaf 1781 8352) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 297 0) (PairTrie.leaf 2101 32)) (PairTrie.node (PairTrie.leaf 1245 32896) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 789 32) (PairTrie.leaf 2508 33282)) (PairTrie.node (PairTrie.leaf 1672 2568) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 550 8330) (PairTrie.leaf 2302 33312)) (PairTrie.node (PairTrie.leaf 1457 2080) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 1018 32800) (PairTrie.leaf 2716 2)) (PairTrie.node (PairTrie.leaf 1891 8192) (PairTrie.leaf 0 0))))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 24 10402) (PairTrie.leaf 1909 8322)) (PairTrie.node (PairTrie.leaf 1039 552) (PairTrie.leaf 2731 2080))) (PairTrie.node (PairTrie.node (PairTrie.leaf 574 512) (PairTrie.leaf 2321 0)) (PairTrie.node (PairTrie.leaf 1478 128) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 324 512) (PairTrie.leaf 2122 10240)) (PairTrie.node (PairTrie.leaf 1268 130) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 811 128) (PairTrie.leaf 2527 40960)) (PairTrie.node (PairTrie.leaf 1692 32800) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 187 520) (PairTrie.leaf 2014 32800)) (PairTrie.node (PairTrie.leaf 1152 2176) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 693 34816) (PairTrie.leaf 2425 10242)) (PairTrie.node (PairTrie.leaf 1589 8712) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 448 8194) (PairTrie.leaf 2217 130)) (PairTrie.node (PairTrie.leaf 1372 512) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 928 0) (PairTrie.leaf 2631 32768)) (PairTrie.node (PairTrie.leaf 1805 2080) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 111 2592) (PairTrie.leaf 1959 2)) (PairTrie.node (PairTrie.leaf 1095 136) (PairTrie.leaf 2780 32))) (PairTrie.node (PairTrie.node (PairTrie.leaf 635 0) (PairTrie.leaf 2370 8194)) (PairTrie.node (PairTrie.leaf 1534 34824) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 383 32906) (PairTrie.leaf 2163 2048)) (PairTrie.node (PairTrie.leaf 1318 10272) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 869 2560) (PairTrie.leaf 2582 128)) (PairTrie.node (PairTrie.leaf 1749 8328) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 258 32) (PairTrie.leaf 2065 0)) (PairTrie.node (PairTrie.leaf 1211 33312) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 753 41472) (PairTrie.leaf 2479 2048)) (PairTrie.node (PairTrie.leaf 1645 10242) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 514 2048) (PairTrie.leaf 2269 128)) (PairTrie.node (PairTrie.leaf 1423 32768) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 985 8192) (PairTrie.leaf 2689 512)) (PairTrie.node (PairTrie.leaf 1859 40) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 70 32898) (PairTrie.leaf 1934 2080)) (PairTrie.node (PairTrie.leaf 1066 0) (PairTrie.leaf 2755 32768))) (PairTrie.node (PairTrie.node (PairTrie.leaf 604 33288) (PairTrie.leaf 2344 0)) (PairTrie.node (PairTrie.leaf 1509 8322) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 357 2048) (PairTrie.leaf 2142 8712)) (PairTrie.node (PairTrie.leaf 1291 33312) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 842 0) (PairTrie.leaf 2555 0)) (PairTrie.node (PairTrie.leaf 1719 2048) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 220 32) (PairTrie.leaf 2038 2)) (PairTrie.node (PairTrie.leaf 1183 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 722 2208) (PairTrie.leaf 2451 32904)) (PairTrie.node (PairTrie.leaf 1613 32800) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 480 512) (PairTrie.leaf 2241 2080)) (PairTrie.node (PairTrie.leaf 1396 34) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 952 520) (PairTrie.leaf 2659 8352)) (PairTrie.node (PairTrie.leaf 1831 32768) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 150 8192) (PairTrie.leaf 1985 512)) (PairTrie.node (PairTrie.leaf 1125 2056) (PairTrie.leaf 2804 8320))) (PairTrie.node (PairTrie.node (PairTrie.leaf 663 8832) (PairTrie.leaf 2396 8)) (PairTrie.node (PairTrie.leaf 1564 2176) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 421 32800) (PairTrie.leaf 2187 8224)) (PairTrie.node (PairTrie.leaf 1345 41472) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 901 2080) (PairTrie.leaf 2606 128)) (PairTrie.node (PairTrie.leaf 1775 0) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 289 8194) (PairTrie.leaf 2094 32768)) (PairTrie.node (PairTrie.leaf 1237 10240) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 782 8) (PairTrie.leaf 2503 8194)) (PairTrie.node (PairTrie.leaf 1668 2) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 546 2176) (PairTrie.leaf 2293 8328)) (PairTrie.node (PairTrie.leaf 1452 32768) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 1010 128) (PairTrie.leaf 2710 40)) (PairTrie.node (PairTrie.leaf 1885 160) (PairTrie.leaf 0 0)))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 48 33320) (PairTrie.leaf 1921 2048)) (PairTrie.node (PairTrie.leaf 1051 41096) (PairTrie.leaf 2743 512))) (PairTrie.node (PairTrie.node (PairTrie.leaf 590 128) (PairTrie.leaf 2330 40968)) (PairTrie.node (PairTrie.leaf 1494 32800) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 337 33282) (PairTrie.leaf 2130 32800)) (PairTrie.node (PairTrie.leaf 1281 8192) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 830 2080) (PairTrie.leaf 2543 0)) (PairTrie.node (PairTrie.leaf 1706 10) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 203 2050) (PairTrie.leaf 2027 0)) (PairTrie.node (PairTrie.leaf 1170 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 706 136) (PairTrie.leaf 2437 2560)) (PairTrie.node (PairTrie.leaf 1602 2) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 462 2088) (PairTrie.leaf 2226 130)) (PairTrie.node (PairTrie.leaf 1384 33290) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 938 2) (PairTrie.leaf 2645 8192)) (PairTrie.node (PairTrie.leaf 1818 0) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 130 32904) (PairTrie.leaf 1973 8)) (PairTrie.node (PairTrie.leaf 1109 8226) (PairTrie.leaf 2792 512))) (PairTrie.node (PairTrie.node (PairTrie.leaf 650 0) (PairTrie.leaf 2385 2080)) (PairTrie.node (PairTrie.leaf 1551 8704) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 404 8352) (PairTrie.leaf 2174 40960)) (PairTrie.node (PairTrie.leaf 1332 2056) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 885 8) (PairTrie.leaf 2593 32800)) (PairTrie.node (PairTrie.leaf 1759 2082) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 274 0) (PairTrie.leaf 2080 32)) (PairTrie.node (PairTrie.leaf 1227 32768) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 769 10274) (PairTrie.leaf 2490 128)) (PairTrie.node (PairTrie.leaf 1656 520) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 529 40960) (PairTrie.leaf 2284 512)) (PairTrie.node (PairTrie.leaf 1438 2176) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 998 32776) (PairTrie.leaf 2700 0)) (PairTrie.node (PairTrie.leaf 1873 32898) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 92 2176) (PairTrie.leaf 1944 32896)) (PairTrie.node (PairTrie.leaf 1079 544) (PairTrie.leaf 2766 2))) (PairTrie.node (PairTrie.node (PairTrie.leaf 619 32896) (PairTrie.leaf 2357 8)) (PairTrie.node (PairTrie.leaf 1523 8192) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 369 34824) (PairTrie.leaf 2151 162)) (PairTrie.node (PairTrie.leaf 1306 8712) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 855 8192) (PairTrie.leaf 2565 8712)) (PairTrie.node (PairTrie.leaf 1735 34848) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 239 128) (PairTrie.leaf 2049 32776)) (PairTrie.node (PairTrie.leaf 1196 2) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 738 0) (PairTrie.leaf 2462 8320)) (PairTrie.node (PairTrie.leaf 1631 32896) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 497 160) (PairTrie.leaf 2253 8194)) (PairTrie.node (PairTrie.leaf 1409 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 970 2) (PairTrie.leaf 2673 2048)) (PairTrie.node (PairTrie.leaf 1847 0) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 167 32) (PairTrie.leaf 1996 10370)) (PairTrie.node (PairTrie.leaf 1138 32776) (PairTrie.leaf 2814 35328))) (PairTrie.node (PairTrie.node (PairTrie.leaf 680 10240) (PairTrie.leaf 2407 33280)) (PairTrie.node (PairTrie.leaf 1577 2048) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 435 514) (PairTrie.leaf 2200 552)) (PairTrie.node (PairTrie.leaf 1357 2176) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 914 32768) (PairTrie.leaf 2614 2048)) (PairTrie.node (PairTrie.leaf 1790 10) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 305 10242) (PairTrie.leaf 2107 8194)) (PairTrie.node (PairTrie.leaf 1252 32776) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 796 514) (PairTrie.leaf 2515 32800)) (PairTrie.node (PairTrie.leaf 1678 0) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 560 33280) (PairTrie.leaf 2310 0)) (PairTrie.node (PairTrie.leaf 1465 8320) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 1023 2178) (PairTrie.leaf 2722 136)) (PairTrie.node (PairTrie.leaf 1896 2560) (PairTrie.leaf 0 0))))))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 6 41098) (PairTrie.leaf 1900 2048)) (PairTrie.node (PairTrie.leaf 1028 10242) (PairTrie.leaf 2725 2))) (PairTrie.node (PairTrie.node (PairTrie.leaf 566 32768) (PairTrie.leaf 2313 10240)) (PairTrie.node (PairTrie.leaf 1471 0) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 311 32) (PairTrie.leaf 2113 8712)) (PairTrie.node (PairTrie.leaf 1257 34824) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 802 8200) (PairTrie.leaf 2520 32)) (PairTrie.node (PairTrie.leaf 1683 0) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 175 2560) (PairTrie.leaf 2004 128)) (PairTrie.node (PairTrie.leaf 1144 640) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 685 2048) (PairTrie.leaf 2414 522)) (PairTrie.node (PairTrie.leaf 1582 2568) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 441 2) (PairTrie.leaf 2209 2080)) (PairTrie.node (PairTrie.leaf 1364 128) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 917 520) (PairTrie.leaf 2622 8192)) (PairTrie.node (PairTrie.leaf 1796 32898) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 99 8192) (PairTrie.leaf 1950 33280)) (PairTrie.node (PairTrie.leaf 1087 2048) (PairTrie.leaf 2770 8320))) (PairTrie.node (PairTrie.node (PairTrie.leaf 624 40960) (PairTrie.leaf 2361 35368)) (PairTrie.node (PairTrie.leaf 1527 8352) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 375 32776) (PairTrie.leaf 2156 8192)) (PairTrie.node (PairTrie.leaf 1311 8200) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 859 130) (PairTrie.leaf 2573 32906)) (PairTrie.node (PairTrie.leaf 1740 32808) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 244 32898) (PairTrie.leaf 2056 8)) (PairTrie.node (PairTrie.leaf 1202 32) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 742 2600) (PairTrie.leaf 2468 160)) (PairTrie.node (PairTrie.leaf 1635 2) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 503 8320) (PairTrie.leaf 2259 8832)) (PairTrie.node (PairTrie.leaf 1413 33280) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 976 136) (PairTrie.leaf 2678 2056)) (PairTrie.node (PairTrie.leaf 1851 8194) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 58 2592) (PairTrie.leaf 1926 34)) (PairTrie.node (PairTrie.leaf 1058 8) (PairTrie.leaf 2747 2056))) (PairTrie.node (PairTrie.node (PairTrie.leaf 596 32) (PairTrie.leaf 2337 130)) (PairTrie.node (PairTrie.leaf 1500 512) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 344 8192) (PairTrie.leaf 2135 33280)) (PairTrie.node (PairTrie.leaf 1285 2) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 834 2080) (PairTrie.leaf 2547 2176)) (PairTrie.node (PairTrie.leaf 1710 8192) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 210 2210) (PairTrie.leaf 2030 10)) (PairTrie.node (PairTrie.leaf 1175 520) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 710 32898) (PairTrie.leaf 2443 2048)) (PairTrie.node (PairTrie.leaf 1606 8320) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 471 32776) (PairTrie.leaf 2233 2048)) (PairTrie.node (PairTrie.leaf 1390 40960) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 942 2048) (PairTrie.leaf 2649 648)) (PairTrie.node (PairTrie.leaf 1822 35328) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 137 8200) (PairTrie.leaf 1977 32768)) (PairTrie.node (PairTrie.leaf 1116 0) (PairTrie.leaf 2797 8320))) (PairTrie.node (PairTrie.node (PairTrie.leaf 653 512) (PairTrie.leaf 2388 8224)) (PairTrie.node (PairTrie.leaf 1556 0) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 410 2082) (PairTrie.leaf 2179 32776)) (PairTrie.node (PairTrie.leaf 1336 8) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 890 0) (PairTrie.leaf 2599 33280)) (PairTrie.node (PairTrie.leaf 1765 2050) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 279 32776) (PairTrie.leaf 2084 128)) (PairTrie.node (PairTrie.leaf 1229 640) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 777 0) (PairTrie.leaf 2497 32776)) (PairTrie.node (PairTrie.leaf 1662 2048) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 535 128) (PairTrie.leaf 2288 512)) (PairTrie.node (PairTrie.leaf 1443 2) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 1005 2048) (PairTrie.leaf 2702 2)) (PairTrie.node (PairTrie.leaf 1879 0) (PairTrie.leaf 0 0)))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 34 8352) (PairTrie.leaf 1913 2)) (PairTrie.node (PairTrie.leaf 1045 0) (PairTrie.leaf 2736 8192))) (PairTrie.node (PairTrie.node (PairTrie.leaf 580 8202) (PairTrie.leaf 2324 32776)) (PairTrie.node (PairTrie.leaf 1483 34) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 327 34816) (PairTrie.leaf 2125 2176)) (PairTrie.node (PairTrie.leaf 1272 32896) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 818 10240) (PairTrie.leaf 2532 128)) (PairTrie.node (PairTrie.leaf 1697 512) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 192 8200) (PairTrie.leaf 2018 0)) (PairTrie.node (PairTrie.leaf 1158 2048) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 698 33280) (PairTrie.leaf 2430 8194)) (PairTrie.node (PairTrie.leaf 1594 8322) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 454 8226) (PairTrie.leaf 2223 520)) (PairTrie.node (PairTrie.leaf 1376 32776) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 932 512) (PairTrie.leaf 2637 0)) (PairTrie.node (PairTrie.leaf 1810 128) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 119 40) (PairTrie.leaf 1965 8322)) (PairTrie.node (PairTrie.leaf 1102 40962) (PairTrie.leaf 2783 34848))) (PairTrie.node (PairTrie.node (PairTrie.leaf 640 128) (PairTrie.leaf 2374 8328)) (PairTrie.node (PairTrie.leaf 1541 33280) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 393 33416) (PairTrie.leaf 2169 0)) (PairTrie.node (PairTrie.leaf 1325 8320) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 875 8) (PairTrie.leaf 2586 8224)) (PairTrie.node (PairTrie.leaf 1754 0) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 263 8192) (PairTrie.leaf 2071 8192)) (PairTrie.node (PairTrie.leaf 1218 34816) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 757 32904) (PairTrie.leaf 2486 2048)) (PairTrie.node (PairTrie.leaf 1650 0) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 520 2080) (PairTrie.leaf 2273 2082)) (PairTrie.node (PairTrie.leaf 1427 8328) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 989 32) (PairTrie.leaf 2694 32768)) (PairTrie.node (PairTrie.leaf 1864 0) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 78 514) (PairTrie.leaf 1938 8)) (PairTrie.node (PairTrie.leaf 1069 160) (PairTrie.leaf 2759 8202))) (PairTrie.node (PairTrie.node (PairTrie.leaf 610 2048) (PairTrie.leaf 2348 128)) (PairTrie.node (PairTrie.leaf 1514 33282) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 363 2048) (PairTrie.leaf 2146 128)) (PairTrie.node (PairTrie.leaf 1298 2048) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 844 648) (PairTrie.leaf 2558 33280)) (PairTrie.node (PairTrie.leaf 1724 2082) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 224 33320) (PairTrie.leaf 2043 0)) (PairTrie.node (PairTrie.leaf 1186 41096) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 729 2178) (PairTrie.leaf 2456 128)) (PairTrie.node (PairTrie.leaf 1622 2560) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 487 0) (PairTrie.leaf 2246 2080)) (PairTrie.node (PairTrie.leaf 1400 8192) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 960 33312) (PairTrie.leaf 2663 32)) (PairTrie.node (PairTrie.leaf 1837 8322) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 156 128) (PairTrie.leaf 1988 8)) (PairTrie.node (PairTrie.leaf 1129 32) (PairTrie.leaf 2810 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 670 40970) (PairTrie.leaf 2401 33312)) (PairTrie.node (PairTrie.leaf 1570 0) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 426 2568) (PairTrie.leaf 2191 0)) (PairTrie.node (PairTrie.leaf 1350 640) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 906 8194) (PairTrie.leaf 2609 128)) (PairTrie.node (PairTrie.leaf 1779 34816) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 295 40960) (PairTrie.leaf 2100 512)) (PairTrie.node (PairTrie.leaf 1242 10272) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 786 34848) (PairTrie.leaf 2508 0)) (PairTrie.node (PairTrie.leaf 1672 0) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 549 32) (PairTrie.leaf 2301 2)) (PairTrie.node (PairTrie.leaf 1457 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 1014 8834) (PairTrie.leaf 2714 544)) (PairTrie.node (PairTrie.leaf 1890 2) (PairTrie.leaf 0 0))))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 22 520) (PairTrie.leaf 1908 8192)) (PairTrie.node (PairTrie.leaf 1037 32770) (PairTrie.leaf 2729 32776))) (PairTrie.node (PairTrie.node (PairTrie.leaf 573 2) (PairTrie.leaf 2320 8)) (PairTrie.node (PairTrie.leaf 1475 2592) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 319 41482) (PairTrie.leaf 2119 2592)) (PairTrie.node (PairTrie.leaf 1265 10242) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 810 32) (PairTrie.leaf 2524 10272)) (PairTrie.node (PairTrie.leaf 1689 32904) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 185 8224) (PairTrie.leaf 2011 522)) (PairTrie.node (PairTrie.leaf 1151 32768) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 692 512) (PairTrie.leaf 2422 32808)) (PairTrie.node (PairTrie.leaf 1587 160) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 446 34816) (PairTrie.leaf 2215 160)) (PairTrie.node (PairTrie.leaf 1370 640) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 927 32) (PairTrie.leaf 2630 2)) (PairTrie.node (PairTrie.leaf 1803 2056) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 107 33410) (PairTrie.leaf 1956 2088)) (PairTrie.node (PairTrie.leaf 1095 0) (PairTrie.leaf 2777 32778))) (PairTrie.node (PairTrie.node (PairTrie.leaf 633 32776) (PairTrie.leaf 2370 0)) (PairTrie.node (PairTrie.leaf 1532 8704) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 382 128) (PairTrie.leaf 2161 8320)) (PairTrie.node (PairTrie.leaf 1316 32800) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 868 2) (PairTrie.leaf 2581 2048)) (PairTrie.node (PairTrie.leaf 1747 2050) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 255 2088) (PairTrie.leaf 2064 8192)) (PairTrie.node (PairTrie.leaf 1209 520) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 752 32) (PairTrie.leaf 2477 40960)) (PairTrie.node (PairTrie.leaf 1643 520) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 511 8832) (PairTrie.leaf 2267 32776)) (PairTrie.node (PairTrie.leaf 1421 2176) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 985 0) (PairTrie.leaf 2688 128)) (PairTrie.node (PairTrie.leaf 1858 128) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 67 10242) (PairTrie.leaf 1933 512)) (PairTrie.node (PairTrie.leaf 1063 35328) (PairTrie.leaf 2752 2208))) (PairTrie.node (PairTrie.node (PairTrie.leaf 602 33280) (PairTrie.leaf 2344 0)) (PairTrie.node (PairTrie.leaf 1508 8192) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 354 33312) (PairTrie.leaf 2141 32)) (PairTrie.node (PairTrie.leaf 1290 8192) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 840 2050) (PairTrie.leaf 2553 8320)) (PairTrie.node (PairTrie.leaf 1718 2048) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 217 8322) (PairTrie.leaf 2036 40)) (PairTrie.node (PairTrie.leaf 1183 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 721 32768) (PairTrie.leaf 2449 2050)) (PairTrie.node (PairTrie.leaf 1612 2) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 479 32) (PairTrie.leaf 2239 514)) (PairTrie.node (PairTrie.leaf 1396 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 950 8200) (PairTrie.leaf 2657 2080)) (PairTrie.node (PairTrie.leaf 1831 0) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 146 35360) (PairTrie.leaf 1984 128)) (PairTrie.node (PairTrie.leaf 1122 522) (PairTrie.leaf 2803 32768))) (PairTrie.node (PairTrie.node (PairTrie.leaf 661 8320) (PairTrie.leaf 2395 8192)) (PairTrie.node (PairTrie.leaf 1562 34816) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 418 8322) (PairTrie.leaf 2186 512)) (PairTrie.node (PairTrie.leaf 1344 32) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 899 544) (PairTrie.leaf 2606 0)) (PairTrie.node (PairTrie.leaf 1772 33288) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 286 162) (PairTrie.leaf 2092 8194)) (PairTrie.node (PairTrie.leaf 1234 32808) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 781 8192) (PairTrie.leaf 2502 32768)) (PairTrie.node (PairTrie.leaf 1667 8192) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 543 2568) (PairTrie.leaf 2293 0)) (PairTrie.node (PairTrie.leaf 1450 130) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 1009 2) (PairTrie.leaf 2708 8320)) (PairTrie.node (PairTrie.leaf 1883 33280) (PairTrie.leaf 0 0)))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 46 32776) (PairTrie.leaf 1919 34816)) (PairTrie.node (PairTrie.leaf 1051 0) (PairTrie.leaf 2741 33280))) (PairTrie.node (PairTrie.node (PairTrie.leaf 590 0) (PairTrie.leaf 2329 32)) (PairTrie.node (PairTrie.leaf 1491 32898) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 335 10240) (PairTrie.leaf 2130 0)) (PairTrie.node (PairTrie.leaf 1277 35360) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 826 33410) (PairTrie.leaf 2540 32808)) (PairTrie.node (PairTrie.leaf 1703 8352) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 202 32) (PairTrie.leaf 2025 2176)) (PairTrie.node (PairTrie.leaf 1166 41600) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 705 32) (PairTrie.leaf 2435 32770)) (PairTrie.node (PairTrie.leaf 1601 8) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 462 0) (PairTrie.leaf 2226 0)) (PairTrie.node (PairTrie.leaf 1383 2048) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 938 0) (PairTrie.leaf 2642 8322)) (PairTrie.node (PairTrie.leaf 1815 40962) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 128 8320) (PairTrie.leaf 1971 8200)) (PairTrie.node (PairTrie.leaf 1108 2048) (PairTrie.leaf 2788 10400))) (PairTrie.node (PairTrie.node (PairTrie.leaf 648 32770) (PairTrie.leaf 2384 2048)) (PairTrie.node (PairTrie.leaf 1550 2) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 403 512) (PairTrie.leaf 2172 2080)) (PairTrie.node (PairTrie.leaf 1331 8192) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 883 160) (PairTrie.leaf 2592 8)) (PairTrie.node (PairTrie.leaf 1758 32) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 271 33288) (PairTrie.leaf 2077 32808)) (PairTrie.node (PairTrie.leaf 1225 8224) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 766 2568) (PairTrie.leaf 2489 32)) (PairTrie.node (PairTrie.leaf 1655 2) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 526 2082) (PairTrie.leaf 2282 130)) (PairTrie.node (PairTrie.leaf 1437 8) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 997 8192) (PairTrie.leaf 2699 512)) (PairTrie.node (PairTrie.leaf 1871 2176) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 90 32776) (PairTrie.leaf 1944 0)) (PairTrie.node (PairTrie.leaf 1077 8320) (PairTrie.leaf 2766 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 617 130) (PairTrie.leaf 2355 32776)) (PairTrie.node (PairTrie.leaf 1521 2080) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 368 512) (PairTrie.leaf 2149 32776)) (PairTrie.node (PairTrie.leaf 1304 160) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 854 2048) (PairTrie.leaf 2563 2050)) (PairTrie.node (PairTrie.leaf 1734 8192) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 236 2082) (PairTrie.leaf 2048 512)) (PairTrie.node (PairTrie.leaf 1195 512) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 737 128) (PairTrie.leaf 2461 512)) (PairTrie.node (PairTrie.leaf 1629 8224) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 494 2088) (PairTrie.leaf 2252 128)) (PairTrie.node (PairTrie.leaf 1407 32776) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 968 2176) (PairTrie.leaf 2670 8328)) (PairTrie.node (PairTrie.leaf 1847 0) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 164 32898) (PairTrie.leaf 1996 0)) (PairTrie.node (PairTrie.leaf 1136 8224) (PairTrie.leaf 2813 512))) (PairTrie.node (PairTrie.node (PairTrie.leaf 677 33312) (PairTrie.leaf 2406 2048)) (PairTrie.node (PairTrie.leaf 1576 8) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 434 8192) (PairTrie.leaf 2197 41472)) (PairTrie.node (PairTrie.leaf 1357 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 911 642) (PairTrie.leaf 2613 32)) (PairTrie.node (PairTrie.leaf 1788 130) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 303 2056) (PairTrie.leaf 2106 8192)) (PairTrie.node (PairTrie.leaf 1251 2) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 795 32) (PairTrie.leaf 2513 10)) (PairTrie.node (PairTrie.leaf 1676 32800) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 557 522) (PairTrie.leaf 2308 2560)) (PairTrie.node (PairTrie.leaf 1462 10242) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 1022 8) (PairTrie.leaf 2721 32)) (PairTrie.node (PairTrie.leaf 1894 8200) (PairTrie.leaf 0 0)))))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 15 10272) (PairTrie.leaf 1904 32770)) (PairTrie.node (PairTrie.leaf 1034 8) (PairTrie.leaf 2728 128))) (PairTrie.node (PairTrie.node (PairTrie.leaf 570 41472) (PairTrie.leaf 2316 32800)) (PairTrie.node (PairTrie.leaf 1473 2176) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 316 32776) (PairTrie.leaf 2116 8194)) (PairTrie.node (PairTrie.leaf 1261 40962) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 804 2208) (PairTrie.leaf 2524 0)) (PairTrie.node (PairTrie.leaf 1684 40) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 180 32768) (PairTrie.leaf 2007 34816)) (PairTrie.node (PairTrie.leaf 1147 8192) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 688 2056) (PairTrie.leaf 2417 2208)) (PairTrie.node (PairTrie.leaf 1585 128) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 444 2) (PairTrie.leaf 2213 8)) (PairTrie.node (PairTrie.leaf 1367 544) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 922 8200) (PairTrie.leaf 2625 520)) (PairTrie.node (PairTrie.leaf 1800 32) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 102 2568) (PairTrie.leaf 1955 0)) (PairTrie.node (PairTrie.leaf 1091 514) (PairTrie.leaf 2774 2048))) (PairTrie.node (PairTrie.node (PairTrie.leaf 629 130) (PairTrie.leaf 2367 0)) (PairTrie.node (PairTrie.leaf 1531 32) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 378 8706) (PairTrie.leaf 2158 512)) (PairTrie.node (PairTrie.leaf 1315 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 865 32800) (PairTrie.leaf 2579 2048)) (PairTrie.node (PairTrie.leaf 1745 2) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 250 8192) (PairTrie.leaf 2059 8712)) (PairTrie.node (PairTrie.leaf 1205 34848) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 747 8712) (PairTrie.leaf 2472 33288)) (PairTrie.node (PairTrie.leaf 1637 2210) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 508 2080) (PairTrie.leaf 2263 8352)) (PairTrie.node (PairTrie.leaf 1417 33416) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 981 8192) (PairTrie.leaf 2684 514)) (PairTrie.node (PairTrie.leaf 1856 8) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 62 8840) (PairTrie.leaf 1929 34856)) (PairTrie.node (PairTrie.leaf 1059 32) (PairTrie.leaf 2750 512))) (PairTrie.node (PairTrie.node (PairTrie.leaf 599 512) (PairTrie.leaf 2341 32)) (PairTrie.node (PairTrie.leaf 1504 512) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 349 32) (PairTrie.leaf 2138 8320)) (PairTrie.node (PairTrie.leaf 1288 32768) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 836 10) (PairTrie.leaf 2550 0)) (PairTrie.node (PairTrie.leaf 1715 8192) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 217 0) (PairTrie.leaf 2033 2)) (PairTrie.node (PairTrie.leaf 1178 8194) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 716 8320) (PairTrie.leaf 2446 8704)) (PairTrie.node (PairTrie.leaf 1609 2056) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 476 40960) (PairTrie.leaf 2237 8)) (PairTrie.node (PairTrie.leaf 1392 2048) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 945 33312) (PairTrie.leaf 2652 8194)) (PairTrie.node (PairTrie.leaf 1827 32904) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 141 10400) (PairTrie.leaf 1980 648)) (PairTrie.node (PairTrie.leaf 1119 40) (PairTrie.leaf 2800 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 656 128) (PairTrie.leaf 2391 0)) (PairTrie.node (PairTrie.leaf 1559 32) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 416 32768) (PairTrie.leaf 2182 2050)) (PairTrie.node (PairTrie.leaf 1338 40970) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 893 2178) (PairTrie.leaf 2603 8192)) (PairTrie.node (PairTrie.leaf 1770 512) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 282 128) (PairTrie.leaf 2088 544)) (PairTrie.node (PairTrie.leaf 1231 160) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 779 8) (PairTrie.leaf 2500 0)) (PairTrie.node (PairTrie.leaf 1663 32768) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 538 2) (PairTrie.leaf 2291 32768)) (PairTrie.node (PairTrie.leaf 1446 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 1006 512) (PairTrie.leaf 2704 2088)) (PairTrie.node (PairTrie.leaf 1879 10368) (PairTrie.leaf 0 0)))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 40 32808) (PairTrie.leaf 1916 8322)) (PairTrie.node (PairTrie.leaf 1047 514) (PairTrie.leaf 2738 34816))) (PairTrie.node (PairTrie.node (PairTrie.leaf 586 2050) (PairTrie.leaf 2327 128)) (PairTrie.node (PairTrie.leaf 1487 33280) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 331 40960) (PairTrie.leaf 2128 512)) (PairTrie.node (PairTrie.leaf 1274 10240) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 822 520) (PairTrie.leaf 2536 8224)) (PairTrie.node (PairTrie.leaf 1699 128) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 196 8194) (PairTrie.leaf 2022 40960)) (PairTrie.node (PairTrie.leaf 1161 2080) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 701 8322) (PairTrie.leaf 2433 8)) (PairTrie.node (PairTrie.leaf 1599 2048) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 457 2600) (PairTrie.leaf 2225 0)) (PairTrie.node (PairTrie.leaf 1379 136) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 935 160) (PairTrie.leaf 2638 40960)) (PairTrie.node (PairTrie.leaf 1812 32800) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 124 8200) (PairTrie.leaf 1968 32)) (PairTrie.node (PairTrie.leaf 1106 8320) (PairTrie.leaf 2788 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 642 33320) (PairTrie.leaf 2379 2050)) (PairTrie.node (PairTrie.leaf 1545 136) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 399 8224) (PairTrie.leaf 2169 2)) (PairTrie.node (PairTrie.leaf 1327 2560) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 879 514) (PairTrie.leaf 2591 2048)) (PairTrie.node (PairTrie.leaf 1756 128) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 267 2560) (PairTrie.leaf 2073 2)) (PairTrie.node (PairTrie.leaf 1221 8) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 762 8224) (PairTrie.leaf 2488 2)) (PairTrie.node (PairTrie.leaf 1652 2560) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 522 642) (PairTrie.leaf 2278 40)) (PairTrie.node (PairTrie.leaf 1432 130) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 992 2048) (PairTrie.leaf 2697 2176)) (PairTrie.node (PairTrie.leaf 1865 41472) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 83 2178) (PairTrie.leaf 1940 41088)) (PairTrie.node (PairTrie.leaf 1073 40) (PairTrie.leaf 2762 32))) (PairTrie.node (PairTrie.node (PairTrie.leaf 615 0) (PairTrie.leaf 2352 512)) (PairTrie.node (PairTrie.leaf 1518 2) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 367 0) (PairTrie.leaf 2148 32)) (PairTrie.node (PairTrie.leaf 1302 32768) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 850 34) (PairTrie.leaf 2560 8202)) (PairTrie.node (PairTrie.leaf 1730 34824) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 231 32776) (PairTrie.leaf 2046 2048)) (PairTrie.node (PairTrie.leaf 1191 8194) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 732 2080) (PairTrie.leaf 2458 130)) (PairTrie.node (PairTrie.leaf 1625 41088) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 489 8320) (PairTrie.leaf 2248 10)) (PairTrie.node (PairTrie.leaf 1403 40) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 965 136) (PairTrie.leaf 2667 512)) (PairTrie.node (PairTrie.leaf 1842 2080) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 160 520) (PairTrie.leaf 1992 8224)) (PairTrie.node (PairTrie.leaf 1132 32770) (PairTrie.leaf 2810 8))) (PairTrie.node (PairTrie.node (PairTrie.leaf 675 2048) (PairTrie.leaf 2405 512)) (PairTrie.node (PairTrie.leaf 1573 512) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 429 640) (PairTrie.leaf 2192 34856)) (PairTrie.node (PairTrie.leaf 1355 8192) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 909 32768) (PairTrie.leaf 2611 2)) (PairTrie.node (PairTrie.leaf 1784 640) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 297 2080) (PairTrie.leaf 2102 32770)) (PairTrie.node (PairTrie.leaf 1247 520) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 790 33288) (PairTrie.leaf 2511 32)) (PairTrie.node (PairTrie.leaf 1675 0) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 554 2088) (PairTrie.leaf 2305 2176)) (PairTrie.node (PairTrie.leaf 1459 8) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 1020 2080) (PairTrie.leaf 2717 8200)) (PairTrie.node (PairTrie.leaf 1892 32768) (PairTrie.leaf 0 0))))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 29 32770) (PairTrie.leaf 1912 0)) (PairTrie.node (PairTrie.leaf 1042 8320) (PairTrie.leaf 2733 520))) (PairTrie.node (PairTrie.node (PairTrie.leaf 575 2568) (PairTrie.leaf 2321 130)) (PairTrie.node (PairTrie.leaf 1479 8706) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 325 2) (PairTrie.leaf 2124 512)) (PairTrie.node (PairTrie.leaf 1270 32) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 812 41090) (PairTrie.leaf 2529 2056)) (PairTrie.node (PairTrie.leaf 1694 8194) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 189 32768) (PairTrie.leaf 2016 0)) (PairTrie.node (PairTrie.leaf 1154 41472) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 695 34) (PairTrie.leaf 2428 2)) (PairTrie.node (PairTrie.leaf 1592 0) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 450 136) (PairTrie.leaf 2219 33288)) (PairTrie.node (PairTrie.leaf 1373 128) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 928 8) (PairTrie.leaf 2632 8352)) (PairTrie.node (PairTrie.leaf 1807 2) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 114 128) (PairTrie.leaf 1960 8200)) (PairTrie.node (PairTrie.leaf 1097 32808) (PairTrie.leaf 2781 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 635 8714) (PairTrie.leaf 2372 8)) (PairTrie.node (PairTrie.leaf 1537 2208) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 387 34848) (PairTrie.leaf 2164 8192)) (PairTrie.node (PairTrie.leaf 1321 8) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 871 10240) (PairTrie.leaf 2583 32896)) (PairTrie.node (PairTrie.leaf 1752 512) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 259 33280) (PairTrie.leaf 2065 35328)) (PairTrie.node (PairTrie.leaf 1214 2048) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 756 32) (PairTrie.leaf 2480 34)) (PairTrie.node (PairTrie.leaf 1648 0) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 515 8226) (PairTrie.leaf 2270 512)) (PairTrie.node (PairTrie.leaf 1424 33280) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 986 2) (PairTrie.leaf 2690 40)) (PairTrie.node (PairTrie.leaf 1861 128) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 73 34848) (PairTrie.leaf 1936 2176)) (PairTrie.node (PairTrie.leaf 1066 8200) (PairTrie.leaf 2756 512))) (PairTrie.node (PairTrie.node (PairTrie.leaf 607 0) (PairTrie.leaf 2344 514)) (PairTrie.node (PairTrie.leaf 1512 32776) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 358 130) (PairTrie.leaf 2145 8)) (PairTrie.node (PairTrie.leaf 1294 32) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 842 512) (PairTrie.leaf 2555 2080)) (PairTrie.node (PairTrie.leaf 1720 8704) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 221 128) (PairTrie.leaf 2039 41088)) (PairTrie.node (PairTrie.leaf 1183 8) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 725 40960) (PairTrie.leaf 2454 512)) (PairTrie.node (PairTrie.leaf 1615 10370) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 481 512) (PairTrie.leaf 2243 0)) (PairTrie.node (PairTrie.leaf 1398 2) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 954 10274) (PairTrie.leaf 2662 512)) (PairTrie.node (PairTrie.leaf 1832 2600) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 151 138) (PairTrie.leaf 1986 0)) (PairTrie.node (PairTrie.leaf 1127 0) (PairTrie.leaf 2806 41090))) (PairTrie.node (PairTrie.node (PairTrie.leaf 666 2048) (PairTrie.leaf 2397 0)) (PairTrie.node (PairTrie.leaf 1566 33288) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 423 2048) (PairTrie.leaf 2189 128)) (PairTrie.node (PairTrie.leaf 1348 2048) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 903 32776) (PairTrie.leaf 2607 512)) (PairTrie.node (PairTrie.leaf 1775 2050) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 291 520) (PairTrie.leaf 2095 8194)) (PairTrie.node (PairTrie.leaf 1239 32904) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 783 2176) (PairTrie.leaf 2505 8320)) (PairTrie.node (PairTrie.leaf 1669 32800) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 548 32768) (PairTrie.leaf 2296 2080)) (PairTrie.node (PairTrie.leaf 1453 8224) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 1011 2080) (PairTrie.leaf 2712 2176)) (PairTrie.node (PairTrie.leaf 1887 8704) (PairTrie.leaf 0 0)))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 52 2050) (PairTrie.leaf 1922 640)) (PairTrie.node (PairTrie.leaf 1055 34816) (PairTrie.leaf 2744 32))) (PairTrie.node (PairTrie.node (PairTrie.leaf 591 8202) (PairTrie.leaf 2333 2048)) (PairTrie.node (PairTrie.leaf 1496 10240) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 340 544) (PairTrie.leaf 2132 128)) (PairTrie.node (PairTrie.leaf 1282 128) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 832 8224) (PairTrie.leaf 2543 33282)) (PairTrie.node (PairTrie.leaf 1708 32768) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 205 40960) (PairTrie.leaf 2027 2560)) (PairTrie.node (PairTrie.leaf 1170 2208) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 708 0) (PairTrie.leaf 2439 8320)) (PairTrie.node (PairTrie.leaf 1603 32770) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 465 2178) (PairTrie.leaf 2228 8202)) (PairTrie.node (PairTrie.leaf 1388 32768) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 939 520) (PairTrie.leaf 2646 512)) (PairTrie.node (PairTrie.leaf 1818 130) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 133 544) (PairTrie.leaf 1974 2)) (PairTrie.node (PairTrie.leaf 1112 128) (PairTrie.leaf 2793 34816))) (PairTrie.node (PairTrie.node (PairTrie.leaf 650 8192) (PairTrie.leaf 2387 32768)) (PairTrie.node (PairTrie.leaf 1553 520) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 407 10) (PairTrie.leaf 2176 0)) (PairTrie.node (PairTrie.leaf 1334 2050) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 886 34824) (PairTrie.leaf 2595 10240)) (PairTrie.node (PairTrie.leaf 1762 8200) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 274 10370) (PairTrie.leaf 2081 512)) (PairTrie.node (PairTrie.leaf 1228 32) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 773 640) (PairTrie.leaf 2491 32776)) (PairTrie.node (PairTrie.leaf 1658 128) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 531 512) (PairTrie.leaf 2285 2048)) (PairTrie.node (PairTrie.leaf 1440 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 1000 8320) (PairTrie.leaf 2700 8192)) (PairTrie.node (PairTrie.leaf 1876 32768) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 94 8328) (PairTrie.leaf 1946 520)) (PairTrie.node (PairTrie.leaf 1081 2082) (PairTrie.leaf 2767 32770))) (PairTrie.node (PairTrie.node (PairTrie.leaf 621 2080) (PairTrie.leaf 2358 160)) (PairTrie.node (PairTrie.leaf 1524 32896) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 372 8352) (PairTrie.leaf 2154 0)) (PairTrie.node (PairTrie.leaf 1309 8) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 856 8192) (PairTrie.leaf 2568 32808)) (PairTrie.node (PairTrie.leaf 1738 2048) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 240 2056) (PairTrie.leaf 2051 160)) (PairTrie.node (PairTrie.leaf 1197 640) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 738 128) (PairTrie.leaf 2464 8200)) (PairTrie.node (PairTrie.leaf 1633 0) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 499 40968) (PairTrie.leaf 2255 2560)) (PairTrie.node (PairTrie.leaf 1409 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 971 544) (PairTrie.leaf 2674 8194)) (PairTrie.node (PairTrie.leaf 1847 8) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 168 10274) (PairTrie.leaf 2000 514)) (PairTrie.node (PairTrie.leaf 1140 520) (PairTrie.leaf 2817 32))) (PairTrie.node (PairTrie.node (PairTrie.leaf 682 33288) (PairTrie.leaf 2409 34856)) (PairTrie.node (PairTrie.leaf 1578 8194) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 437 2080) (PairTrie.leaf 2203 130)) (PairTrie.node (PairTrie.leaf 1359 8712) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 915 128) (PairTrie.leaf 2615 8202)) (PairTrie.node (PairTrie.leaf 1792 32800) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 308 128) (PairTrie.leaf 2109 2048)) (PairTrie.node (PairTrie.leaf 1254 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 798 32808) (PairTrie.leaf 2517 0)) (PairTrie.node (PairTrie.leaf 1678 138) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 562 10240) (PairTrie.leaf 2310 40960)) (PairTrie.node (PairTrie.leaf 1467 544) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 1026 32776) (PairTrie.leaf 2724 2048)) (PairTrie.node (PairTrie.leaf 1898 8194) (PairTrie.leaf 0 0)))))))))))

private def smallPi (y : ℕ) : ℕ :=
  let p := smallPiTrie.get (y / 16)
  p.1 + popBits p.2 (y % 16)

private def checkMaskBits (pred : ℕ → Bool) (start mask : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => ((mask % 2 == 1) == pred start) && checkMaskBits pred (start + 1) (mask / 2) k

private lemma checkMaskBits_ok (pred : ℕ → Bool) (start mask k : ℕ)
    (h : checkMaskBits pred start mask k = true) :
    ∀ r < k, (mask / 2 ^ r) % 2 = if pred (start + r) then 1 else 0 := by
  induction k generalizing start mask with
  | zero => intro r hr; omega
  | succ k ih =>
    simp only [checkMaskBits, Bool.and_eq_true, beq_iff_eq] at h
    intro r hr
    cases r with
    | zero =>
      simp only [pow_zero, Nat.div_one, add_zero]
      have hmod : mask % 2 < 2 := Nat.mod_lt _ (by decide)
      cases hp : pred start <;> simp_all
    | succ r =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, show start + (r + 1) = (start + 1) + r by omega]
      exact ih (start + 1) (mask / 2) h.2 r (by omega)

private def checkPairTrie (tr : PairTrie) (pred : ℕ → Bool) (step : ℕ) (total : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, acc =>
    let j := total - (rem + 1)
    let p := tr.get j
    (p.1 == acc) && checkMaskBits pred (step * j) p.2 step &&
      checkPairTrie tr pred step total rem (acc + popBits p.2 (step - 1))

private lemma checkPairTrie_ok (tr : PairTrie) (pred : ℕ → Bool) (step total : ℕ)
    (hstep : 0 < step) :
    ∀ rem acc, rem ≤ total →
      acc = ((Finset.range (step * (total - rem))).filter (fun n => pred n = true)).card →
      checkPairTrie tr pred step total rem acc = true →
      ∀ j, total - rem ≤ j → j < total →
        (tr.get j).1 = ((Finset.range (step * j)).filter (fun n => pred n = true)).card ∧
        ∀ r < step, ((tr.get j).2 / 2 ^ r) % 2 = if pred (step * j + r) then 1 else 0 := by
  intro rem
  induction rem with
  | zero => intro acc _ _ _ j hj1 hj2; omega
  | succ rem ih =>
    intro acc hrem hacc hchk j hj1 hj2
    simp only [checkPairTrie, Bool.and_eq_true, beq_iff_eq] at hchk
    set j0 := total - (rem + 1)
    have hbits := checkMaskBits_ok pred (step * j0) (tr.get j0).2 step hchk.1.2
    have hpop : popBits (tr.get j0).2 (step - 1) =
        ((Finset.Ico (step * j0) (step * (j0 + 1))).filter (fun n => pred n = true)).card := by
      rw [popBits_eq_sum, show step - 1 + 1 = step by omega]
      have h1 : ∑ r ∈ Finset.range step, ((tr.get j0).2 / 2 ^ r) % 2 =
          ∑ r ∈ Finset.range step, if pred (step * j0 + r) = true then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        exact hbits r (Finset.mem_range.mp hr)
      rw [h1, ← Finset.card_filter]
      apply Finset.card_bij (fun r _ => step * j0 + r)
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hr ⊢
        exact ⟨⟨by omega, by nlinarith⟩, hr.2⟩
      · intro a _ b _ hab; omega
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_Ico] at hy
        refine ⟨y - step * j0, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        have hstep_eq : step * (j0 + 1) = step * j0 + step := by ring
        exact ⟨by omega, by convert hy.2 using 2; omega⟩
    have hj0_eq : total - rem = j0 + 1 := by omega
    have hacc_next : acc + popBits (tr.get j0).2 (step - 1) =
        ((Finset.range (step * (total - rem))).filter (fun n => pred n = true)).card := by
      rw [hacc, hpop, hj0_eq]
      have hdisj : Disjoint ((Finset.range (step * j0)).filter (fun n => pred n = true))
          ((Finset.Ico (step * j0) (step * (j0 + 1))).filter (fun n => pred n = true)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx1 hx2
        omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩)
        · exact ⟨by nlinarith, h2⟩
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hx : x < step * j0
        · exact Or.inl ⟨hx, h2⟩
        · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
    by_cases hjeq : j = j0
    · subst hjeq
      exact ⟨by rw [hchk.1.1, hacc], hbits⟩
    · exact ih (acc + popBits (tr.get j0).2 (step - 1)) (by omega) hacc_next hchk.2 j (by omega) hj2

private lemma pairTrie_lookup_eq (tr : PairTrie) (pred : ℕ → Bool) (step total : ℕ)
    (hstep : 0 < step)
    (hchk : checkPairTrie tr pred step total total 0 = true)
    {y : ℕ} (hy : y < step * total) :
    (tr.get (y / step)).1 + popBits (tr.get (y / step)).2 (y % step) =
      ((Finset.range (y + 1)).filter (fun n => pred n = true)).card := by
  have h0 : (0 : ℕ) = ((Finset.range (step * (total - total))).filter (fun n => pred n = true)).card := by
    simp
  have hjlt : y / step < total := Nat.div_lt_of_lt_mul hy
  have ⟨hb, hbits⟩ := checkPairTrie_ok tr pred step total hstep total 0 le_rfl h0 hchk (y / step) (by simp) hjlt
  rw [hb, popBits_eq_sum]
  have hsum : ∑ r ∈ Finset.range (y % step + 1), ((tr.get (y / step)).2 / 2 ^ r) % 2 =
      ((Finset.Ico (step * (y / step)) (y + 1)).filter (fun n => pred n = true)).card := by
    have h1 : ∑ r ∈ Finset.range (y % step + 1), ((tr.get (y / step)).2 / 2 ^ r) % 2 =
        ∑ r ∈ Finset.range (y % step + 1), if pred (step * (y / step) + r) = true then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      exact hbits r (by have := Nat.mod_lt y hstep; have := Finset.mem_range.mp hr; omega)
    rw [h1, ← Finset.card_filter]
    apply Finset.card_bij (fun r _ => step * (y / step) + r)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hr ⊢
      have := Nat.div_add_mod y step
      exact ⟨⟨by omega, by omega⟩, hr.2⟩
    · intro a _ b _ hab; omega
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_Ico] at hz
      have := Nat.div_add_mod y step
      refine ⟨z - step * (y / step), ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by convert hz.2 using 2; omega⟩
  rw [hsum]
  have hdisj : Disjoint ((Finset.range (step * (y / step))).filter (fun n => pred n = true))
      ((Finset.Ico (step * (y / step)) (y + 1)).filter (fun n => pred n = true)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  have := Nat.div_add_mod y step
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩)
    · exact ⟨by omega, h2⟩
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    by_cases hx : x < step * (y / step)
    · exact Or.inl ⟨hx, h2⟩
    · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩

private lemma smallPiTrie_ok :
    checkPairTrie smallPiTrie isPrimeSmall 16 1600 1600 0 = true := by
  decide +kernel

private lemma card_primesLE_eq_primeCounting (n : ℕ) :
    (Nat.primesLE n).card = Nat.primeCounting n := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, Nat.primesLE, Nat.primesBelow]

private lemma smallPi_eq {y : ℕ} (hy : y ≤ 25599) :
    smallPi y = Nat.primeCounting y := by
  unfold smallPi
  rw [pairTrie_lookup_eq smallPiTrie isPrimeSmall 16 1600 (by decide) smallPiTrie_ok (by omega)]
  rw [← card_primesLE_eq_primeCounting, Nat.primesLE, Nat.primesBelow]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, hp⟩
    exact ⟨hlt, (isPrimeSmall_iff (by omega)).mp hp⟩
  · rintro ⟨hlt, hp⟩
    exact ⟨hlt, (isPrimeSmall_iff (by omega)).mpr hp⟩

private def isCop2310 (n : ℕ) : Bool :=
  decide (1 ≤ n) && n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0

private def copTrie : PairTrie := PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 0 2) (PairTrie.leaf 426 32)) (PairTrie.node (PairTrie.leaf 213 136) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 106 0) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 319 162) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 53 130) (PairTrie.leaf 479 160)) (PairTrie.node (PairTrie.leaf 266 8) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 159 34) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 374 0) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 27 8) (PairTrie.leaf 452 136)) (PairTrie.node (PairTrie.leaf 239 162) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 132 138) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 346 40) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 80 160) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 292 10) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 186 40) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 399 130) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 14 136) (PairTrie.leaf 438 162)) (PairTrie.node (PairTrie.leaf 227 40) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 119 2) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 332 130) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 67 8) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 280 32) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 173 128) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 386 32) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 40 162) (PairTrie.leaf 465 8)) (PairTrie.node (PairTrie.leaf 251 138) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 147 32) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 360 32) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 93 2) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 307 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 199 130) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 412 8) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 7 32) (PairTrie.leaf 432 138)) (PairTrie.node (PairTrie.leaf 220 160) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 112 136) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 326 8) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 60 34) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 273 130) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 166 0) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 380 160) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 33 136) (PairTrie.leaf 458 34)) (PairTrie.node (PairTrie.leaf 245 40) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 139 34) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 352 138) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 86 40) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 300 128) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 192 2) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 407 32) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 20 162) (PairTrie.leaf 446 8)) (PairTrie.node (PairTrie.leaf 233 10) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 126 40) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 339 34) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 72 130) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 287 32) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 180 128) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 392 10) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 46 40) (PairTrie.leaf 472 130)) (PairTrie.node (PairTrie.leaf 259 2) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 153 136) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 367 8) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 99 130) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 314 128) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 206 32) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 418 34) (PairTrie.leaf 0 0)))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 2 138) (PairTrie.leaf 429 160)) (PairTrie.node (PairTrie.leaf 218 0) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 109 34) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 323 130) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 57 32) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 269 162) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 162 8) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 376 8) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 30 160) (PairTrie.leaf 454 32)) (PairTrie.node (PairTrie.leaf 243 8) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 136 40) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 349 2) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 83 10) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 296 40) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 190 128) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 403 130) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 18 8) (PairTrie.leaf 441 10)) (PairTrie.node (PairTrie.leaf 231 32) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 122 130) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 336 40) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 69 2) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 282 138) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 175 40) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 389 162) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 43 8) (PairTrie.leaf 468 130)) (PairTrie.node (PairTrie.leaf 256 32) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 150 128) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 363 136) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 97 8) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 310 34) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 202 130) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 416 8) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 11 32) (PairTrie.leaf 436 8)) (PairTrie.node (PairTrie.leaf 223 130) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 116 8) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 330 128) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 63 136) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 277 32) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 168 162) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 382 136) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 37 40) (PairTrie.leaf 461 136)) (PairTrie.node (PairTrie.leaf 248 130) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 142 10) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 357 32) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 89 162) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 303 10) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 196 40) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 410 32) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 25 2) (PairTrie.leaf 449 2)) (PairTrie.node (PairTrie.leaf 236 8) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 130 160) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 342 10) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 76 32) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 290 128) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 182 138) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 395 40) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 50 130) (PairTrie.leaf 476 40)) (PairTrie.node (PairTrie.leaf 262 128) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 156 32) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 369 162) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 103 136) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 317 8) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 209 34) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 422 130) (PairTrie.leaf 0 0))))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 1 32) (PairTrie.leaf 427 136)) (PairTrie.node (PairTrie.leaf 215 162) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 106 138) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 322 32) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 55 160) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 267 10) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 161 8) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 374 130) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 28 10) (PairTrie.leaf 454 0)) (PairTrie.node (PairTrie.leaf 242 8) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 135 32) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 348 128) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 82 32) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 294 130) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 188 136) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 401 40) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 16 130) (PairTrie.leaf 441 0)) (PairTrie.node (PairTrie.leaf 229 130) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 120 40) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 334 34) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 68 8) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 281 32) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 174 2) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 387 136) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 43 0) (PairTrie.leaf 466 10)) (PairTrie.node (PairTrie.leaf 254 160) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 148 130) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 361 40) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 94 162) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 307 138) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 201 8) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 413 162) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 8 138) (PairTrie.leaf 435 2)) (PairTrie.node (PairTrie.leaf 222 32) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 114 160) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 327 138) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 62 8) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 275 130) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 166 10) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 382 0) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 35 34) (PairTrie.leaf 460 32)) (PairTrie.node (PairTrie.leaf 247 2) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 141 8) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 355 160) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 88 128) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 301 40) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 193 162) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 408 10) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 23 40) (PairTrie.leaf 447 130)) (PairTrie.node (PairTrie.leaf 235 2) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 128 10) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 341 8) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 74 130) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 288 136) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 181 32) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 394 32) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 48 130) (PairTrie.leaf 474 130)) (PairTrie.node (PairTrie.leaf 260 40) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 155 128) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 368 2) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 101 40) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 315 34) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 207 136) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 420 40) (PairTrie.leaf 0 0)))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 5 160) (PairTrie.leaf 431 32)) (PairTrie.node (PairTrie.leaf 218 10) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 111 32) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 325 128) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 58 10) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 272 8) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 163 162) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 377 138) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 32 32) (PairTrie.leaf 455 138)) (PairTrie.node (PairTrie.leaf 244 32) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 138 8) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 350 40) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 85 2) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 298 130) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 191 8) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 405 160) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 19 2) (PairTrie.leaf 443 162)) (PairTrie.node (PairTrie.leaf 232 32) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 124 130) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 338 8) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 70 40) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 285 34) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 177 138) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 392 0) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 44 160) (PairTrie.leaf 470 40)) (PairTrie.node (PairTrie.leaf 257 130) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 151 40) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 365 130) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 98 128) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 312 40) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 204 160) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 417 8) (PairTrie.leaf 0 0))))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 12 40) (PairTrie.leaf 437 128)) (PairTrie.node (PairTrie.leaf 225 130) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 117 10) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 331 32) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 65 34) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 278 136) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 171 40) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 384 34) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 39 128) (PairTrie.leaf 463 160)) (PairTrie.node (PairTrie.leaf 250 32) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 144 162) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 358 10) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 92 8) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 305 160) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 198 2) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 411 8) (PairTrie.leaf 0 0)))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 26 128) (PairTrie.leaf 450 40)) (PairTrie.node (PairTrie.leaf 237 136) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 132 0) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 344 130) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 77 138) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 291 8) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 185 32) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 397 130) (PairTrie.leaf 0 0))))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 52 8) (PairTrie.leaf 478 2)) (PairTrie.node (PairTrie.leaf 263 162) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 157 130) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 372 40) (PairTrie.leaf 0 0)))) (PairTrie.node (PairTrie.node (PairTrie.node (PairTrie.leaf 105 32) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 318 8) (PairTrie.leaf 0 0))) (PairTrie.node (PairTrie.node (PairTrie.leaf 211 40) (PairTrie.leaf 0 0)) (PairTrie.node (PairTrie.leaf 424 130) (PairTrie.leaf 0 0)))))))))

private def cop2310 (r : ℕ) : ℕ :=
  let p := copTrie.get (r / 8)
  p.1 + popBits p.2 (r % 8)

private lemma copTrie_ok :
    checkPairTrie copTrie isCop2310 8 289 289 0 = true := by
  decide +kernel

private lemma cop2310_eq {r : ℕ} (hr : r ≤ 2310) :
    cop2310 r = ((Finset.Icc 1 r).filter (fun n => isCop2310 n = true)).card := by
  unfold cop2310
  rw [pairTrie_lookup_eq copTrie isCop2310 8 289 (by decide) copTrie_ok (by omega)]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, isCop2310, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hlt, h⟩
    exact ⟨⟨h.1.1.1.1.1, by omega⟩, h⟩
  · rintro ⟨⟨_, hle⟩, h⟩
    exact ⟨by omega, h⟩

private lemma cop2310_2310 : cop2310 2310 = 480 := by decide +kernel

private def phi5 (x : ℕ) : ℕ :=
  (x / 2310) * 480 + cop2310 (x % 2310)

private lemma isCop2310_add_2310 (n : ℕ) (hn : 1 ≤ n) :
    isCop2310 (n + 2310) = isCop2310 n := by
  unfold isCop2310
  have h1 : decide (1 ≤ n + 2310) = true := decide_eq_true (by omega)
  have h2 : decide (1 ≤ n) = true := decide_eq_true hn
  rw [h1, h2]
  have m2 : (n + 2310) % 2 = n % 2 := by omega
  have m3 : (n + 2310) % 3 = n % 3 := by omega
  have m5 : (n + 2310) % 5 = n % 5 := by omega
  have m7 : (n + 2310) % 7 = n % 7 := by omega
  have m11 : (n + 2310) % 11 = n % 11 := by omega
  rw [m2, m3, m5, m7, m11]

private lemma isCop2310_add_mul (y k : ℕ) (hy : 1 ≤ y) :
    isCop2310 (y + 2310 * k) = isCop2310 y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← add_assoc, isCop2310_add_2310 _ (by omega), ih]

private lemma phi5_eq (x : ℕ) :
    phi5 x = ((Finset.Icc 1 x).filter (fun n => isCop2310 n = true)).card := by
  unfold phi5
  have hrem := cop2310_eq (Nat.le_of_lt (Nat.mod_lt x (by decide : 0 < 2310)))
  have hfull := cop2310_eq (le_refl 2310)
  rw [cop2310_2310] at hfull
  suffices ∀ q r : ℕ, r < 2310 →
      q * 480 + cop2310 r = ((Finset.Icc 1 (2310 * q + r)).filter (fun n => isCop2310 n = true)).card by
    have hdiv := Nat.div_add_mod x 2310
    have h := this (x / 2310) (x % 2310) (Nat.mod_lt x (by decide))
    rwa [hdiv] at h
  intro q
  induction q with
  | zero =>
    intro r hr
    simpa using cop2310_eq (Nat.le_of_lt hr)
  | succ q ih =>
    intro r hr
    rw [Nat.succ_mul, add_right_comm, ih r hr, hfull]
    have hdisj : Disjoint
        ((Finset.Icc 1 (2310 * q + r)).filter (fun n => isCop2310 n = true))
        ((Finset.Icc (2310 * q + r + 1) (2310 * (q + 1) + r)).filter (fun n => isCop2310 n = true)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hy1 hy2
      omega
    have hshift :
        ((Finset.Icc 1 2310).filter (fun n => isCop2310 n = true)).card =
        ((Finset.Icc (2310 * q + r + 1) (2310 * (q + 1) + r)).filter (fun n => isCop2310 n = true)).card := by
      apply Finset.card_bij (fun y _ =>
        if y ≤ r then y + 2310 * (q + 1) else y + 2310 * q)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_Icc] at hy ⊢
        split_ifs with hyr
        · exact ⟨⟨by omega, by omega⟩, by rw [isCop2310_add_mul y (q + 1) hy.1.1]; exact hy.2⟩
        · exact ⟨⟨by omega, by omega⟩, by rw [isCop2310_add_mul y q hy.1.1]; exact hy.2⟩
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
        split_ifs at hab <;> omega
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_Icc] at hz
        by_cases hzr : z ≤ 2310 * (q + 1)
        · refine ⟨z - 2310 * q, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have h1 := isCop2310_add_mul (z - 2310 * q) q (by omega)
            have h2 : z - 2310 * q + 2310 * q = z := Nat.sub_add_cancel (by omega)
            rw [h2] at h1
            rw [← h1]; exact hz.2
          · rw [if_neg (by omega)]
            exact Nat.sub_add_cancel (by omega)
        · refine ⟨z - 2310 * (q + 1), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have h1 := isCop2310_add_mul (z - 2310 * (q + 1)) (q + 1) (by omega)
            have h2 : z - 2310 * (q + 1) + 2310 * (q + 1) = z := Nat.sub_add_cancel (by omega)
            rw [h2] at h1
            rw [← h1]; exact hz.2
          · rw [if_pos (by omega)]
            exact Nat.sub_add_cancel (by omega)
    rw [hshift, ← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext z
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨h1, by omega⟩, h3⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hle : z ≤ 2310 * q + r
      · exact Or.inl ⟨⟨h1, hle⟩, h3⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩

private def primeTrie : NatTrie := NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 2) (NatTrie.leaf 1621)) (NatTrie.node (NatTrie.leaf 727) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 313) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1171) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 137) (NatTrie.leaf 1879)) (NatTrie.node (NatTrie.leaf 947) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 509) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1427) (NatTrie.leaf 0))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 59) (NatTrie.leaf 1753)) (NatTrie.node (NatTrie.leaf 829) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 419) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1289) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 227) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1051) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 617) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1523) (NatTrie.leaf 0)))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 23) (NatTrie.leaf 1697)) (NatTrie.node (NatTrie.leaf 773) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 367) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1229) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 179) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1009) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 571) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1471) (NatTrie.leaf 0))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 97) (NatTrie.leaf 1823)) (NatTrie.node (NatTrie.leaf 883) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 461) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1327) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 269) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1103) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 661) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1579) (NatTrie.leaf 0))))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 11) (NatTrie.leaf 1663)) (NatTrie.node (NatTrie.leaf 751) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 347) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1201) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 157) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 977) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 547) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1447) (NatTrie.leaf 0))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 73) (NatTrie.leaf 1787)) (NatTrie.node (NatTrie.leaf 859) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 439) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1303) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 241) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1087) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 643) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1553) (NatTrie.leaf 0)))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 41) (NatTrie.leaf 1723)) (NatTrie.node (NatTrie.leaf 811) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 389) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1259) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 197) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1031) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 599) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1489) (NatTrie.leaf 0))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 109) (NatTrie.leaf 1867)) (NatTrie.node (NatTrie.leaf 919) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 487) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1381) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 283) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1129) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 691) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1607) (NatTrie.leaf 0)))))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 5) (NatTrie.leaf 1637)) (NatTrie.node (NatTrie.leaf 739) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 331) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1187) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 149) (NatTrie.leaf 1901)) (NatTrie.node (NatTrie.leaf 967) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 523) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1433) (NatTrie.leaf 0))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 67) (NatTrie.leaf 1777)) (NatTrie.node (NatTrie.leaf 853) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 431) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1297) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 233) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1063) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 631) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1543) (NatTrie.leaf 0)))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 31) (NatTrie.leaf 1709)) (NatTrie.node (NatTrie.leaf 797) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 379) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1237) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 191) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1019) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 587) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1483) (NatTrie.leaf 0))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 103) (NatTrie.leaf 1847)) (NatTrie.node (NatTrie.leaf 907) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 467) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1367) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 277) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1117) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 677) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1597) (NatTrie.leaf 0))))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 17) (NatTrie.leaf 1669)) (NatTrie.node (NatTrie.leaf 761) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 353) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1217) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 167) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 991) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 563) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1453) (NatTrie.leaf 0))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 83) (NatTrie.leaf 1801)) (NatTrie.node (NatTrie.leaf 877) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 449) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1319) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 257) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1093) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 653) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1567) (NatTrie.leaf 0)))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 47) (NatTrie.leaf 1741)) (NatTrie.node (NatTrie.leaf 823) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 401) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1279) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 211) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1039) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 607) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1499) (NatTrie.leaf 0))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 127) (NatTrie.leaf 1873)) (NatTrie.node (NatTrie.leaf 937) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 499) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1409) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 307) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1153) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 709) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1613) (NatTrie.leaf 0))))))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 3) (NatTrie.leaf 1627)) (NatTrie.node (NatTrie.leaf 733) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 317) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1181) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 139) (NatTrie.leaf 1889)) (NatTrie.node (NatTrie.leaf 953) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 521) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1429) (NatTrie.leaf 0))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 61) (NatTrie.leaf 1759)) (NatTrie.node (NatTrie.leaf 839) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 421) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1291) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 229) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1061) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 619) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1531) (NatTrie.leaf 0)))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 29) (NatTrie.leaf 1699)) (NatTrie.node (NatTrie.leaf 787) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 373) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1231) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 181) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1013) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 577) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1481) (NatTrie.leaf 0))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 101) (NatTrie.leaf 1831)) (NatTrie.node (NatTrie.leaf 887) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 463) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1361) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 271) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1109) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 673) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1583) (NatTrie.leaf 0))))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 13) (NatTrie.leaf 1667)) (NatTrie.node (NatTrie.leaf 757) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 349) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1213) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 163) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 983) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 557) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1451) (NatTrie.leaf 0))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 79) (NatTrie.leaf 1789)) (NatTrie.node (NatTrie.leaf 863) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 443) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1307) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 251) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1091) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 647) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1559) (NatTrie.leaf 0)))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 43) (NatTrie.leaf 1733)) (NatTrie.node (NatTrie.leaf 821) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 397) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1277) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 199) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1033) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 601) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1493) (NatTrie.leaf 0))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 113) (NatTrie.leaf 1871)) (NatTrie.node (NatTrie.leaf 929) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 491) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1399) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 293) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1151) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 701) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1609) (NatTrie.leaf 0)))))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 7) (NatTrie.leaf 1657)) (NatTrie.node (NatTrie.leaf 743) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 337) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1193) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 151) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 971) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 541) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1439) (NatTrie.leaf 0))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 71) (NatTrie.leaf 1783)) (NatTrie.node (NatTrie.leaf 857) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 433) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1301) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 239) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1069) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 641) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1549) (NatTrie.leaf 0)))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 37) (NatTrie.leaf 1721)) (NatTrie.node (NatTrie.leaf 809) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 383) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1249) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 193) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1021) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 593) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1487) (NatTrie.leaf 0))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 107) (NatTrie.leaf 1861)) (NatTrie.node (NatTrie.leaf 911) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 479) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1373) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 281) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1123) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 683) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1601) (NatTrie.leaf 0))))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 19) (NatTrie.leaf 1693)) (NatTrie.node (NatTrie.leaf 769) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 359) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1223) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 173) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 997) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 569) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1459) (NatTrie.leaf 0))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 89) (NatTrie.leaf 1811)) (NatTrie.node (NatTrie.leaf 881) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 457) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1321) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 263) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1097) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 659) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1571) (NatTrie.leaf 0)))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 53) (NatTrie.leaf 1747)) (NatTrie.node (NatTrie.leaf 827) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 409) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1283) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 223) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1049) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 613) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1511) (NatTrie.leaf 0))))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 131) (NatTrie.leaf 1877)) (NatTrie.node (NatTrie.leaf 941) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 503) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1423) (NatTrie.leaf 0)))) (NatTrie.node (NatTrie.node (NatTrie.node (NatTrie.leaf 311) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1163) (NatTrie.leaf 0))) (NatTrie.node (NatTrie.node (NatTrie.leaf 719) (NatTrie.leaf 0)) (NatTrie.node (NatTrie.leaf 1619) (NatTrie.leaf 0)))))))))

private def primeAt (i : ℕ) : ℕ := primeTrie.get i

private lemma primes291_ok :
    (List.range 291).all (fun i => isPrimeSmall (primeAt i) && decide (primeAt i ≤ 1901)) = true ∧
    (List.range 290).all (fun i => decide (primeAt i < primeAt (i + 1))) = true ∧
    smallPi (primeAt 290) = 291 ∧
    primeAt 0 = 2 ∧ primeAt 1 = 3 ∧ primeAt 2 = 5 ∧ primeAt 3 = 7 ∧ primeAt 4 = 11 ∧
    primeAt 35 = 151 := by
  decide +kernel

private lemma primeAt_prime {i : ℕ} (hi : i < 291) : (primeAt i).Prime := by
  have h := List.all_eq_true.mp primes291_ok.1 i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact (isPrimeSmall_iff (by omega)).mp h.1

private lemma primeAt_le_1901 {i : ℕ} (hi : i < 291) : primeAt i ≤ 1901 := by
  have h := List.all_eq_true.mp primes291_ok.1 i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

private lemma primeAt_strictMono {i j : ℕ} (hij : i < j) (hj : j < 291) :
    primeAt i < primeAt j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep : primeAt j < primeAt (j + 1) :=
      decide_eq_true_eq.mp (List.all_eq_true.mp primes291_ok.2.1 j (List.mem_range.mpr (by omega)))
    by_cases h : i = j
    · subst h; exact hstep
    · exact lt_trans (ih (by omega) (by omega)) hstep

private lemma primeAt_image_eq_primesLE :
    (Finset.range 291).image primeAt = Nat.primesLE (primeAt 290) := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    rw [Finset.mem_range] at hi
    rw [Nat.primesLE, Nat.mem_primesBelow]
    refine ⟨?_, primeAt_prime hi⟩
    by_cases h290 : i = 290
    · subst h290; omega
    · have := primeAt_strictMono (show i < 290 by omega) (by omega)
      omega
  · rw [Finset.card_image_of_injOn]
    · rw [Finset.card_range, card_primesLE_eq_primeCounting,
        ← smallPi_eq (by have := primeAt_le_1901 (by omega : 290 < 291); omega),
        primes291_ok.2.2.1]
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact ne_of_lt (primeAt_strictMono h hb) hab
      · exact ne_of_gt (primeAt_strictMono h ha) hab

private lemma prime_lt_primeAt_iff {k p : ℕ} (hk : k < 291) (hp : p.Prime) :
    p < primeAt k ↔ ∃ i < k, p = primeAt i := by
  constructor
  · intro hlt
    have hle : p ≤ primeAt 290 := by
      by_cases hk290 : k = 290
      · subst hk290; omega
      · have := primeAt_strictMono (show k < 290 by omega) (by omega)
        omega
    have hmem : p ∈ (Finset.range 291).image primeAt := by
      rw [primeAt_image_eq_primesLE, Nat.primesLE, Nat.mem_primesBelow]
      exact ⟨by omega, hp⟩
    rw [Finset.mem_image] at hmem
    obtain ⟨i, hi, rfl⟩ := hmem
    rw [Finset.mem_range] at hi
    refine ⟨i, ?_, rfl⟩
    by_contra hge
    have hki : k ≤ i := by omega
    rcases eq_or_lt_of_le hki with rfl | hlt'
    · omega
    · exact absurd hlt (not_lt_of_gt (primeAt_strictMono hlt' hi))
  · rintro ⟨i, hik, rfl⟩
    exact primeAt_strictMono hik hk

private lemma primeCounting_primeAt_pred {k : ℕ} (hk0 : 0 < k) (hk : k ≤ 291) :
    Nat.primeCounting (primeAt (k - 1)) = k := by
  rw [← card_primesLE_eq_primeCounting, Nat.primesLE]
  have heq : Nat.primesBelow (primeAt (k - 1) + 1) = (Finset.range k).image primeAt := by
    ext p
    simp only [Nat.mem_primesBelow, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hp⟩
      have hmem : p ∈ (Finset.range 291).image primeAt := by
        rw [primeAt_image_eq_primesLE, Nat.primesLE, Nat.mem_primesBelow]
        have hle : primeAt (k - 1) ≤ primeAt 290 := by
          by_cases h : k - 1 = 290
          · rw [h]
          · exact le_of_lt (primeAt_strictMono (by omega) (by omega))
        exact ⟨by omega, hp⟩
      rw [Finset.mem_image] at hmem
      obtain ⟨i, hi, rfl⟩ := hmem
      rw [Finset.mem_range] at hi
      refine ⟨i, ?_, rfl⟩
      by_contra hge
      have := primeAt_strictMono (show k - 1 < i by omega) hi
      omega
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, primeAt_prime (by omega)⟩
      by_cases h : i = k - 1
      · rw [h]; omega
      · have := primeAt_strictMono (show i < k - 1 by omega) (by omega)
        omega
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_range] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact ne_of_lt (primeAt_strictMono h (by omega)) hab
  · exact ne_of_gt (primeAt_strictMono h (by omega)) hab

private def roughSet (x k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).filter (fun n => ∀ i < k, ¬ primeAt i ∣ n)

private lemma roughSet_5 (x : ℕ) :
    (roughSet x 5).card = phi5 x := by
  rw [phi5_eq]
  congr 1
  ext n
  simp only [roughSet, Finset.mem_filter, Finset.mem_Icc, isCop2310, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq]
  have h0 := primes291_ok.2.2.2.1
  have h1 := primes291_ok.2.2.2.2.1
  have h2 := primes291_ok.2.2.2.2.2.1
  have h3 := primes291_ok.2.2.2.2.2.2.1
  have h4 := primes291_ok.2.2.2.2.2.2.2.1
  constructor
  · rintro ⟨⟨hn1, hnx⟩, hall⟩
    refine ⟨⟨hn1, hnx⟩, ⟨⟨⟨⟨⟨hn1, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · intro hm; exact hall 0 (by omega) (h0 ▸ Nat.dvd_of_mod_eq_zero hm)
    · intro hm; exact hall 1 (by omega) (h1 ▸ Nat.dvd_of_mod_eq_zero hm)
    · intro hm; exact hall 2 (by omega) (h2 ▸ Nat.dvd_of_mod_eq_zero hm)
    · intro hm; exact hall 3 (by omega) (h3 ▸ Nat.dvd_of_mod_eq_zero hm)
    · intro hm; exact hall 4 (by omega) (h4 ▸ Nat.dvd_of_mod_eq_zero hm)
  · rintro ⟨⟨hn1, hnx⟩, ⟨⟨⟨⟨⟨_, m2⟩, m3⟩, m5⟩, m7⟩, m11⟩⟩
    refine ⟨⟨hn1, hnx⟩, fun i hi hd => ?_⟩
    interval_cases i
    · exact m2 (Nat.mod_eq_zero_of_dvd (h0 ▸ hd))
    · exact m3 (Nat.mod_eq_zero_of_dvd (h1 ▸ hd))
    · exact m5 (Nat.mod_eq_zero_of_dvd (h2 ▸ hd))
    · exact m7 (Nat.mod_eq_zero_of_dvd (h3 ▸ hd))
    · exact m11 (Nat.mod_eq_zero_of_dvd (h4 ▸ hd))

private lemma roughSet_succ (x k : ℕ) (hk : k < 291) :
    (roughSet x (k + 1)).card = (roughSet x k).card - (roughSet (x / primeAt k) k).card := by
  set p := primeAt k
  have hp : p.Prime := primeAt_prime hk
  have hsub : (roughSet (x / p) k).image (p * ·) ⊆ roughSet x k := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    simp only [roughSet, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    refine ⟨⟨by have := hp.pos; nlinarith, (by rw [mul_comm]; exact Nat.mul_le_of_le_div p m x hm.1.2)⟩, fun i hi hd => ?_⟩
    rcases (primeAt_prime (by omega)).dvd_mul.mp hd with hdp | hdm
    · have hne : primeAt i ≠ p := ne_of_lt (primeAt_strictMono hi hk)
      rcases hp.eq_one_or_self_of_dvd _ hdp with h1 | h2
      · exact (primeAt_prime (by omega)).ne_one h1
      · exact hne h2
    · exact hm.2 i hi hdm
  have heq : roughSet x (k + 1) = roughSet x k \ (roughSet (x / p) k).image (p * ·) := by
    ext n
    simp only [roughSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnx⟩, hall⟩
      refine ⟨⟨⟨hn1, hnx⟩, fun i hi => hall i (by omega)⟩, ?_⟩
      rintro ⟨m, _, rfl⟩
      exact hall k (by omega) (dvd_mul_right p m)
    · rintro ⟨⟨⟨hn1, hnx⟩, hall⟩, hnot⟩
      refine ⟨⟨hn1, hnx⟩, fun i hi hd => ?_⟩
      by_cases hik : i < k
      · exact hall i hik hd
      · have hik' : i = k := by omega
        subst hik'
        obtain ⟨m, rfl⟩ := hd
        apply hnot
        refine ⟨m, ⟨⟨?_, Nat.le_div_iff_mul_le hp.pos |>.mpr (by rw [mul_comm]; exact hnx)⟩, fun j hj hjm => ?_⟩, rfl⟩
        · by_contra h0
          have hm0 : m = 0 := by omega
          subst hm0; omega
        · exact hall j hj (dvd_mul_of_dvd_right hjm p)
  rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne_zero)]

private def phiAux (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 =>
    if x == 0 then 0
    else if k + 1 == 5 then phi5 x
    else
      let pk := primeAt k
      if x < pk then 1
      else if x < pk * pk then 1 + (smallPi x - (k + 1))
      else phiAux x k - phiAux (x / pk) k

private lemma roughSet_card_lt_prime {x k : ℕ} (hx : 0 < x) (hk : k < 291) (hlt : x < primeAt k) :
    (roughSet x (k + 1)).card = 1 := by
  have heq : roughSet x (k + 1) = {1} := by
    ext n
    simp only [roughSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hn1, hnx⟩, hall⟩
      by_contra hne1
      have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_lt : n.minFac < primeAt k := lt_of_le_of_lt (Nat.minFac_le (by omega)) (by omega)
      obtain ⟨i, hik, hi_eq⟩ := (prime_lt_primeAt_iff hk hmf_p).mp hmf_lt
      exact hall i (by omega) (hi_eq ▸ Nat.minFac_dvd n)
    · rintro rfl
      refine ⟨⟨le_rfl, hx⟩, fun i hi hd => (primeAt_prime (by omega)).ne_one (Nat.eq_one_of_dvd_one hd)⟩
  rw [heq, Finset.card_singleton]

private lemma roughSet_card_lt_sq {x k : ℕ} (hx : 0 < x) (hk : k < 291)
    (hge : primeAt k ≤ x) (hlt : x < primeAt k * primeAt k) :
    (roughSet x (k + 1)).card = 1 + (Nat.primeCounting x - (k + 1)) := by
  have hdisj : Disjoint ({1} : Finset ℕ) (Nat.primesLE x \ Nat.primesLE (primeAt k)) := by
    rw [Finset.disjoint_singleton_left]
    simp [Nat.primesLE, Nat.mem_primesBelow, Nat.not_prime_one]
  have heq : roughSet x (k + 1) = ({1} : Finset ℕ) ∪ (Nat.primesLE x \ Nat.primesLE (primeAt k)) := by
    ext n
    simp only [roughSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_Icc, Nat.primesLE, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨hn1, hnx⟩, hall⟩
      by_cases h1 : n = 1
      · exact Or.inl h1
      · right
        have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hmf_gt : primeAt k < n.minFac := by
          by_contra hle
          have hle' : n.minFac ≤ primeAt k := by omega
          rcases eq_or_lt_of_le hle' with he | hlt'
          · exact hall k (by omega) (he ▸ Nat.minFac_dvd n)
          · obtain ⟨i, hi, hie⟩ := (prime_lt_primeAt_iff hk hmf_p).mp hlt'
            exact hall i (by omega) (hie ▸ Nat.minFac_dvd n)
        have hnp : n.Prime := by
          by_contra hnp'
          have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp'
          nlinarith
        have hngt : primeAt k < n := by
          have : n.minFac = n := hnp.minFac_eq
          omega
        exact ⟨⟨by omega, hnp⟩, fun h => by omega⟩
    · rintro (rfl | ⟨⟨hnx, hnp⟩, hnot⟩)
      · exact ⟨⟨le_rfl, hx⟩, fun i hi hd => (primeAt_prime (by omega)).ne_one (Nat.eq_one_of_dvd_one hd)⟩
      · have hngt : primeAt k < n := by
          by_contra hle
          exact hnot ⟨by omega, hnp⟩
        refine ⟨⟨hnp.pos, by omega⟩, fun i hi hd => ?_⟩
        rcases hnp.eq_one_or_self_of_dvd _ hd with h1 | h2
        · exact (primeAt_prime (by omega)).ne_one h1
        · have hle : primeAt i ≤ primeAt k := by
            by_cases hik : i = k
            · rw [hik]
            · exact le_of_lt (primeAt_strictMono (by omega) hk)
          omega
  have hsub : Nat.primesLE (primeAt k) ⊆ Nat.primesLE x := by
    intro p hp
    simp only [Nat.primesLE, Nat.mem_primesBelow] at hp ⊢
    exact ⟨by omega, hp.2⟩
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
    Finset.card_sdiff_of_subset hsub]
  have hc1 : (Nat.primesLE x).card = Nat.primeCounting x := card_primesLE_eq_primeCounting x
  have hc2 : (Nat.primesLE (primeAt k)).card = k + 1 := by
    rw [card_primesLE_eq_primeCounting]
    simpa using primeCounting_primeAt_pred (show 0 < k + 1 by omega) (by omega)
  rw [hc1, hc2]

private lemma phiAux_eq (k : ℕ) (hk : k ≤ 36) :
    ∀ x : ℕ, phiAux x k = (roughSet x k).card := by
  induction k with
  | zero =>
    intro x
    simp [phiAux, roughSet]
  | succ k ih =>
    intro x
    unfold phiAux
    by_cases hx0 : x = 0
    · subst hx0; simp [roughSet]
    · simp only [beq_iff_eq, hx0, ite_false]
      by_cases hk5 : k + 1 = 5
      · simp only [hk5, ite_true]
        exact (roughSet_5 x).symm
      · simp only [hk5, ite_false]
        by_cases hlt : x < primeAt k
        · simp only [hlt, ite_true]
          exact (roughSet_card_lt_prime (by omega) (by omega) hlt).symm
        · simp only [hlt, ite_false]
          by_cases hsq : x < primeAt k * primeAt k
          · simp only [hsq, ite_true]
            have hpk151 : primeAt k ≤ 151 := by
              by_cases h35 : k = 35
              · rw [h35, primes291_ok.2.2.2.2.2.2.2.2]
              · have := primeAt_strictMono (show k < 35 by omega) (by omega)
                rw [primes291_ok.2.2.2.2.2.2.2.2] at this
                omega
            have hxsm : x ≤ 25599 := by nlinarith
            rw [smallPi_eq hxsm]
            exact (roughSet_card_lt_sq (by omega) (by omega) (by omega) hsq).symm
          · simp only [hsq, ite_false]
            rw [ih (by omega) x, ih (by omega) (x / primeAt k), roughSet_succ x k (by omega)]

private def p2Sum (x a : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 =>
    let i := a + len
    (smallPi (x / primeAt i) - i) + p2Sum x a len

private lemma p2Sum_eq (x a len : ℕ) :
    p2Sum x a len = ∑ i ∈ Finset.Ico a (a + len), (smallPi (x / primeAt i) - i) := by
  induction len with
  | zero => simp [p2Sum]
  | succ len ih =>
    rw [p2Sum, ih, show a + (len + 1) = (a + len) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    ring

private lemma minFac_mul_eq_left {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    (p * q).minFac = p := by
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  · have hne1 : p * q ≠ 1 := by have := hp.two_le; have := hq.two_le; nlinarith
    have hmfp : (p * q).minFac.Prime := Nat.minFac_prime hne1
    rcases hmfp.dvd_mul.mp (Nat.minFac_dvd (p * q)) with h1 | h2
    · rcases hp.eq_one_or_self_of_dvd _ h1 with ha | hb
      · exact absurd ha hmfp.ne_one
      · omega
    · rcases hq.eq_one_or_self_of_dvd _ h2 with ha | hb
      · exact absurd ha hmfp.ne_one
      · omega

private def meisselS3 (x a b : ℕ) : Finset ℕ :=
  (Finset.Ico a b).biUnion (fun i =>
    (Nat.primesLE (x / primeAt i) \ Nat.primesLE (primeAt (i - 1))).image (primeAt i * ·))

private lemma meisselS3_card {x a b : ℕ}
    (ha5 : 5 ≤ a) (hab : a ≤ b) (hb290 : b ≤ 290)
    (hb_lo : primeAt (b - 1) * primeAt (b - 1) ≤ x)
    (hdiv_sm : x / primeAt a ≤ 25599) :
    (meisselS3 x a b).card = p2Sum x a (b - a) := by
  unfold meisselS3
  rw [p2Sum_eq, show a + (b - a) = b by omega]
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hpi := primeAt_prime (show i < 291 by omega)
    rw [Finset.card_image_of_injective _ (mul_right_injective₀ hpi.ne_zero)]
    have hdiv_ge : primeAt (i - 1) ≤ x / primeAt i := by
      have h1 : primeAt i ≤ primeAt (b - 1) := by
        by_cases h : i = b - 1
        · rw [h]
        · exact le_of_lt (primeAt_strictMono (by omega) (by omega))
      have h2 : primeAt (i - 1) < primeAt i := primeAt_strictMono (by omega) (by omega)
      exact (Nat.le_div_iff_mul_le hpi.pos).mpr (by nlinarith)
    have hsub : Nat.primesLE (primeAt (i - 1)) ⊆ Nat.primesLE (x / primeAt i) := by
      intro p hp
      simp only [Nat.primesLE, Nat.mem_primesBelow] at hp ⊢
      exact ⟨by omega, hp.2⟩
    rw [Finset.card_sdiff_of_subset hsub]
    have hdiv_le_sm : x / primeAt i ≤ 25599 := by
      have hpa_le : primeAt a ≤ primeAt i := by
        by_cases h : a = i
        · rw [h]
        · exact le_of_lt (primeAt_strictMono (by omega) (by omega))
      exact le_trans (Nat.div_le_div_left hpa_le (primeAt_prime (by omega)).pos) hdiv_sm
    have hc1 : (Nat.primesLE (x / primeAt i)).card = smallPi (x / primeAt i) := by
      rw [smallPi_eq hdiv_le_sm, card_primesLE_eq_primeCounting]
    have hc2 : (Nat.primesLE (primeAt (i - 1))).card = i := by
      rw [card_primesLE_eq_primeCounting]
      exact primeCounting_primeAt_pred (by omega) (by omega)
    rw [hc1, hc2]
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Ico] at hi hj
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hni hnj
    simp only [Finset.mem_image, Finset.mem_sdiff, Nat.primesLE, Nat.mem_primesBelow] at hni hnj
    obtain ⟨q1, ⟨⟨_, hq1p⟩, hq1gt⟩, rfl⟩ := hni
    obtain ⟨q2, ⟨⟨_, hq2p⟩, hq2gt⟩, heq⟩ := hnj
    have hpi := primeAt_prime (show i < 291 by omega)
    have hpj := primeAt_prime (show j < 291 by omega)
    have hq1_ge : primeAt i ≤ q1 := by
      by_contra hlt
      obtain ⟨r, hr, rfl⟩ := (prime_lt_primeAt_iff (k := i) (by omega) hq1p).mp (by omega)
      have hle : primeAt r ≤ primeAt (i - 1) := by
        by_cases h : r = i - 1
        · rw [h]
        · exact le_of_lt (primeAt_strictMono (by omega) (by omega))
      exact hq1gt ⟨by omega, hq1p⟩
    have hq2_ge : primeAt j ≤ q2 := by
      by_contra hlt
      obtain ⟨r, hr, rfl⟩ := (prime_lt_primeAt_iff (k := j) (by omega) hq2p).mp (by omega)
      have hle : primeAt r ≤ primeAt (j - 1) := by
        by_cases h : r = j - 1
        · rw [h]
        · exact le_of_lt (primeAt_strictMono (by omega) (by omega))
      exact hq2gt ⟨by omega, hq2p⟩
    have hmf1 := minFac_mul_eq_left hpi hq1p hq1_ge
    have hmf2 := minFac_mul_eq_left hpj hq2p hq2_ge
    have hpeq : primeAt i = primeAt j := by rw [← hmf1, ← heq, hmf2]
    rcases lt_or_gt_of_ne hij with h | h
    · exact ne_of_lt (primeAt_strictMono h (by omega)) hpeq
    · exact ne_of_gt (primeAt_strictMono h (by omega)) hpeq

private lemma meissel_eq {x a b : ℕ}
    (ha5 : 5 ≤ a) (ha36 : a ≤ 36) (hab : a ≤ b) (hb290 : b ≤ 290)
    (hcube : x < primeAt a * primeAt a * primeAt a)
    (hb_lo : primeAt (b - 1) * primeAt (b - 1) ≤ x)
    (hb_hi : x < primeAt b * primeAt b)
    (hdiv_sm : x / primeAt a ≤ 25599) :
    Nat.primeCounting x = phiAux x a + a - 1 - p2Sum x a (b - a) := by
  have hx_pos : 0 < x := by
    have := (primeAt_prime (show b - 1 < 291 by omega)).pos
    nlinarith
  have hpa_le_x : primeAt (a - 1) ≤ x := by
    have h1 : primeAt (a - 1) ≤ primeAt (b - 1) := by
      by_cases h : a - 1 = b - 1
      · rw [h]
      · exact le_of_lt (primeAt_strictMono (by omega) (by omega))
    have := (primeAt_prime (show b - 1 < 291 by omega)).two_le
    nlinarith
  -- Partition roughSet x a into {1}, primes > primeAt (a-1), and semiprimes p_i * q (a <= i < b, p_i <= q <= x/p_i)
  set S1 : Finset ℕ := {1}
  set S2 : Finset ℕ := Nat.primesLE x \ Nat.primesLE (primeAt (a - 1))
  set S3 : Finset ℕ := meisselS3 x a b
  have hpart : roughSet x a = S1 ∪ (S2 ∪ S3) := by
    ext n
    simp only [roughSet, S1, S2, S3, meisselS3, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
      Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc,
      Nat.primesLE, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨hn1, hnx⟩, hall⟩
      by_cases h1 : n = 1
      · exact Or.inl h1
      · right
        have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hmf_ge : primeAt a ≤ n.minFac := by
          by_contra hlt
          obtain ⟨i, hi, hie⟩ := (prime_lt_primeAt_iff (k := a) (by omega) hmf_p).mp (by omega)
          exact hall i hi (hie ▸ Nat.minFac_dvd n)
        by_cases hnp : n.Prime
        · left
          have hngt : primeAt (a - 1) < n := by
            have := primeAt_strictMono (show a - 1 < a by omega) (by omega)
            have : n.minFac = n := hnp.minFac_eq
            omega
          exact ⟨⟨by omega, hnp⟩, fun h => by omega⟩
        · right
          have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
          have hmf_lt_b : n.minFac < primeAt b := by
            by_contra hge
            have : primeAt b ≤ n.minFac := by omega
            nlinarith
          obtain ⟨i, hib, hi_eq⟩ := (prime_lt_primeAt_iff (by omega) hmf_p).mp hmf_lt_b
          have hia : a ≤ i := by
            by_contra hlt
            have := primeAt_strictMono (show i < a by omega) (by omega)
            omega
          set q := n / n.minFac
          have hnq : n.minFac * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
          have hq_ge : n.minFac ≤ q := by
            by_contra hlt
            nlinarith
          have hq_pos : 0 < q := by have := hmf_p.pos; omega
          have hq_ne1 : q ≠ 1 := by have := hmf_p.two_le; omega
          have hq_prime : q.Prime := by
            by_contra hq_np
            have hqmf_p : q.minFac.Prime := Nat.minFac_prime hq_ne1
            have hqmf_dvd_n : q.minFac ∣ n := dvd_trans (Nat.minFac_dvd q) ⟨n.minFac, by rw [mul_comm, hnq]⟩
            have hqmf_ge : n.minFac ≤ q.minFac := Nat.minFac_le_of_dvd hqmf_p.two_le hqmf_dvd_n
            have hqsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self hq_pos hq_np
            have hpa2 : primeAt a * primeAt a ≤ q.minFac * q.minFac :=
              Nat.mul_le_mul (by omega) (by omega)
            have hqsq' : q.minFac * q.minFac ≤ q := by simpa [sq] using hqsq
            have hpa3 : primeAt a * primeAt a * primeAt a ≤ n.minFac * q := by
              calc primeAt a * primeAt a * primeAt a
                  = primeAt a * (primeAt a * primeAt a) := by ring
                _ ≤ n.minFac * q := Nat.mul_le_mul hmf_ge (le_trans hpa2 hqsq')
            omega
          refine ⟨i, ⟨hia, hib⟩, q, ⟨⟨?_, hq_prime⟩, ?_⟩, ?_⟩
          · have : q ≤ x / primeAt i := (Nat.le_div_iff_mul_le (primeAt_prime (show i < 291 by omega)).pos).mpr (by rw [mul_comm, ← hi_eq, hnq]; exact hnx)
            omega
          · rintro ⟨hqle, _⟩
            have := primeAt_strictMono (show i - 1 < i by omega) (by omega)
            omega
          · rw [← hi_eq, hnq]
    · rintro (rfl | ⟨⟨hnx, hnp⟩, hnot⟩ | ⟨i, ⟨hia, hib⟩, q, ⟨⟨hqle, hqp⟩, hqnot⟩, rfl⟩)
      · exact ⟨⟨le_rfl, hx_pos⟩, fun j hj hd => (primeAt_prime (by omega)).ne_one (Nat.eq_one_of_dvd_one hd)⟩
      · have hngt : primeAt (a - 1) < n := by by_contra hle; exact hnot ⟨by omega, hnp⟩
        refine ⟨⟨hnp.pos, by omega⟩, fun j hj hd => ?_⟩
        rcases hnp.eq_one_or_self_of_dvd _ hd with h1 | h2
        · exact (primeAt_prime (by omega)).ne_one h1
        · have hle : primeAt j ≤ primeAt (a - 1) := by
            by_cases h : j = a - 1
            · rw [h]
            · exact le_of_lt (primeAt_strictMono (by omega) (by omega))
          omega
      · have hpi := primeAt_prime (show i < 291 by omega)
        have hqgt : primeAt (i - 1) < q := by by_contra hle; exact hqnot ⟨by omega, hqp⟩
        have hmul_le : primeAt i * q ≤ x := by rw [mul_comm]; exact Nat.mul_le_of_le_div (primeAt i) q x (by omega)
        refine ⟨⟨by have := hpi.pos; have := hqp.pos; nlinarith, hmul_le⟩, fun j hj hd => ?_⟩
        have hjlt : primeAt j < primeAt i := primeAt_strictMono (by omega) (by omega)
        have hjle : primeAt j ≤ primeAt (i - 1) := by
          by_cases h : j = i - 1
          · rw [h]
          · exact le_of_lt (primeAt_strictMono (by omega) (by omega))
        rcases (primeAt_prime (by omega)).dvd_mul.mp hd with hd1 | hd2
        · rcases hpi.eq_one_or_self_of_dvd _ hd1 with h1 | h2
          · exact (primeAt_prime (by omega)).ne_one h1
          · omega
        · rcases hqp.eq_one_or_self_of_dvd _ hd2 with h1 | h2
          · exact (primeAt_prime (by omega)).ne_one h1
          · omega
  have hd1 : Disjoint S1 (S2 ∪ S3) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_union]
    rintro (h2 | h3)
    · simp only [S2, Finset.mem_sdiff, Nat.primesLE, Nat.mem_primesBelow] at h2
      exact Nat.not_prime_one h2.1.2
    · simp only [S3, meisselS3, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image, Finset.mem_sdiff,
        Nat.primesLE, Nat.mem_primesBelow] at h3
      obtain ⟨i, ⟨hia, hib⟩, q, ⟨⟨_, hqp⟩, _⟩, heq1⟩ := h3
      have := (primeAt_prime (show i < 291 by omega)).two_le
      have := hqp.two_le
      nlinarith
  have hd2 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro n h2 h3
    simp only [S2, Finset.mem_sdiff, Nat.primesLE, Nat.mem_primesBelow] at h2
    simp only [S3, meisselS3, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image, Finset.mem_sdiff,
      Nat.primesLE, Nat.mem_primesBelow] at h3
    obtain ⟨i, ⟨hia, hib⟩, q, ⟨⟨_, hqp⟩, _⟩, rfl⟩ := h3
    have hpi := primeAt_prime (show i < 291 by omega)
    rcases h2.1.2.eq_one_or_self_of_dvd (primeAt i) (dvd_mul_right _ _) with h1 | h2'
    · exact hpi.ne_one h1
    · have := hqp.two_le; have := hpi.pos; nlinarith
  have hcard_S2 : S2.card = Nat.primeCounting x - a := by
    have hsub : Nat.primesLE (primeAt (a - 1)) ⊆ Nat.primesLE x := by
      intro p hp
      simp only [Nat.primesLE, Nat.mem_primesBelow] at hp ⊢
      exact ⟨by omega, hp.2⟩
    rw [Finset.card_sdiff_of_subset hsub]
    have hc1 : (Nat.primesLE x).card = Nat.primeCounting x := card_primesLE_eq_primeCounting x
    have hc2 : (Nat.primesLE (primeAt (a - 1))).card = a := by
      rw [card_primesLE_eq_primeCounting]
      exact primeCounting_primeAt_pred (by omega) (by omega)
    rw [hc1, hc2]
  have hcard_S3 : S3.card = p2Sum x a (b - a) := meisselS3_card ha5 hab hb290 hb_lo hdiv_sm
  have hpi_ge_a : a ≤ Nat.primeCounting x := by
    rw [← primeCounting_primeAt_pred (k := a) (by omega) (by omega)]
    exact Nat.monotone_primeCounting hpa_le_x
  have htot : (roughSet x a).card = 1 + (Nat.primeCounting x - a) + p2Sum x a (b - a) := by
    rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_singleton, hcard_S2, hcard_S3, add_assoc]
  rw [phiAux_eq a ha36 x, htot]
  omega

private def exp32Num (q : ℕ) : ℕ :=
  let D := 320000
  120 * D ^ 5 + 120 * D ^ 4 * q + 60 * D ^ 3 * q ^ 2 + 20 * D ^ 2 * q ^ 3 + 5 * D * q ^ 4 + q ^ 5

private def exp32Den : ℕ := 120 * 320000 ^ 5

private lemma log_le_of_exp32 {x q : ℕ} (hx : 0 < x)
    (h : x * exp32Den ^ 32 ≤ (exp32Num q) ^ 32) :
    Real.log (x : ℝ) ≤ (q : ℝ) / 10000 := by
  have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  rw [Real.log_le_iff_le_exp hxpos]
  set s : ℝ := (q : ℝ) / 320000
  have hs0 : 0 ≤ s := by positivity
  have htaylor := Real.sum_le_exp_of_nonneg hs0 6
  have hsum_eq : ∑ i ∈ Finset.range 6, s ^ i / (i.factorial : ℝ) = (exp32Num q : ℝ) / (exp32Den : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one, s, exp32Num, exp32Den]
    push_cast
    ring
  rw [hsum_eq] at htaylor
  have hpow : ((exp32Num q : ℝ) / (exp32Den : ℝ)) ^ 32 ≤ (Real.exp s) ^ 32 := by
    apply pow_le_pow_left₀ (by positivity) htaylor 32
  have hexp32 : (Real.exp s) ^ 32 = Real.exp ((q : ℝ) / 10000) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [s]
    ring
  rw [hexp32, div_pow] at hpow
  have hden_pos : (0 : ℝ) < (exp32Den : ℝ) ^ 32 := by
    unfold exp32Den; positivity
  have hreal : (x : ℝ) * (exp32Den : ℝ) ^ 32 ≤ (exp32Num q : ℝ) ^ 32 := by exact_mod_cast h
  have hxle : (x : ℝ) ≤ (exp32Num q : ℝ) ^ 32 / (exp32Den : ℝ) ^ 32 :=
    (le_div_iff₀ hden_pos).mpr hreal
  exact le_trans hxle hpow

private def smallPts : List (ℕ × ℕ × ℕ) := [(1, 0, 0), (16, 6, 27726), (63, 18, 41432), (141, 34, 49488), (250, 53, 55215), (391, 77, 59688), (562, 102, 63316), (766, 135, 66412), (1000, 168, 69078), (1266, 205, 71437), (1562, 246, 73538), (1891, 290, 75449), (2250, 334, 77187), (2641, 382, 78790), (3062, 438, 80269), (3516, 490, 81651), (4000, 550, 82941), (4516, 612, 84154), (5062, 677, 85296), (5641, 741, 86379), (6250, 812, 87404), (6891, 886, 88380), (7563, 960, 89311), (8266, 1036, 90200), (9000, 1117, 91050), (9766, 1203, 91867), (10563, 1289, 92652), (11391, 1374, 93407), (12250, 1463, 94134), (13141, 1562, 94836), (14062, 1658, 95513), (15016, 1755, 96169), (16000, 1862, 96804), (17016, 1961, 97420), (18062, 2071, 98016), (19141, 2172, 98597), (20250, 2289, 99160), (21391, 2401, 99708), (22562, 2521, 100241), (23766, 2643, 100761), (25000, 2762, 101267), (25372, 2798, 101415)]

private def checkLargeItem (den32 : ℕ) (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let x := t.1; let a := t.2.1; let b := t.2.2.1; let pv := t.2.2.2.1; let q := t.2.2.2.2
  decide (5 ≤ a ∧ a ≤ 36 ∧ a ≤ b ∧ b ≤ 290 ∧
    x < primeAt a * primeAt a * primeAt a ∧
    primeAt (b - 1) * primeAt (b - 1) ≤ x ∧
    x < primeAt b * primeAt b ∧
    x / primeAt a ≤ 25599 ∧
    x * den32 ≤ (exp32Num q) ^ 32) &&
  (phiAux x a + a - 1 - p2Sum x a (b - a) == pv)

private def checkLargeList (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let den32 := exp32Den ^ 32
  L.all (checkLargeItem den32)

private lemma smallPts_ok :
    let den32 := exp32Den ^ 32
    smallPts.all (fun t =>
      decide (1 ≤ t.1 ∧ t.1 ≤ 25599) &&
      (smallPi t.1 == t.2.1) &&
      decide (t.1 * den32 ≤ (exp32Num t.2.2) ^ 32)) = true := by
  decide +kernel

private def largePts0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(26487, 10, 37, 2908, 101845), (28346, 10, 39, 3085, 102523), (30949, 11, 40, 3337, 103402), (34295, 11, 42, 3663, 104428), (38384, 11, 44, 4051, 105555), (43218, 11, 46, 4512, 106741), (48794, 11, 47, 5017, 107955), (55115, 12, 51, 5601, 109173), (62179, 12, 53, 6249, 110379), (69986, 13, 56, 6933, 111562), (78537, 13, 59, 7705, 112714), (87832, 14, 62, 8528, 113833), (97870, 14, 64, 9407, 114915)]
private lemma largePts0_ok : checkLargeList largePts0 = true := by decide +kernel

private def largePts1 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(108652, 15, 66, 10332, 115960), (120177, 15, 68, 11316, 116968), (132446, 15, 72, 12364, 117941), (145459, 15, 75, 13458, 118878), (159215, 16, 78, 14616, 119781), (173715, 16, 80, 15809, 120653), (188958, 16, 84, 17080, 121494), (204945, 16, 87, 18377, 122306), (221675, 17, 91, 19750, 123091), (239149, 18, 93, 21152, 123850), (257367, 18, 96, 22626, 124584), (276328, 18, 99, 24149, 125295), (296033, 18, 100, 25694, 125984)]
private lemma largePts1_ok : checkLargeList largePts1 = true := by decide +kernel

private def largePts2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(316481, 19, 102, 27313, 126652), (337673, 19, 106, 29010, 127300), (359608, 20, 109, 30735, 127929), (382287, 20, 113, 32467, 128541), (405710, 21, 115, 34281, 129136), (429876, 21, 119, 36146, 129714), (454786, 21, 122, 38066, 130278), (480439, 21, 125, 40041, 130827), (506836, 22, 127, 42054, 131361), (533976, 22, 129, 44123, 131883), (561860, 22, 132, 46209, 132392), (590488, 23, 135, 48387, 132889), (619859, 23, 138, 50603, 133375)]
private lemma largePts2_ok : checkLargeList largePts2 = true := by decide +kernel

private def largePts3 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(649974, 23, 139, 52829, 133849), (680832, 23, 143, 55126, 134313), (712434, 24, 146, 57489, 134767), (744779, 24, 150, 59862, 135211), (777868, 24, 152, 62308, 135645), (811701, 24, 154, 64810, 136071), (846277, 24, 157, 67344, 136488), (881597, 24, 159, 69950, 136897), (917660, 25, 162, 72560, 137298), (954467, 25, 164, 75231, 137692), (992018, 25, 167, 77928, 138077), (1030312, 26, 170, 80726, 138456), (1069349, 26, 174, 83497, 138828)]
private lemma largePts3_ok : checkLargeList largePts3 = true := by decide +kernel

private def largePts4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1109130, 27, 177, 86388, 139193), (1149655, 27, 180, 89278, 139552), (1190924, 27, 182, 92288, 139905), (1232936, 28, 186, 95256, 140252), (1275691, 28, 189, 98300, 140593), (1319190, 29, 189, 101381, 140928), (1363433, 29, 192, 104506, 141258), (1408419, 29, 194, 107695, 141583), (1454149, 30, 197, 110923, 141902), (1500622, 30, 200, 114204, 142217), (1547839, 30, 203, 117509, 142527), (1595799, 30, 205, 120846, 142832), (1644504, 30, 207, 124255, 143132)]
private lemma largePts4_ok : checkLargeList largePts4 = true := by decide +kernel

private def largePts5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1693951, 30, 212, 127706, 143429), (1744142, 30, 215, 131182, 143721), (1795077, 30, 217, 134725, 144009), (1846756, 30, 217, 138316, 144292), (1899178, 30, 220, 141979, 144572), (1952343, 30, 221, 145661, 144849), (2006252, 30, 223, 149364, 145121), (2060905, 31, 227, 153136, 145390), (2116301, 31, 231, 156929, 145655), (2172441, 31, 233, 160798, 145917), (2229324, 31, 238, 164671, 146175), (2286951, 32, 240, 168613, 146431), (2345322, 32, 242, 172571, 146683)]
private lemma largePts5_ok : checkLargeList largePts5 = true := by decide +kernel

private def largePts6 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(2404436, 32, 244, 176598, 146932), (2464294, 32, 247, 180661, 147178), (2524895, 32, 250, 184771, 147420), (2586240, 33, 253, 188944, 147661), (2648328, 33, 258, 193148, 147898), (2711160, 34, 259, 197404, 148132), (2774736, 34, 261, 201670, 148364), (2839055, 34, 263, 206055, 148593), (2904117, 34, 266, 210381, 148820), (2969924, 34, 269, 214791, 149044), (3036474, 34, 271, 219233, 149266), (3103767, 34, 274, 223743, 149485), (3171804, 34, 275, 228307, 149702)]
private lemma largePts6_ok : checkLargeList largePts6 = true := by decide +kernel

private def largePts7 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(3240585, 34, 278, 232966, 149916), (3310109, 35, 280, 237577, 150129), (3380376, 35, 282, 242225, 150339), (3451388, 36, 283, 247007, 150547), (3523143, 36, 288, 251664, 150752), (3595641, 36, 290, 256430, 150956)]
private lemma largePts7_ok : checkLargeList largePts7 = true := by decide +kernel

private def largePts : List (ℕ × ℕ × ℕ × ℕ × ℕ) := (largePts0 ++ (largePts1 ++ (largePts2 ++ (largePts3 ++ (largePts4 ++ (largePts5 ++ (largePts6 ++ largePts7)))))))

private lemma checkLargeList_append (L1 L2 : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    checkLargeList (L1 ++ L2) = (checkLargeList L1 && checkLargeList L2) :=
  List.all_append

private lemma largePts_ok : checkLargeList largePts = true := by
  unfold largePts
  rw [checkLargeList_append, Bool.and_eq_true]; refine ⟨largePts0_ok, ?_⟩
  rw [checkLargeList_append, Bool.and_eq_true]; refine ⟨largePts1_ok, ?_⟩
  rw [checkLargeList_append, Bool.and_eq_true]; refine ⟨largePts2_ok, ?_⟩
  rw [checkLargeList_append, Bool.and_eq_true]; refine ⟨largePts3_ok, ?_⟩
  rw [checkLargeList_append, Bool.and_eq_true]; refine ⟨largePts4_ok, ?_⟩
  rw [checkLargeList_append, Bool.and_eq_true]; refine ⟨largePts5_ok, ?_⟩
  rw [checkLargeList_append, Bool.and_eq_true]; refine ⟨largePts6_ok, ?_⟩
  exact largePts7_ok

private def allPts : List (ℕ × ℕ × ℕ) :=
  smallPts ++ largePts.map (fun t => (t.1, t.2.2.2.1, t.2.2.2.2))

private def chainMono : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.1 ≤ b.1) && chainMono (b :: rest)

private def chainSum : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b.2.1 - a.2.1) * b.2.2 + chainSum (b :: rest)

private lemma chain_ok :
    chainMono allPts = true ∧
    chainSum allPts ≤ 3597500 * 10000 ∧
    (allPts.head? == some (1, 0, 0)) = true ∧
    (allPts.getLast? == some (3595641, 256430, 150956)) = true ∧
    3595641 * exp32Den ^ 32 ≤ (exp32Num 151000) ^ 32 := by
  decide +kernel

private lemma allPts_valid :
    ∀ t ∈ allPts, 1 ≤ t.1 ∧ Nat.primeCounting t.1 = t.2.1 ∧ Real.log (t.1 : ℝ) ≤ (t.2.2 : ℝ) / 10000 := by
  intro t ht
  rw [allPts, List.mem_append, List.mem_map] at ht
  rcases ht with hs | ⟨u, hu, rfl⟩
  · have h := List.all_eq_true.mp smallPts_ok t hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨h.1.1.1, by rw [← smallPi_eq h.1.1.2, h.1.2], log_le_of_exp32 (by omega) h.2⟩
  · have h := List.all_eq_true.mp largePts_ok u hu
    simp only [checkLargeItem, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨ha5, ha36, hab, hb290, hcube, hblo, hbhi, hdiv, hexp⟩ := h.1
    have hxpos : 1 ≤ u.1 := by
      have := (primeAt_prime (show u.2.2.1 - 1 < 291 by omega)).pos
      nlinarith
    have hpi := meissel_eq ha5 ha36 hab hb290 hcube hblo hbhi hdiv
    exact ⟨hxpos, by rw [hpi, h.2], log_le_of_exp32 (by omega) hexp⟩

private lemma theta_sub_le {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) ≤
      ((Nat.primeCounting b - Nat.primeCounting a : ℕ) : ℝ) * Real.log (b : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log b, Chebyshev.theta_eq_sum_primesLE_log a]
  have hsub : Nat.primesLE a ⊆ Nat.primesLE b := by
    intro p hp
    simp only [Nat.primesLE, Nat.mem_primesBelow] at hp ⊢
    exact ⟨by omega, hp.2⟩
  rw [← Finset.sum_sdiff_eq_sub hsub]
  have hle : ∑ p ∈ Nat.primesLE b \ Nat.primesLE a, Real.log (p : ℝ) ≤
      ((Nat.primesLE b \ Nat.primesLE a).card : ℝ) * Real.log (b : ℝ) := by
    calc
      ∑ p ∈ Nat.primesLE b \ Nat.primesLE a, Real.log (p : ℝ)
          ≤ ∑ _p ∈ Nat.primesLE b \ Nat.primesLE a, Real.log (b : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            rw [Finset.mem_sdiff, Nat.primesLE, Nat.mem_primesBelow] at hp
            exact Real.log_le_log (Nat.cast_pos.mpr hp.1.2.pos) (by exact_mod_cast (show p ≤ b by omega))
      _ = ((Nat.primesLE b \ Nat.primesLE a).card : ℝ) * Real.log (b : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.card_sdiff_of_subset hsub] at hle
  have hcb : (Nat.primesLE b).card = Nat.primeCounting b := card_primesLE_eq_primeCounting b
  have hca : (Nat.primesLE a).card = Nat.primeCounting a := card_primesLE_eq_primeCounting a
  rwa [hcb, hca] at hle

private lemma theta_chain_bound :
    ∀ (L : List (ℕ × ℕ × ℕ)) (h0 : ℕ × ℕ × ℕ) (hL : ℕ × ℕ × ℕ),
      L.head? = some h0 → L.getLast? = some hL →
      chainMono L = true →
      (∀ t ∈ L, 1 ≤ t.1 ∧ Nat.primeCounting t.1 = t.2.1 ∧ Real.log (t.1 : ℝ) ≤ (t.2.2 : ℝ) / 10000) →
      Chebyshev.theta (hL.1 : ℝ) - Chebyshev.theta (h0.1 : ℝ) ≤ (chainSum L : ℝ) / 10000 := by
  intro L
  induction L with
  | nil => intro _ _ h; simp at h
  | cons a rest ih =>
    intro h0 hL hhead hlast hmono hval
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [chainSum]
    | cons b tail =>
      simp only [chainMono, Bool.and_eq_true, decide_eq_true_eq] at hmono
      have hlast' : (b :: tail).getLast? = some hL := by simpa using hlast
      have hih := ih b hL rfl hlast' hmono.2 (fun t ht => hval t (List.mem_cons_of_mem a ht))
      have hva := hval a (by simp)
      have hvb := hval b (by simp)
      have hstep := theta_sub_le hmono.1
      rw [hva.2.1, hvb.2.1] at hstep
      have hstep2 : Chebyshev.theta (b.1 : ℝ) - Chebyshev.theta (a.1 : ℝ) ≤
          (((b.2.1 - a.2.1) * b.2.2 : ℕ) : ℝ) / 10000 := by
        calc
          Chebyshev.theta (b.1 : ℝ) - Chebyshev.theta (a.1 : ℝ)
              ≤ ((b.2.1 - a.2.1 : ℕ) : ℝ) * Real.log (b.1 : ℝ) := hstep
          _ ≤ ((b.2.1 - a.2.1 : ℕ) : ℝ) * ((b.2.2 : ℝ) / 10000) := by
                exact mul_le_mul_of_nonneg_left hvb.2.2 (Nat.cast_nonneg _)
          _ = (((b.2.1 - a.2.1) * b.2.2 : ℕ) : ℝ) / 10000 := by
                push_cast; ring
      simp only [chainSum]
      push_cast at hstep2 ⊢
      linarith

private lemma theta_hi_le : Chebyshev.theta (3595641 : ℝ) ≤ 3597500 := by
  have h1 := theta_chain_bound allPts (1, 0, 0) (3595641, 256430, 150956)
    (beq_iff_eq.mp chain_ok.2.2.1) (beq_iff_eq.mp chain_ok.2.2.2.1) chain_ok.1 allPts_valid
  have hth1 : Chebyshev.theta ((1 : ℕ) : ℝ) = 0 := by simp [Chebyshev.theta_one]
  rw [hth1, sub_zero] at h1
  have hcs : (chainSum allPts : ℝ) ≤ 3597500 * 10000 := by exact_mod_cast chain_ok.2.1
  linarith

theorem main : OMA.R_OeisA195441_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro n hlo hhi
  have hth : Chebyshev.theta (n : ℝ) ≤ 3597500 := by
    calc
      Chebyshev.theta (n : ℝ) ≤ Chebyshev.theta (3595641 : ℝ) :=
        Chebyshev.theta_mono (by exact_mod_cast hhi)
      _ ≤ 3597500 := theta_hi_le
  by_cases hneg : Chebyshev.theta (n : ℝ) ≤ (n : ℝ)
  · have h1 : Chebyshev.theta (n : ℝ) - (n : ℝ) ≤ 0 := by linarith
    have h2 : 0 ≤ 5 * (Real.log (n : ℝ)) ^ 2 := by positivity
    have h3 : 5 * (Real.log (n : ℝ)) ^ 2 * (Chebyshev.theta (n : ℝ) - (n : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h2 h1
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · have hpos : 0 ≤ Chebyshev.theta (n : ℝ) - (n : ℝ) := by linarith
    have hdiff : Chebyshev.theta (n : ℝ) - (n : ℝ) ≤ 2859 := by
      have hnlo : (3594641 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
      linarith
    have hlog_hi : Real.log (n : ℝ) ≤ 151 / 10 := by
      calc
        Real.log (n : ℝ) ≤ Real.log (3595641 : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hhi)
        _ ≤ (151000 : ℝ) / 10000 := log_le_of_exp32 (by decide) chain_ok.2.2.2.2
        _ = 151 / 10 := by norm_num
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ (151 / 10 : ℝ) ^ 2 := by nlinarith
    have hnlo : (3594641 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
    nlinarith

end OeisA195441ThetaBound

theorem OMA.solution : OMA.R_OeisA195441_conjecture_R2_H2_R1_H1_R1.H1 :=
  OeisA195441ThetaBound.main
