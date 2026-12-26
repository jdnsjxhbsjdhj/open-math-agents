import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
The windowed bitmask sieve and SWAR population-count correctness proofs are adapted
from Neal Patel's A262995Refutation.lean (MIT License) as used in upstream OMA proofs.
Specialized here to the prime-counting range below 18000000 using the 581 primes below 4243.

  MIT License
  Copyright (c) 2026 Neal Patel
  Permission is hereby granted, free of charge, to any person obtaining a copy of this
  software and associated documentation files (the 'Software'), to deal in the Software
  without restriction, including without limitation the rights to use, copy, modify,
  merge, publish, distribute, sublicense, and/or sell copies of the Software, and to
  permit persons to whom the Software is furnished to do so, subject to the following
  conditions: The above copyright notice and this permission notice shall be included
  in all copies or substantial portions of the Software.
-/


namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H3


private def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

private def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

private theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

private def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

private theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

private def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

private theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

private def firstMult (lo d : ℕ) : ℕ := (max lo (2 * d) + d - 1) / d * d

private theorem dvd_firstMult (lo d : ℕ) : d ∣ firstMult lo d := Dvd.intro_left _ rfl

private theorem le_firstMult {lo d : ℕ} (hd : 0 < d) : max lo (2 * d) ≤ firstMult lo d := by
  set m := max lo (2 * d)
  have hdm := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  rw [firstMult, Nat.mul_comm]
  set q := (m + d - 1) / d
  set r := (m + d - 1) % d
  omega

private theorem firstMult_le {lo d x : ℕ} (hd : 0 < d) (hdx : d ∣ x) (hx : max lo (2 * d) ≤ x) :
    firstMult lo d ≤ x := by
  obtain ⟨y, rfl⟩ := hdx
  rw [firstMult, Nat.mul_comm d y]
  apply Nat.mul_le_mul_right
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    set m := max lo (2 * d)
    set z := d * y
    omega

private def stepW (lo S d B : ℕ) : ℕ := clear B (multMask d (tB S d) <<< (firstMult lo d - lo))

private theorem testBit_stepW {lo S d B i : ℕ} (hd : 0 < d) (hi : i < S) :
    (stepW lo S d B).testBit i = true ↔
      B.testBit i = true ∧ ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [stepW, testBit_clear, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_shiftLeft,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff, ne_eq,
    testBit_multMask hd]
  have hc := le_firstMult (lo := lo) hd
  have hcd := dvd_firstMult lo d
  have hS := lt_mul_two_pow_tB (S := S) hd
  rw [max_le_iff] at hc
  apply and_congr_right
  intro _
  constructor
  · rintro (hlt | hnot) ⟨h2d, hdvd⟩
    · have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      omega
    · apply hnot
      have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      refine ⟨?_, by omega⟩
      have h := Nat.dvd_sub hdvd hcd
      rwa [show lo + i - firstMult lo d = i - (firstMult lo d - lo) by omega] at h
  · intro hnot
    by_cases hlt : i < firstMult lo d - lo
    · left; omega
    · right
      rintro ⟨hdvd, _⟩
      apply hnot
      refine ⟨by omega, ?_⟩
      have h := Nat.dvd_add hdvd hcd
      rwa [show i - (firstMult lo d - lo) + firstMult lo d = lo + i by omega] at h

private def initW (lo S : ℕ) : ℕ := (2 ^ S - 1) ^^^ (2 ^ (2 - lo) - 1)

private theorem testBit_initW {lo S i : ℕ} (hi : i < S) :
    (initW lo S).testBit i = true ↔ 2 ≤ lo + i := by
  rw [initW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

private def sieveW (lo S : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun B d => stepW lo S d B) (initW lo S)

private theorem testBit_foldl_stepW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ B : ℕ, (ds.foldl (fun B d => stepW lo S d B) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  induction ds with
  | nil => intro B; simp
  | cons d ds ih =>
    intro B
    rw [List.foldl_cons, ih (fun e he => hds e (List.mem_cons_of_mem d he)),
      testBit_stepW (hds d List.mem_cons_self) hi, List.forall_mem_cons, and_assoc]

private theorem testBit_sieveW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (sieveW lo S ds).testBit i = true ↔
      2 ≤ lo + i ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [sieveW, testBit_foldl_stepW hi ds hds, testBit_initW hi]

private theorem sieve_cond_iff_prime {N x : ℕ} (hx : x < N) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (2 ≤ x ∧ ∀ d ∈ ds, ¬ (2 * d ≤ x ∧ d ∣ x)) ↔ x.Prime := by
  constructor
  · rintro ⟨h2, hnone⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq := Nat.minFac_prime hx1
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hmem : x.minFac ∈ ds := hall _ hq (by nlinarith)
    apply hnone _ hmem
    refine ⟨?_, Nat.minFac_dvd x⟩
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy2 : 2 ≤ y := by
      by_contra hy2
      interval_cases y
      · omega
      · rw [mul_one] at hy
        exact hnp (hy ▸ hq)
    nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h2d, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · have := hds d hd
      omega
    · have := hp.two_le
      omega

private def dsum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x => x % 2 ^ w + dsum w L (x / 2 ^ w)

private theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    linear_combination (q : ℤ) * hs
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

private def evenMask (w L : ℕ) : ℕ := (2 ^ w - 1) * (((2 ^ (2 * w)) ^ L - 1) / (2 ^ (2 * w) - 1))

private theorem evenMask_succ (w L : ℕ) :
    evenMask w (L + 1) = 2 ^ (2 * w) * evenMask w L + (2 ^ w - 1) := by
  have hq : 2 ≤ 2 ^ (2 * w) ∨ w = 0 := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exact Or.inr h
    · left
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases hq with hq | rfl
  · rw [evenMask, evenMask, geo_succ hq]
    ring
  · simp [evenMask]

private def swar (w L x : ℕ) : ℕ := (x &&& evenMask w L) + ((x >>> w) &&& evenMask w L)

private theorem land_evenMask_succ (w L x : ℕ) :
    x &&& evenMask w (L + 1) = 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& evenMask w L) + x % 2 ^ w := by
  have hpow : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 2 ^ w - 1 < 2 ^ (2 * w) := by have := Nat.one_le_two_pow (n := w); omega
  have h2 : x % 2 ^ w < 2 ^ (2 * w) := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hpow
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, evenMask_succ, Nat.testBit_two_pow_mul_add _ h1,
    Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hj
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

private theorem swar_succ (w L x : ℕ) :
    swar w (L + 1) x =
      2 ^ (2 * w) * swar w L (x / 2 ^ (2 * w)) + (x % 2 ^ w + x / 2 ^ w % 2 ^ w) := by
  have hshift : x >>> w / 2 ^ (2 * w) = (x / 2 ^ (2 * w)) >>> w := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [swar, swar, land_evenMask_succ, land_evenMask_succ, hshift, Nat.shiftRight_eq_div_pow x w]
  ring

private theorem dsum_swar {w : ℕ} (hw : 0 < w) (L : ℕ) :
    ∀ x : ℕ, dsum (2 * w) L (swar w L x) = dsum w (2 * L) x := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    have hd0 : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hd1 : x / 2 ^ w % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hpow : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by omega
    have hdiv : x / 2 ^ w / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, two_mul]
    rw [swar_succ, show 2 * (L + 1) = 2 * L + 1 + 1 by ring, dsum, dsum, dsum,
      Nat.add_comm (2 ^ (2 * w) * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add, ih, hdiv, add_assoc]

private theorem dsum_swar' {w w2 L L2 : ℕ} (hw : 0 < w) (hw2 : w2 = 2 * w) (hL2 : L2 = 2 * L)
    (x : ℕ) : dsum w2 L (swar w L x) = dsum w L2 x := by
  rw [hw2, hL2, dsum_swar hw]

private def pc (x : ℕ) : ℕ :=
  (swar 131072 1 (swar 65536 2 (swar 32768 4 (swar 16384 8 (swar 8192 16 (swar 4096 32
    (swar 2048 64 (swar 1024 128 (swar 512 256 (swar 256 512 (swar 128 1024 (swar 64 2048
      (swar 32 4096 (swar 16 8192 (swar 8 16384 (swar 4 32768 (swar 2 65536
        (swar 1 131072 x)))))))))))))))))) % 2 ^ 262144

private theorem pc_eq_dsum (x : ℕ) : pc x = dsum 1 262144 x := by
  have h : pc x = dsum 262144 1 (swar 131072 1 (swar 65536 2 (swar 32768 4 (swar 16384 8
      (swar 8192 16 (swar 4096 32 (swar 2048 64 (swar 1024 128 (swar 512 256 (swar 256 512
        (swar 128 1024 (swar 64 2048 (swar 32 4096 (swar 16 8192 (swar 8 16384 (swar 4 32768
          (swar 2 65536 (swar 1 131072 x)))))))))))))))))) := by
    rw [pc, dsum, dsum, add_zero]
  rw [h,
    dsum_swar' (w := 131072) (w2 := 262144) (L := 1) (L2 := 2) (by norm_num) rfl rfl,
    dsum_swar' (w := 65536) (w2 := 131072) (L := 2) (L2 := 4) (by norm_num) rfl rfl,
    dsum_swar' (w := 32768) (w2 := 65536) (L := 4) (L2 := 8) (by norm_num) rfl rfl,
    dsum_swar' (w := 16384) (w2 := 32768) (L := 8) (L2 := 16) (by norm_num) rfl rfl,
    dsum_swar' (w := 8192) (w2 := 16384) (L := 16) (L2 := 32) (by norm_num) rfl rfl,
    dsum_swar' (w := 4096) (w2 := 8192) (L := 32) (L2 := 64) (by norm_num) rfl rfl,
    dsum_swar' (w := 2048) (w2 := 4096) (L := 64) (L2 := 128) (by norm_num) rfl rfl,
    dsum_swar' (w := 1024) (w2 := 2048) (L := 128) (L2 := 256) (by norm_num) rfl rfl,
    dsum_swar' (w := 512) (w2 := 1024) (L := 256) (L2 := 512) (by norm_num) rfl rfl,
    dsum_swar' (w := 256) (w2 := 512) (L := 512) (L2 := 1024) (by norm_num) rfl rfl,
    dsum_swar' (w := 128) (w2 := 256) (L := 1024) (L2 := 2048) (by norm_num) rfl rfl,
    dsum_swar' (w := 64) (w2 := 128) (L := 2048) (L2 := 4096) (by norm_num) rfl rfl,
    dsum_swar' (w := 32) (w2 := 64) (L := 4096) (L2 := 8192) (by norm_num) rfl rfl,
    dsum_swar' (w := 16) (w2 := 32) (L := 8192) (L2 := 16384) (by norm_num) rfl rfl,
    dsum_swar' (w := 8) (w2 := 16) (L := 16384) (L2 := 32768) (by norm_num) rfl rfl,
    dsum_swar' (w := 4) (w2 := 8) (L := 32768) (L2 := 65536) (by norm_num) rfl rfl,
    dsum_swar' (w := 2) (w2 := 4) (L := 65536) (L2 := 131072) (by norm_num) rfl rfl,
    dsum_swar' (w := 1) (w2 := 2) (L := 131072) (L2 := 262144) (by norm_num) rfl rfl]

private theorem dsum_one_eq_count (L : ℕ) :
    ∀ x : ℕ, dsum 1 L x = Nat.count (fun i => x.testBit i = true) L := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    rw [dsum, Nat.count_succ', ih, pow_one]
    simp only [Nat.testBit_div_two]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, add_comm]

private theorem count_lt_and {len M : ℕ} (q : ℕ → Prop) [DecidablePred q] (h : len ≤ M) :
    Nat.count (fun i => i < len ∧ q i) M = Nat.count q len := by
  induction M, h using Nat.le_induction with
  | base =>
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hi]
  | succ M hM ih =>
    rw [Nat.count_succ, ih]
    simp only [show ¬ M < len by omega, false_and, if_false, add_zero]

private def segCount (B a len : ℕ) : ℕ := pc ((B >>> a) % 2 ^ len)

private theorem segCount_eq {len : ℕ} (B a : ℕ) (hlen : len ≤ 262144) :
    segCount B a len = Nat.count (fun i => B.testBit (a + i) = true) len := by
  rw [segCount, pc_eq_dsum, dsum_one_eq_count, ← count_lt_and _ hlen]
  congr 1
  funext i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff]

private theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)

private def smallSieve : ℕ := sieveW 0 4243 (List.range' 2 65)

private theorem testBit_smallSieve {i : ℕ} (hi : i < 4243) :
    smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 65, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 4243 → p ∈ List.range' 2 65 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 65, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 4243) _ hall h2, zero_add]

private def ds : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
  313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
  727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
  829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
  947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
  1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
  1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
  1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
  1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
  1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747,
  1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
  1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003,
  2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
  2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
  2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377,
  2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503,
  2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657,
  2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
  2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861,
  2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011,
  3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167,
  3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301,
  3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
  3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541,
  3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671,
  3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797,
  3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923,
  3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057,
  4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211,
  4217, 4219, 4229, 4231, 4241]

private theorem ds_eq : ds = (List.range 4243).filter (fun p => smallSieve.testBit p) := by
  decide +kernel

private theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 4243 ∧ p.Prime := by
  rw [ds_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hbit⟩
    exact ⟨hp, (testBit_smallSieve hp).mp hbit⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (testBit_smallSieve hp).mpr hprime⟩

private def NMax : ℕ := 4243 * 4243

private theorem testBit_sieveW_ds {lo S : ℕ} (hN : lo + S ≤ NMax) :
    ∀ i < S, (sieveW lo S ds).testBit i = true ↔ (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => (mem_ds.mp hd).2.pos
  have h2 : ∀ d ∈ ds, 2 ≤ d := fun d hd => (mem_ds.mp hd).2.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < NMax → p ∈ ds := by
    intro p hp hpp
    refine mem_ds.mpr ⟨?_, hp⟩
    by_contra hbig
    unfold NMax at hpp
    nlinarith
  rw [testBit_sieveW hi _ hpos, sieve_cond_iff_prime (by omega : lo + i < NMax) _ hall h2]


private def claimAt (p : ℕ) : Prop :=
  ∃ h : ℕ, 0 < h ∧ 2 ^ h ≤ p ^ 256 ∧
    let u := 693147 * h
    let v := 256000000
    p * u * v + p.primeCounting * (u * v + v ^ 2) ≤ p.primeCounting * u ^ 2

private def endpoint (l r count h : ℕ) : Prop :=
  0 < h ∧ 2 ^ h ≤ l ^ 256 ∧
    let u := 693147 * h
    let v := 256000000
    u * v + v ^ 2 ≤ u ^ 2 ∧ r * (u * v) ≤ count * (u ^ 2 - (u * v + v ^ 2))

private theorem certify {l r c h p : ℕ} (e : endpoint l r c h)
    (hl : l ≤ p) (hr : p ≤ r) (hc : c ≤ p.primeCounting) : claimAt p := by
  obtain ⟨hp, power, sub, ineq⟩ := e
  refine ⟨h, hp, power.trans (Nat.pow_le_pow_left hl 256), ?_⟩
  dsimp only
  let u := 693147 * h
  let v := 256000000
  change p * u * v + p.primeCounting * (u * v + v ^ 2) ≤ p.primeCounting * u ^ 2
  have a : p * (u * v) ≤ p.primeCounting * (u ^ 2 - (u * v + v ^ 2)) :=
    (Nat.mul_le_mul_right _ hr).trans (ineq.trans (Nat.mul_le_mul_right _ hc))
  calc
    p * u * v + p.primeCounting * (u * v + v ^ 2)
        = p * (u * v) + p.primeCounting * (u * v + v ^ 2) := by rw [Nat.mul_assoc p]
    _ ≤ p.primeCounting * (u ^ 2 - (u * v + v ^ 2)) + p.primeCounting * (u * v + v ^ 2) :=
        Nat.add_le_add_right a _
    _ = p.primeCounting * u ^ 2 := by rw [← Nat.mul_add, Nat.sub_add_cancel sub]

private instance (l r c h : ℕ) : Decidable (endpoint l r c h) := by
  unfold endpoint
  infer_instance

private def checkCuts (pop : ℕ → ℕ → ℕ) (lo width final : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ) → Bool
  | i, c, [] => i == width && c == final
  | i, c, (len, h) :: rest =>
    decide (i + len ≤ width) &&
      (decide (lo + i + len ≤ 1772201) || decide (endpoint (lo + i) (lo + i + len - 1) c h)) &&
      checkCuts pop lo width final (i + len) (c + pop i len) rest

private def RangeResult (lo hi a b : ℕ) : Prop :=
  Nat.count Nat.Prime lo = a →
    Nat.count Nat.Prime hi = b ∧ ∀ p, 1772201 ≤ p → lo ≤ p → p < hi → claimAt p

private theorem cuts_sound {pop : ℕ → ℕ → ℕ} {lo width b : ℕ}
    (addCount : ∀ i len, i + len ≤ width →
      Nat.count Nat.Prime (lo + (i + len)) = Nat.count Nat.Prime (lo + i) + pop i len)
    (xs : List (ℕ × ℕ)) (i c : ℕ)
    (hc : checkCuts pop lo width b i c xs = true) : RangeResult (lo + i) (lo + width) c b := by
  induction xs generalizing i c with
  | nil =>
    simp only [checkCuts, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    intro h
    exact ⟨h, by intros; omega⟩
  | cons x rest ih =>
    rcases x with ⟨len, h⟩
    simp only [checkCuts, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨fit, check⟩, tail⟩ := hc
    intro start
    have next := addCount i len fit
    rw [start] at next
    obtain ⟨last, later⟩ := ih (i + len) (c + pop i len) tail next
    refine ⟨last, ?_⟩
    intro p low left right
    by_cases after : lo + (i + len) ≤ p
    · exact later p low after right
    · rcases check with small | bound
      · omega
      · apply certify bound left (by omega)
        change c ≤ Nat.primeCounting' (p + 1)
        rw [← start]
        exact Nat.monotone_primeCounting' (by omega)

private theorem join_result {lo mid hi a b c : ℕ} (h : RangeResult lo mid a b)
    (k : RangeResult mid hi b c) : RangeResult lo hi a c := by
  intro start
  obtain ⟨middle, first⟩ := h start
  obtain ⟨last, second⟩ := k middle
  exact ⟨last, fun p low left right => by
    by_cases e : p < mid
    · exact first p low left e
    · exact second p low (by omega) right⟩

private theorem oneBlock (lo w a b : ℕ) (xs : List (ℕ × ℕ))
    (size : w ≤ 262144) (bound : lo + w ≤ NMax)
    (checked : checkCuts (segCount (sieveW lo w ds)) lo w b 0 a xs = true) :
    RangeResult lo (lo + w) a b := by
  have inc (i len : ℕ) (hi : i + len ≤ w) :
      Nat.count Nat.Prime (lo + (i + len)) =
      Nat.count Nat.Prime (lo + i) + segCount (sieveW lo w ds) i len := by
    rw [← Nat.add_assoc, Nat.count_add Nat.Prime (lo + i) len, segCount_eq _ _ (by omega)]
    congr 1
    exact count_congr_lt (fun t ht => by
      simpa [Nat.add_assoc] using (testBit_sieveW_ds bound (i + t) (by omega)).symm)
  simpa only [Nat.add_zero] using cuts_sound inc xs 0 a checked

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block0 : PLift (RangeResult 0 262144 0 23000) :=
  ⟨oneBlock 0 262144 0 23000 [
    (262144,0)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block1 : PLift (RangeResult 262144 524288 23000 43390) :=
  ⟨oneBlock 262144 262144 23000 43390 [
    (262144,0)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block2 : PLift (RangeResult 524288 786432 43390 62946) :=
  ⟨oneBlock 524288 262144 43390 62946 [
    (262144,0)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block3 : PLift (RangeResult 786432 1048576 62946 82025) :=
  ⟨oneBlock 786432 262144 62946 82025 [
    (262144,0)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block4 : PLift (RangeResult 1048576 1310720 82025 100786) :=
  ⟨oneBlock 1048576 262144 82025 100786 [
    (262144,0)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block5 : PLift (RangeResult 1310720 1572864 100786 119268) :=
  ⟨oneBlock 1310720 262144 100786 119268 [
    (262144,0)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block6 : PLift (RangeResult 1572864 1835008 119268 137524) :=
  ⟨oneBlock 1572864 262144 119268 137524 [
    (199337,0),(345,5313),(346,5313),(346,5313),(669,5314),(719,5314),(732,5314),(626,5314),
    (613,5314),(559,5314),(533,5314),(373,5314),(776,5315),(800,5315),(732,5315),(746,5315),
    (733,5315),(666,5315),(573,5315),(950,5316),(893,5316),(786,5316),(720,5316),(586,5316),
    (599,5316),(965,5317),(826,5317),(680,5317),(587,5317),(599,5317),(560,5317),(520,5317),
    (573,5317),(846,5318),(813,5318),(706,5318),(733,5318),(747,5318),(573,5318),(887,5319),
    (826,5319),(894,5319),(826,5319),(787,5319),(693,5319),(1008,5320),(880,5320),(760,5320),
    (654,5320),(653,5320),(667,5320),(693,5320),(1036,5321),(934,5321),(960,5321),(920,5321),
    (800,5321),(1091,5322),(920,5322),(907,5322),(841,5322),(880,5322),(1104,5323),(881,5323),
    (814,5323),(641,5323),(640,5323),(667,5323),(587,5323),(879,5324),(814,5324),(841,5324),
    (854,5324),(814,5324),(801,5324),(1160,5325),(1041,5325),(961,5325),(975,5325),(947,5325),
    (1362,5326),(1161,5326),(197,5326)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block7 : PLift (RangeResult 1835008 2097152 137524 155611) :=
  ⟨oneBlock 1835008 262144 137524 155611 [
    (1125,5326),(921,5326),(1096,5327),(975,5327),(788,5327),(694,5327),(641,5327),(561,5327),
    (896,5328),(882,5328),(921,5328),(868,5328),(802,5328),(734,5328),(1071,5329),(1029,5329),
    (868,5329),(909,5329),(668,5329),(628,5329),(1112,5330),(949,5330),(908,5330),(976,5330),
    (1029,5330),(1233,5331),(1189,5331),(1083,5331),(1002,5331),(923,5331),(1234,5332),(1217,5332),
    (1109,5332),(1163,5332),(1490,5333),(1457,5333),(1217,5333),(1096,5333),(1425,5334),(1297,5334),
    (1190,5334),(1163,5334),(1466,5335),(1364,5335),(1150,5335),(1218,5335),(1453,5336),(1257,5336),
    (1178,5336),(1137,5336),(1481,5337),(1298,5337),(1338,5337),(1191,5337),(1563,5338),(1432,5338),
    (1285,5338),(1604,5339),(1486,5339),(1271,5339),(1071,5339),(1391,5340),(1299,5340),(1138,5340),
    (1018,5340),(1338,5341),(1313,5341),(1299,5341),(1218,5341),(1554,5342),(1393,5342),(1393,5342),
    (1353,5342),(1689,5343),(1354,5343),(1339,5343),(1153,5343),(1502,5344),(1367,5344),(1367,5344),
    (1394,5344),(1732,5345),(1581,5345),(1461,5345),(1653,5346),(1475,5346),(1354,5346),(1627,5347),
    (1636,5347),(1582,5347),(1461,5347),(1709,5348),(1730,5348),(1623,5348),(1777,5349),(1556,5349),
    (1489,5349),(1859,5350),(1664,5350),(1382,5350),(1726,5351),(1624,5351),(1596,5351),(1369,5351),
    (1567,5352),(1436,5352),(1275,5352),(1527,5353),(1262,5353),(1168,5353),(993,5353),(873,5353),
    (1126,5354),(1074,5354),(1034,5354),(1020,5354),(967,5354),(1328,5355),(1330,5355),(1222,5355),
    (1074,5355),(967,5355),(1343,5356),(1276,5356),(1062,5356),(1020,5356),(1398,5357),(1330,5357),
    (1183,5357),(1074,5357),(1183,5357),(1587,5358),(1411,5358),(1277,5358),(1182,5358),(1522,5359),
    (1451,5359),(1317,5359),(1385,5359),(1684,5360),(1559,5360),(1372,5360),(1806,5361),(1761,5361),
    (1614,5361),(1888,5362),(1788,5362),(1655,5362),(1916,5363),(1628,5363),(1641,5363),(1547,5363),
    (1743,5364),(1776,5364),(1722,5364),(1932,5365),(1736,5365),(1669,5365),(1799,5366),(1844,5366),
    (1562,5366),(1921,5367),(1602,5367),(1481,5367),(1802,5368),(1589,5368),(1494,5368),(1361,5368),
    (1749,5369),(1683,5369),(1455,5369),(1333,5369),(1872,5370),(1684,5370),(1455,5370),(1819,5371),
    (1738,5371),(1604,5371),(1766,5372),(1604,5372),(1401,5372),(1402,5372),(1687,5373),(1442,5373),
    (1389,5373),(1240,5373),(1607,5374),(1537,5374),(1483,5374),(1281,5374),(1690,5375),(1564,5375),
    (1203,5375)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block8 : PLift (RangeResult 2097152 2359296 155611 173514) :=
  ⟨oneBlock 2097152 262144 155611 173514 [
    (1634,5376),(1524,5376),(1417,5376),(1375,5376),(1706,5377),(1605,5377),(1552,5377),(1389,5377),
    (1788,5378),(1633,5378),(1376,5378),(1309,5378),(1695,5379),(1660,5379),(1539,5379),(1817,5380),
    (1566,5380),(1363,5380),(1269,5380),(1684,5381),(1607,5381),(1566,5381),(1350,5381),(1753,5382),
    (1553,5382),(1364,5382),(1391,5382),(1714,5383),(1553,5383),(1472,5383),(1783,5384),(1864,5384),
    (1621,5384),(1500,5384),(1730,5385),(1594,5385),(1541,5385),(1866,5386),(1811,5386),(1838,5386),
    (1770,5386),(2031,5387),(1879,5387),(1662,5387),(1789,5388),(1771,5388),(1555,5388),(2073,5389),
    (1771,5389),(1745,5389),(2088,5390),(1867,5390),(1636,5390),(1914,5391),(1813,5391),(1596,5391),
    (1637,5391),(1943,5392),(1799,5392),(1638,5392),(1957,5393),(1746,5393),(1367,5393),(1340,5393),
    (1606,5394),(1584,5394),(1394,5394),(1517,5394),(1770,5395),(1896,5395),(1679,5395),(1758,5396),
    (1612,5396),(1489,5396),(1287,5396),(1583,5397),(1328,5397),(1273,5397),(1205,5397),(1640,5398),
    (1585,5398),(1544,5398),(1436,5398),(1722,5399),(1599,5399),(1545,5399),(1490,5399),(1764,5400),
    (1586,5400),(1504,5400),(1288,5400),(1589,5401),(1599,5401),(1383,5401),(1383,5401),(1577,5402),
    (1396,5402),(1342,5402),(1261,5402),(1220,5402),(1674,5403),(1681,5403),(1628,5403),(1823,5404),
    (1709,5404),(1614,5404),(1587,5404),(1988,5405),(1954,5405),(1954,5405),(2369,5406),(2022,5406),
    (1899,5406),(2181,5407),(1737,5407),(1534,5407),(1452,5407),(1843,5408),(1724,5408),(1616,5408),
    (1966,5409),(1765,5409),(1603,5409),(1507,5409),(1968,5410),(1928,5410),(1738,5410),(1956,5411),
    (1820,5411),(1793,5411),(1671,5411),(1863,5412),(1671,5412),(1589,5412),(1782,5413),(1712,5413),
    (1441,5413),(1331,5413),(1662,5414),(1467,5414),(1441,5414),(1400,5414),(1169,5414),(1459,5415),
    (1345,5415),(1455,5415),(1291,5415),(1705,5416),(1496,5416),(1319,5416),(1291,5416),(1197,5416),
    (1570,5417),(1415,5417),(1101,5417),(1115,5417),(1061,5417),(1409,5418),(1264,5418),(1170,5418),
    (1129,5418),(1088,5418),(1356,5419),(1251,5419),(232,5419)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block9 : PLift (RangeResult 2359296 2621440 173514 191308) :=
  ⟨oneBlock 2359296 262144 173514 191308 [
    (1251,5419),(1170,5419),(1007,5419),(1398,5420),(1415,5420),(1401,5420),(1279,5420),(1184,5420),
    (1590,5421),(1470,5421),(1266,5421),(1252,5421),(966,5421),(1360,5422),(1320,5422),(1171,5422),
    (1102,5422),(1048,5422),(1538,5423),(1444,5423),(1307,5423),(1184,5423),(1185,5423),(1607,5424),
    (1634,5424),(1444,5424),(1280,5424),(1144,5424),(1364,5425),(1348,5425),(1430,5425),(1362,5425),
    (1665,5426),(1485,5426),(1431,5426),(1335,5426),(1144,5426),(1530,5427),(1349,5427),(1227,5427),
    (1062,5427),(1009,5427),(1545,5428),(1335,5428),(1322,5428),(1268,5428),(1226,5428),(1588,5429),
    (1595,5429),(1349,5429),(1186,5429),(1159,5429),(1548,5430),(1418,5430),(1241,5430),(1104,5430),
    (995,5430),(1413,5431),(1378,5431),(1200,5431),(981,5431),(901,5431),(777,5431),(1373,5432),
    (1214,5432),(1064,5432),(1078,5432),(1077,5432),(969,5432),(1347,5433),(1296,5433),(1255,5433),
    (1105,5433),(1160,5433),(1635,5434),(1447,5434),(1310,5434),(1160,5434),(1173,5434),(1664,5435),
    (1474,5435),(1351,5435),(1393,5435),(1228,5435),(1570,5436),(1365,5436),(1242,5436),(1188,5436),
    (1119,5436),(1422,5437),(1256,5437),(1215,5437),(1120,5437),(955,5437),(942,5437),(1396,5438),
    (1243,5438),(1106,5438),(983,5438),(970,5438),(1024,5438),(1520,5439),(1352,5439),(1325,5439),
    (1093,5439),(915,5439),(1330,5440),(1284,5440),(1189,5440),(1174,5440),(1025,5440),(1025,5440),
    (1372,5441),(1394,5441),(1216,5441),(1202,5441),(1080,5441),(1038,5441),(1497,5442),(1271,5442),
    (1258,5442),(1175,5442),(1121,5442),(1567,5443),(1421,5443),(1162,5443),(998,5443),(971,5443),
    (902,5443),(1308,5444),(1272,5444),(1340,5444),(1381,5444),(1271,5444),(1501,5445),(1546,5445),
    (1504,5445),(1436,5445),(1217,5445),(1722,5446),(1463,5446),(1382,5446),(1176,5446),(1094,5446),
    (1450,5447),(1354,5447),(1286,5447),(1231,5447),(944,5447),(1424,5448),(1395,5448),(1177,5448),
    (1122,5448),(1108,5448),(1095,5448),(1507,5449),(1300,5449),(1191,5449),(1122,5449),(1095,5449),
    (1027,5449),(1481,5450),(1437,5450),(1123,5450),(1026,5450),(1096,5450),(1523,5451),(1424,5451),
    (1342,5451),(1232,5451),(1164,5451),(1136,5451),(1649,5452),(1643,5452),(1370,5452),(1492,5452),
    (1965,5453),(1822,5453),(1698,5453),(1534,5453),(1940,5454),(1781,5454),(1589,5454),(1616,5454),
    (1452,5454),(1845,5455),(1768,5455),(1548,5455),(1343,5455),(1751,5456),(1549,5456),(1370,5456),
    (1261,5456),(1220,5456),(1642,5457),(1494,5457),(1481,5457),(1466,5457),(1371,5457),(1606,5458)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block10 : PLift (RangeResult 2621440 2883584 191308 209014) :=
  ⟨oneBlock 2621440 262144 191308 209014 [
    (1478,5458),(1385,5458),(1343,5458),(1810,5459),(1522,5459),(1317,5459),(1275,5459),(1399,5459),
    (1921,5460),(1811,5460),(1550,5460),(1330,5460),(1221,5460),(1607,5461),(1674,5461),(1536,5461),
    (1496,5461),(1924,5462),(1811,5462),(1688,5462),(1647,5462),(1440,5462),(1927,5463),(1976,5463),
    (1880,5463),(2134,5464),(1894,5464),(2018,5464),(1688,5464),(2026,5465),(1633,5465),(1524,5465),
    (1387,5465),(1318,5465),(1821,5466),(1593,5466),(1524,5466),(1429,5466),(1808,5467),(1745,5467),
    (1593,5467),(1483,5467),(1484,5467),(1948,5468),(1841,5468),(1730,5468),(1553,5468),(2073,5469),
    (2006,5469),(1690,5469),(1512,5469),(2075,5470),(1979,5470),(1910,5470),(1649,5470),(2145,5471),
    (2048,5471),(1952,5471),(2035,5471),(2188,5472),(2035,5472),(1760,5472),(2038,5473),(1939,5473),
    (1719,5473),(1650,5473),(1930,5474),(1609,5474),(1541,5474),(1472,5474),(1361,5474),(2001,5475),
    (1802,5475),(1568,5475),(1555,5475),(1837,5476),(1665,5476),(1582,5476),(1321,5476),(1238,5476),
    (1784,5477),(1569,5477),(1514,5477),(1541,5477),(1473,5477),(1840,5478),(1734,5478),(1652,5478),
    (1363,5478),(1924,5479),(1790,5479),(1707,5479),(1501,5479),(1363,5479),(1816,5480),(1597,5480),
    (1474,5480),(1528,5480),(1446,5480),(1846,5481),(1501,5481),(1322,5481),(1336,5481),(1157,5481),
    (1654,5482),(1419,5482),(1364,5482),(1377,5482),(1378,5482),(1780,5483),(1846,5483),(1681,5483),
    (1474,5483),(1433,5483),(2043,5484),(2067,5484),(1999,5484),(1750,5484),(2265,5485),(2178,5485),
    (2178,5485),(2557,5486),(2192,5486),(1957,5486),(1862,5486),(2462,5487),(2371,5487),(2358,5487),
    (2657,5488),(2552,5488),(2179,5488),(2617,5489),(2510,5489),(2263,5489),(2770,5490),(2387,5490),
    (2180,5490),(1987,5490),(2414,5491),(2401,5491),(2057,5491),(2374,5492),(2333,5492),(2001,5492),
    (1725,5492),(2156,5493),(1131,5493)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block11 : PLift (RangeResult 2883584 3145728 209014 226549) :=
  ⟨oneBlock 2883584 262144 209014 226549 [
    (1989,5493),(1836,5493),(2281,5494),(2154,5494),(1988,5494),(1795,5494),(2173,5495),(1933,5495),
    (1782,5495),(1782,5495),(2174,5496),(2072,5496),(1892,5496),(1851,5496),(2204,5497),(2031,5497),
    (1796,5497),(1658,5497),(2178,5498),(2114,5498),(2045,5498),(1811,5498),(2262,5499),(1949,5499),
    (1935,5499),(1673,5499),(2084,5500),(2046,5500),(1977,5500),(1797,5500),(2100,5501),(1950,5501),
    (1728,5501),(1535,5501),(2074,5502),(1978,5502),(1770,5502),(1673,5502),(1300,5502),(1800,5503),
    (1756,5503),(1716,5503),(1521,5503),(1508,5503),(1953,5504),(1951,5504),(1785,5504),(1549,5504),
    (1927,5505),(1869,5505),(1674,5505),(1550,5505),(1619,5505),(2095,5506),(2021,5506),(1896,5506),
    (1702,5506),(1986,5507),(1897,5507),(1772,5507),(1661,5507),(2265,5508),(2063,5508),(1897,5508),
    (1938,5508),(2280,5509),(2133,5509),(1967,5509),(1994,5509),(2351,5510),(2009,5510),(1773,5510),
    (1731,5510),(1579,5510),(1952,5511),(1815,5511),(1787,5511),(1538,5511),(2064,5512),(1871,5512),
    (1773,5512),(1441,5512),(1497,5512),(1803,5513),(1690,5513),(1705,5513),(1580,5513),(1414,5513),
    (1957,5514),(1705,5514),(1469,5514),(1442,5514),(1372,5514),(1737,5515),(1594,5515),(1553,5515),
    (1373,5515),(1428,5515),(1193,5515),(1488,5516),(1359,5516),(1262,5516),(1235,5516),(1234,5516),
    (1179,5516),(1768,5517),(1720,5517),(1678,5517),(1637,5517),(1525,5517),(2061,5518),(1873,5518),
    (1693,5518),(1568,5518),(1609,5518),(2229,5519),(2095,5519),(1985,5519),(1720,5519),(2176,5520),
    (1860,5520),(1513,5520),(1623,5520),(1499,5520),(2067,5521),(1943,5521),(1791,5521),(1638,5521),
    (1485,5521),(1999,5522),(1875,5522),(1985,5522),(1833,5522),(2250,5523),(2042,5523),(1777,5523),
    (1736,5523),(2266,5524),(2028,5524),(1972,5524),(1778,5524),(1570,5524),(2101,5525),(1848,5525),
    (1260,5525)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block12 : PLift (RangeResult 3145728 3407872 226549 244069) :=
  ⟨oneBlock 3145728 262144 226549 244069 [
    (1644,5525),(1528,5525),(2034,5526),(1959,5526),(1876,5526),(1890,5526),(2369,5527),(2043,5527),
    (1876,5527),(1570,5527),(1487,5527),(2191,5528),(2099,5528),(1863,5528),(1876,5528),(2387,5529),
    (2113,5529),(1975,5529),(1626,5529),(2208,5530),(2295,5530),(2030,5530),(1919,5530),(1891,5530),
    (2377,5531),(2267,5531),(2100,5531),(2031,5531),(2643,5532),(2644,5532),(2225,5532),(2812,5533),
    (2783,5533),(2435,5533),(3106,5534),(2770,5534),(2574,5534),(2478,5534),(2816,5535),(2742,5535),
    (2533,5535),(3111,5536),(3077,5536),(2701,5536),(3043,5537),(2882,5537),(2562,5537),(3073,5538),
    (2744,5538),(2619,5538),(3200,5539),(2814,5539),(2730,5539),(3133,5540),(2856,5540),(2787,5540),
    (3385,5541),(2857,5541),(2704,5541),(3164,5542),(2997,5542),(2704,5542),(3125,5543),(2789,5543),
    (2453,5543),(2988,5544),(2705,5544),(2649,5544),(2538,5544),(3004,5545),(2720,5545),(2440,5545),
    (2978,5546),(2818,5546),(2665,5546),(2951,5547),(2721,5547),(2414,5547),(2400,5547),(3024,5548),
    (2651,5548),(2484,5548),(3054,5549),(2624,5549),(2248,5549),(2553,5550),(2415,5550),(1982,5550),
    (2206,5550),(2765,5551),(2667,5551),(2318,5551),(2150,5551),(2893,5552),(2570,5552),(2374,5552),
    (2192,5552),(2895,5553),(2640,5553),(2277,5553),(2897,5554),(2683,5554),(2514,5554),(2585,5554),
    (897,5555)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block13 : PLift (RangeResult 3407872 3670016 244069 261378) :=
  ⟨oneBlock 3407872 262144 244069 261378 [
    (2813,5555),(2697,5555),(2725,5555),(3111,5556),(2851,5556),(2586,5556),(3070,5557),(2950,5557),
    (2656,5557),(3255,5558),(3118,5558),(3076,5558),(3453,5559),(3398,5559),(3063,5559),(3413,5560),
    (3231,5560),(2924,5560),(3191,5561),(2826,5561),(2658,5561),(3124,5562),(2911,5562),(2448,5562),
    (2197,5562),(2776,5563),(2450,5563),(2099,5563),(1848,5563),(2302,5564),(2351,5564),(2156,5564),
    (1918,5564),(2444,5565),(2072,5565),(2129,5565),(2058,5565),(2376,5566),(2170,5566),(2157,5566),
    (2045,5566),(1778,5566),(2224,5567),(2129,5567),(1891,5567),(1681,5567),(1429,5567),(1932,5568),
    (1737,5568),(1723,5568),(1597,5568),(1527,5568),(2116,5569),(1835,5569),(1682,5569),(1471,5569),
    (1303,5569),(1149,5569),(1852,5570),(1878,5570),(1612,5570),(1401,5570),(1290,5570),(1163,5570),
    (1177,5570),(1812,5571),(1654,5571),(1640,5571),(1444,5571),(1331,5571),(1192,5571),(1953,5572),
    (1795,5572),(1668,5572),(1655,5572),(1472,5572),(1290,5572),(1801,5573),(1725,5573),(1599,5573),
    (1346,5573),(1318,5573),(1248,5573),(1220,5573),(1706,5574),(1725,5574),(1599,5574),(1472,5574),
    (1165,5574),(1051,5574),(996,5574),(1764,5575),(1627,5575),(1613,5575),(1445,5575),(1459,5575),
    (1347,5575),(1919,5576),(1881,5576),(1852,5576),(1880,5576),(1712,5576),(1782,5576),(2314,5577),
    (2288,5577),(1993,5577),(1979,5577),(2653,5578),(2527,5578),(2400,5578),(2218,5578),(2852,5579),
    (2443,5579),(2176,5579),(2092,5579),(2601,5580),(2387,5580),(2065,5580),(1867,5580),(1447,5580),
    (1999,5581),(1925,5581),(1952,5581),(1755,5581),(1517,5581),(1475,5581),(1988,5582),(1995,5582),
    (1405,5582)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block14 : PLift (RangeResult 3670016 3932160 261378 278737) :=
  ⟨oneBlock 3670016 262144 261378 278737 [
    (1741,5582),(1588,5582),(2355,5583),(2107,5583),(2192,5583),(2290,5583),(1911,5583),(2428,5584),
    (2248,5584),(2151,5584),(2037,5584),(1771,5584),(2472,5585),(2460,5585),(2319,5585),(2179,5585),
    (2769,5586),(2348,5586),(2319,5586),(1940,5586),(2729,5587),(2447,5587),(2320,5587),(2250,5587),
    (2759,5588),(2687,5588),(2630,5588),(2615,5588),(3142,5589),(3010,5589),(2659,5589),(2363,5589),
    (2835,5590),(2518,5590),(2575,5590),(2448,5590),(3005,5591),(2829,5591),(2350,5591),(2740,5592),
    (2533,5592),(2365,5592),(2069,5592),(1886,5592),(2517,5593),(2408,5593),(2252,5593),(2182,5593),
    (2688,5594),(2521,5594),(2281,5594),(2070,5594),(1830,5594),(2296,5595),(2268,5595),(2197,5595),
    (1957,5595),(2707,5596),(2437,5596),(2197,5596),(2155,5596),(1944,5596),(2794,5597),(2705,5597),
    (2550,5597),(2451,5597),(2895,5598),(2734,5598),(2621,5598),(2240,5598),(2841,5599),(2649,5599),
    (2593,5599),(2453,5599),(2970,5600),(2720,5600),(2467,5600),(2298,5600),(2915,5601),(2693,5601),
    (2538,5601),(2228,5601),(2876,5602),(2552,5602),(2313,5602),(2172,5602),(2666,5603),(2581,5603),
    (2412,5603),(2172,5603),(2823,5604),(2639,5604),(2638,5604),(2652,5604),(3037,5605),(2752,5605),
    (2427,5605),(2342,5605),(2997,5606),(2767,5606),(2554,5606),(2230,5606),(3056,5607),(2724,5607),
    (2640,5607),(2527,5607),(944,5608)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block15 : PLift (RangeResult 3932160 4194304 278737 295947) :=
  ⟨oneBlock 3932160 262144 278737 295947 [
    (3159,5608),(2782,5608),(2654,5608),(2583,5608),(3104,5609),(2881,5609),(2909,5609),(3459,5610),
    (3008,5610),(2740,5610),(2457,5610),(2925,5611),(2571,5611),(2387,5611),(2275,5611),(2927,5612),
    (2825,5612),(2657,5612),(2486,5612),(2802,5613),(2530,5613),(2332,5613),(2176,5613),(2762,5614),
    (2346,5614),(2205,5614),(2149,5614),(1950,5614),(2369,5615),(2459,5615),(2319,5615),(2036,5615),
    (2036,5615),(2554,5616),(2376,5616),(2262,5616),(2163,5616),(2093,5616),(2628,5617),(2517,5617),
    (2348,5617),(2362,5617),(3082,5618),(2928,5618),(2801,5618),(2744,5618),(3325,5619),(3028,5619),
    (2603,5619),(2660,5619),(3074,5620),(2801,5620),(2633,5620),(2405,5620),(2963,5621),(2943,5621),
    (2860,5621),(2660,5621),(3149,5622),(2987,5622),(2747,5622),(2576,5622),(3279,5623),(3157,5623),
    (2648,5623),(3238,5624),(3201,5624),(3045,5624),(2733,5624),(3269,5625),(2848,5625),(2492,5625),
    (2394,5625),(2975,5626),(2762,5626),(2352,5626),(1983,5626),(2679,5627),(2452,5627),(2338,5627),
    (2210,5627),(1956,5627),(2738,5628),(2636,5628),(2423,5628),(2325,5628),(2211,5628),(2995,5629),
    (2878,5629),(2736,5629),(2410,5629),(2970,5630),(2722,5630),(2481,5630),(2297,5630),(3071,5631),
    (3021,5631),(2836,5631),(1851,5631)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block16 : PLift (RangeResult 4194304 4456448 295947 313085) :=
  ⟨oneBlock 4194304 262144 295947 313085 [
    (3307,5632),(3092,5632),(2837,5632),(2652,5632),(3389,5633),(3121,5633),(3007,5633),(2653,5633),
    (3306,5634),(3121,5634),(2938,5634),(2653,5634),(3195,5635),(2923,5635),(2697,5635),(2256,5635),
    (3042,5636),(2909,5636),(2485,5636),(2427,5636),(3200,5637),(2981,5637),(2768,5637),(2613,5637),
    (3230,5638),(2926,5638),(2570,5638),(2485,5638),(3290,5639),(2755,5639),(2542,5639),(2344,5639),
    (2130,5639),(2824,5640),(2401,5640),(2330,5640),(2074,5640),(2669,5641),(2600,5641),(2416,5641),
    (2316,5641),(2188,5641),(2828,5642),(2644,5642),(2316,5642),(2274,5642),(2231,5642),(2660,5643),
    (2317,5643),(2374,5643),(2260,5643),(1975,5643),(2706,5644),(2346,5644),(2331,5644),(2289,5644),
    (1976,5644),(2637,5645),(2346,5645),(2176,5645),(1948,5645),(1948,5645),(2554,5646),(2233,5646),
    (2033,5646),(2048,5646),(1821,5646),(1664,5646),(2400,5647),(2219,5647),(2332,5647),(2106,5647),
    (1835,5647),(1678,5647),(2474,5648),(2418,5648),(2191,5648),(1992,5648),(1850,5648),(2575,5649),
    (2249,5649),(2148,5649),(1822,5649),(1622,5649),(1608,5649),(2307,5650),(2150,5650),(1878,5650),
    (1751,5650),(1665,5650),(1751,5650),(2352,5651),(2335,5651),(2221,5651),(2206,5651),(2107,5651),
    (2036,5651),(2768,5652),(2676,5652),(2364,5652),(2207,5652),(2221,5652),(2999,5653),(2933,5653),
    (2677,5653),(2607,5653),(3214,5654),(603,5654)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block17 : PLift (RangeResult 4456448 4718592 313085 330177) :=
  ⟨oneBlock 4456448 262144 313085 330177 [
    (2972,5654),(2820,5654),(2678,5654),(3289,5655),(3134,5655),(2920,5655),(2650,5655),(3377,5656),
    (3120,5656),(2921,5656),(2978,5656),(3750,5657),(3406,5657),(3121,5657),(2794,5657),(3524,5658),
    (3450,5658),(3036,5658),(2637,5658),(3328,5659),(3008,5659),(2737,5659),(2524,5659),(3130,5660),
    (3009,5660),(2667,5660),(2396,5660),(3047,5661),(2767,5661),(2596,5661),(2510,5661),(2268,5661),
    (2907,5662),(2868,5662),(2810,5662),(2368,5662),(3067,5663),(3096,5663),(2925,5663),(2725,5663),
    (2297,5663),(3084,5664),(3011,5664),(2712,5664),(2683,5664),(3286,5665),(2926,5665),(2912,5665),
    (2797,5665),(3275,5666),(2969,5666),(2855,5666),(2670,5666),(3577,5667),(3213,5667),(2841,5667),
    (2885,5667),(3422,5668),(3214,5668),(2999,5668),(2642,5668),(2570,5668),(3255,5669),(3042,5669),
    (2643,5669),(2671,5669),(3314,5670),(2929,5670),(2514,5670),(2315,5670),(2129,5670),(2859,5671),
    (2701,5671),(2615,5671),(2415,5671),(2258,5671),(3176,5672),(2902,5672),(2887,5672),(2658,5672),
    (3608,5673),(3145,5673),(2759,5673),(2930,5673),(3554,5674),(3317,5674),(2917,5674),(2745,5674),
    (3413,5675),(2303,5675)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block18 : PLift (RangeResult 4718592 4980736 330177 347259) :=
  ⟨oneBlock 4718592 262144 330177 347259 [
    (3131,5675),(2946,5675),(2574,5675),(3302,5676),(3118,5676),(3190,5676),(2961,5676),(3576,5677),
    (3419,5677),(3090,5677),(2761,5677),(3322,5678),(3119,5678),(2862,5678),(2733,5678),(3352,5679),
    (3178,5679),(2962,5679),(2476,5679),(3341,5680),(2992,5680),(2991,5680),(2620,5680),(2476,5680),
    (3086,5681),(2721,5681),(2634,5681),(2477,5681),(2290,5681),(3304,5682),(3093,5682),(2606,5682),
    (2435,5682),(3191,5683),(3094,5683),(2907,5683),(2693,5683),(2249,5683),(3065,5684),(2837,5684),
    (2721,5684),(2865,5684),(2522,5684),(3169,5685),(2865,5685),(2765,5685),(2723,5685),(3357,5686),
    (2981,5686),(2852,5686),(2651,5686),(2637,5686),(3418,5687),(3225,5687),(2766,5687),(2508,5687),
    (3450,5688),(3196,5688),(3083,5688),(3168,5688),(3911,5689),(3742,5689),(3699,5689),(3212,5689),
    (4144,5690),(3614,5690),(3341,5690),(3026,5690),(3846,5691),(3657,5691),(3414,5691),(4020,5692),
    (3802,5692),(3515,5692),(3357,5692),(3980,5693),(3803,5693),(3558,5693),(3172,5693),(4212,5694),
    (4005,5694),(3545,5694),(4273,5695),(1200,5695)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block19 : PLift (RangeResult 4980736 5242880 347259 364195) :=
  ⟨oneBlock 4980736 262144 347259 364195 [
    (4154,5695),(3833,5695),(4692,5696),(4480,5696),(3876,5696),(4753,5697),(4179,5697),(3935,5697),
    (3417,5697),(4168,5698),(3964,5698),(3749,5698),(4515,5699),(4065,5699),(3664,5699),(3505,5699),
    (4116,5700),(3650,5700),(3462,5700),(4421,5701),(4052,5701),(3608,5701),(3406,5701),(4251,5702),
    (3910,5702),(3622,5702),(4340,5703),(4184,5703),(3795,5703),(3479,5703),(4243,5704),(3940,5704),
    (3495,5704),(4217,5705),(3969,5705),(3524,5705),(3538,5705),(4392,5706),(3884,5706),(3784,5706),
    (4438,5707),(4173,5707),(3841,5707),(3496,5707),(4342,5708),(3914,5708),(3684,5708),(4258,5709),
    (4001,5709),(3857,5709),(3325,5709),(4031,5710),(3743,5710),(3441,5710),(3066,5710),(3976,5711),
    (3600,5711),(3643,5711),(3542,5711),(3965,5712),(3845,5712),(3629,5712),(3413,5712),(4127,5713),
    (3846,5713),(3572,5713),(4216,5714),(929,5714)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block20 : PLift (RangeResult 5242880 5505024 364195 381113) :=
  ⟨oneBlock 5242880 262144 364195 381113 [
    (3940,5714),(3875,5714),(3876,5714),(4551,5715),(3977,5715),(3818,5715),(4597,5716),(4309,5716),
    (4079,5716),(4715,5717),(4151,5717),(3849,5717),(3748,5717),(4488,5718),(4167,5718),(4094,5718),
    (4808,5719),(4182,5719),(3966,5719),(3533,5719),(4436,5720),(4082,5720),(3851,5720),(4584,5721),
    (4371,5721),(4270,5721),(3563,5721),(4443,5722),(4098,5722),(3924,5722),(4475,5723),(4012,5723),
    (4012,5723),(3824,5723),(4782,5724),(4503,5724),(4099,5724),(4640,5725),(4360,5725),(3855,5725),
    (3667,5725),(4384,5726),(4201,5726),(3783,5726),(4661,5727),(4420,5727),(3986,5727),(3812,5727),
    (4550,5728),(4102,5728),(4102,5728),(4610,5729),(4479,5729),(4233,5729),(3857,5729),(4556,5730),
    (4205,5730),(3858,5730),(4544,5731),(4191,5731),(3816,5731),(3584,5731),(3636,5732)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block21 : PLift (RangeResult 5505024 5767168 381113 397906) :=
  ⟨oneBlock 5505024 262144 381113 397906 [
    (4179,5732),(4091,5732),(3541,5732),(4378,5733),(3933,5733),(3643,5733),(4279,5734),(3847,5734),
    (3991,5734),(3818,5734),(4267,5735),(3848,5735),(3500,5735),(3211,5735),(3967,5736),(3805,5736),
    (3559,5736),(3573,5736),(4332,5737),(3704,5737),(3574,5737),(3429,5737),(4061,5738),(3893,5738),
    (3560,5738),(3415,5738),(4107,5739),(3778,5739),(3705,5739),(3330,5739),(4139,5740),(3663,5740),
    (3503,5740),(3243,5740),(3055,5740),(3983,5741),(3591,5741),(3171,5741),(2954,5741),(3770,5742),
    (3432,5742),(3114,5742),(2940,5742),(2838,5742),(3585,5743),(3201,5743),(3056,5743),(2840,5743),
    (2607,5743),(3356,5744),(3201,5744),(2985,5744),(3014,5744),(2796,5744),(3677,5745),(3681,5745),
    (3463,5745),(3101,5745),(3840,5746),(3769,5746),(3724,5746),(3522,5746),(3088,5746),(4060,5747),
    (3712,5747),(3189,5747),(3058,5747),(3992,5748),(3654,5748),(3450,5748),(3306,5748),(4183,5749),
    (3771,5749),(1549,5749)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block22 : PLift (RangeResult 5767168 6029312 397906 414771) :=
  ⟨oneBlock 5767168 262144 397906 414771 [
    (3178,5749),(2843,5749),(2857,5749),(3635,5750),(3235,5750),(2988,5750),(2741,5750),(2538,5750),
    (3363,5751),(3207,5751),(2959,5751),(2655,5751),(2466,5751),(3482,5752),(3396,5752),(3177,5752),
    (2931,5752),(2554,5752),(3674,5753),(3207,5753),(2874,5753),(2728,5753),(2453,5753),(3445,5754),
    (3208,5754),(2888,5754),(2671,5754),(2772,5754),(2468,5754),(3565,5755),(3223,5755),(2874,5755),
    (2483,5755),(2366,5755),(3393,5756),(3108,5756),(2846,5756),(2773,5756),(2498,5756),(2628,5756),
    (3716,5757),(3442,5757),(3167,5757),(3195,5757),(2759,5757),(3836,5758),(3603,5758),(3355,5758),
    (3196,5758),(4202,5759),(4111,5759),(3880,5759),(3705,5759),(4437,5760),(4360,5760),(3981,5760),
    (3793,5760),(4500,5761),(4156,5761),(3823,5761),(3488,5761),(4489,5762),(4041,5762),(3663,5762),
    (3271,5762),(3169,5762),(3896,5763),(3751,5763),(3621,5763),(3242,5763),(3957,5764),(3811,5764),
    (3592,5764),(3475,5764),(3345,5764),(4223,5765),(3883,5765),(3709,5765),(1951,5765)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block23 : PLift (RangeResult 6029312 6291456 414771 431502) :=
  ⟨oneBlock 6029312 262144 414771 431502 [
    (4777,5766),(4175,5766),(3594,5766),(3302,5766),(4287,5767),(3682,5767),(3666,5767),(3551,5767),
    (3274,5767),(3971,5768),(3652,5768),(3377,5768),(3333,5768),(3027,5768),(4018,5769),(3522,5769),
    (3290,5769),(3101,5769),(3904,5770),(3727,5770),(3713,5770),(3450,5770),(3203,5770),(4156,5771),
    (3888,5771),(3611,5771),(3320,5771),(4203,5772),(3801,5772),(3539,5772),(3408,5772),(3161,5772),
    (4031,5773),(3846,5773),(3787,5773),(3351,5773),(4369,5774),(3978,5774),(3890,5774),(3643,5774),
    (3336,5774),(4272,5775),(3701,5775),(3410,5775),(3031,5775),(3954,5776),(3906,5776),(3805,5776),
    (3512,5776),(3265,5776),(4016,5777),(3732,5777),(3251,5777),(3061,5777),(2770,5777),(3918,5778),
    (3587,5778),(3426,5778),(3120,5778),(2931,5778),(3804,5779),(3559,5779),(3296,5779),(3208,5779),
    (2946,5779),(4070,5780),(3690,5780),(3589,5780),(3325,5780),(3005,5780),(4249,5781),(4070,5781),
    (1751,5781)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block24 : PLift (RangeResult 6291456 6553600 431502 448182) :=
  ⟨oneBlock 6291456 262144 431502 448182 [
    (3632,5781),(3458,5781),(4646,5782),(4568,5782),(4275,5782),(3896,5782),(4635,5783),(4408,5783),
    (4218,5783),(3896,5783),(5019,5784),(4569,5784),(4145,5784),(3854,5784),(4730,5785),(4322,5785),
    (4088,5785),(3548,5785),(4675,5786),(4074,5786),(3739,5786),(3197,5786),(4227,5787),(3768,5787),
    (3461,5787),(3228,5787),(3038,5787),(4069,5788),(3900,5788),(3477,5788),(3257,5788),(3010,5788),
    (4072,5789),(3755,5789),(3551,5789),(3287,5789),(2951,5789),(3858,5790),(3419,5790),(3171,5790),
    (3054,5790),(2718,5790),(3905,5791),(3712,5791),(3523,5791),(3128,5791),(3098,5791),(3952,5792),
    (3596,5792),(3406,5792),(3070,5792),(2880,5792),(3926,5793),(3641,5793),(3216,5793),(3144,5793),
    (3041,5793),(2997,5793),(3901,5794),(3598,5794),(3466,5794),(3158,5794),(2911,5794),(3860,5795),
    (3569,5795),(3496,5795),(3203,5795),(2998,5795),(3937,5796),(3716,5796),(3570,5796),(1663,5796)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block25 : PLift (RangeResult 6553600 6815744 448182 464881) :=
  ⟨oneBlock 6553600 262144 448182 464881 [
    (3106,5796),(4013,5797),(3936,5797),(3673,5797),(3365,5797),(3190,5797),(4163,5798),(3908,5798),
    (3863,5798),(3703,5798),(3366,5798),(4328,5799),(3967,5799),(3791,5799),(3645,5799),(3396,5799),
    (4478,5800),(4349,5800),(3967,5800),(3602,5800),(4584,5801),(4115,5801),(3778,5801),(3646,5801),
    (3309,5801),(4413,5802),(3939,5802),(3574,5802),(3149,5802),(3017,5802),(3947,5803),(3736,5803),
    (3574,5803),(3223,5803),(2900,5803),(3966,5804),(3487,5804),(3340,5804),(3150,5804),(3033,5804),
    (4072,5805),(3825,5805),(3810,5805),(3487,5805),(3503,5805),(4310,5806),(4221,5806),(3972,5806),
    (3561,5806),(3489,5806),(4416,5807),(3958,5807),(3914,5807),(3606,5807),(4787,5808),(4721,5808),
    (4193,5808),(3739,5808),(3504,5808),(4469,5809),(4164,5809),(3887,5809),(3592,5809),(4237,5810),
    (3887,5810),(3843,5810),(3638,5810),(3534,5810),(4116,5811)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block26 : PLift (RangeResult 6815744 7077888 464881 481615) :=
  ⟨oneBlock 6815744 262144 464881 481615 [
    (4218,5811),(4034,5811),(3712,5811),(3506,5811),(4435,5812),(4241,5812),(3844,5812),(3757,5812),
    (4732,5813),(4300,5813),(4256,5813),(4021,5813),(4036,5813),(5177,5814),(4682,5814),(4404,5814),
    (4183,5814),(5239,5815),(5021,5815),(4581,5815),(4184,5815),(5126,5816),(4787,5816),(4302,5816),
    (4347,5816),(5115,5817),(4685,5817),(4465,5817),(4406,5817),(5295,5818),(5054,5818),(5067,5818),
    (4407,5818),(5461,5819),(5172,5819),(4834,5819),(5655,5820),(5188,5820),(4937,5820),(4541,5820),
    (5645,5821),(5174,5821),(4776,5821),(4277,5821),(5488,5822),(5057,5822),(4939,5822),(4763,5822),
    (5830,5823),(5573,5823),(5278,5823),(6275,5824),(5677,5824),(5014,5824),(4809,5824),(162,5825)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block27 : PLift (RangeResult 7077888 7340032 481615 498177) :=
  ⟨oneBlock 7077888 262144 481615 498177 [
    (5897,5825),(5428,5825),(5118,5825),(6151,5826),(5767,5826),(5590,5826),(6538,5827),(6033,5827),
    (5532,5827),(4753,5827),(5615,5828),(5180,5828),(4901,5828),(5957,5829),(5491,5829),(5196,5829),
    (4945,5829),(5992,5830),(5123,5830),(4829,5830),(4490,5830),(5657,5831),(5139,5831),(4844,5831),
    (4536,5831),(5573,5832),(5140,5832),(4860,5832),(5797,5833),(5362,5833),(4979,5833),(4816,5833),
    (5832,5834),(5451,5834),(4965,5834),(4847,5834),(5747,5835),(5541,5835),(5010,5835),(4730,5835),
    (5870,5836),(5645,5836),(4981,5836),(6036,5837),(5366,5837),(5247,5837),(4850,5837),(6055,5838),
    (4742,5838)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block28 : PLift (RangeResult 7340032 7602176 498177 514705) :=
  ⟨oneBlock 7340032 262144 498177 514705 [
    (4959,5838),(4409,5838),(5587,5839),(5265,5839),(4925,5839),(4616,5839),(5812,5840),(5428,5840),
    (5207,5840),(6200,5841),(5546,5841),(5060,5841),(4677,5841),(5702,5842),(5179,5842),(4928,5842),
    (4678,5842),(5722,5843),(5430,5843),(4988,5843),(4737,5843),(6051,5844),(5521,5844),(5003,5844),
    (4473,5844),(5376,5845),(5123,5845),(4901,5845),(4591,5845),(5676,5846),(4917,5846),(4592,5846),
    (4371,5846),(5473,5847),(4874,5847),(4593,5847),(4135,5847),(4945,5848),(4949,5848),(4475,5848),
    (4476,5848),(4224,5848),(5409,5849),(5111,5849),(4743,5849),(4181,5849),(5456,5850),(4788,5850),
    (4462,5850),(3960,5850),(5269,5851),(5069,5851),(1902,5851)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block29 : PLift (RangeResult 7602176 7864320 514705 531252) :=
  ⟨oneBlock 7602176 262144 514705 531252 [
    (4689,5851),(4626,5851),(5923,5852),(5218,5852),(4553,5852),(4701,5852),(5794,5853),(5293,5853),
    (4820,5853),(4613,5853),(5710,5854),(5323,5854),(5057,5854),(4614,5854),(5862,5855),(5414,5855),
    (4910,5855),(4733,5855),(6014,5856),(5607,5856),(5074,5856),(4630,5856),(5812,5857),(5696,5857),
    (5164,5857),(4704,5857),(5773,5858),(5283,5858),(4602,5858),(4484,5858),(5509,5859),(5181,5859),
    (4795,5859),(4396,5859),(5603,5860),(5300,5860),(4589,5860),(4130,5860),(3923,5860),(5178,5861),
    (4931,5861),(4664,5861),(4575,5861),(5449,5862),(5183,5862),(4620,5862),(4191,5862),(4058,5862),
    (5498,5863),(5377,5863),(4902,5863),(4577,5863),(819,5864)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block30 : PLift (RangeResult 7864320 8126464 531252 547712) :=
  ⟨oneBlock 7864320 262144 531252 547712 [
    (5869,5864),(5199,5864),(5082,5864),(4889,5864),(6084,5865),(5646,5865),(5304,5865),(4697,5865),
    (5778,5866),(5528,5866),(5098,5866),(4683,5866),(5871,5867),(5470,5867),(5069,5867),(4847,5867),
    (6143,5868),(5456,5868),(5040,5868),(4700,5868),(5821,5869),(5545,5869),(5131,5869),(4997,5869),
    (5988,5870),(5517,5870),(5028,5870),(4790,5870),(5830,5871),(5311,5871),(4969,5871),(4658,5871),
    (5611,5872),(5030,5872),(4970,5872),(4525,5872),(4302,5872),(5750,5873),(5431,5873),(4957,5873),
    (4674,5873),(5725,5874),(5209,5874),(4764,5874),(4260,5874),(5328,5875),(4839,5875),(4602,5875),
    (4245,5875),(3993,5875),(3891,5876)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block31 : PLift (RangeResult 8126464 8388608 547712 564163) :=
  ⟨oneBlock 8126464 262144 547712 564163 [
    (5436,5876),(4915,5876),(4454,5876),(3979,5876),(5189,5877),(4781,5877),(4618,5877),(4396,5877),
    (4247,5877),(5342,5878),(4901,5878),(4605,5878),(4485,5878),(5643,5879),(5155,5879),(4679,5879),
    (4516,5879),(4397,5879),(5738,5880),(5408,5880),(4948,5880),(4665,5880),(5816,5881),(5350,5881),
    (5305,5881),(4844,5881),(5925,5882),(5455,5882),(4875,5882),(4622,5882),(4340,5882),(5543,5883),
    (5545,5883),(4861,5883),(4490,5883),(5666,5884),(5487,5884),(5025,5884),(4743,5884),(6087,5885),
    (5473,5885),(5041,5885),(4700,5885),(4565,5885),(5825,5886),(5801,5886),(5161,5886),(4537,5886),
    (5709,5887),(5192,5887),(5103,5887),(4561,5887)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block32 : PLift (RangeResult 8388608 8650752 564163 580619) :=
  ⟨oneBlock 8388608 262144 564163 580619 [
    (5943,5888),(5684,5888),(5179,5888),(4716,5888),(4375,5888),(5719,5889),(5373,5889),(4911,5889),
    (4450,5889),(5544,5890),(5180,5890),(4436,5890),(4213,5890),(4034,5890),(5355,5891),(4973,5891),
    (4466,5891),(4139,5891),(3960,5891),(5450,5892),(5242,5892),(4884,5892),(4616,5892),(4184,5892),
    (5559,5893),(5227,5893),(4841,5893),(4691,5893),(4572,5893),(5743,5894),(5437,5894),(5184,5894),
    (4811,5894),(5986,5895),(5721,5895),(5274,5895),(4723,5895),(6243,5896),(6095,5896),(5647,5896),
    (5275,5896),(6472,5897),(6021,5897),(5724,5897),(5544,5897),(6670,5898),(6127,5898),(5560,5898),
    (5396,5898),(6571,5899),(4,5899)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block33 : PLift (RangeResult 8650752 8912896 580619 597016) :=
  ⟨oneBlock 8650752 262144 580619 597016 [
    (6020,5899),(6023,5899),(5726,5899),(6665,5900),(6084,5900),(5458,5900),(5383,5900),(6596,5901),
    (6160,5901),(5698,5901),(5324,5901),(6825,5902),(6504,5902),(6086,5902),(5639,5902),(6875,5903),
    (6207,5903),(5864,5903),(5550,5903),(7059,5904),(6566,5904),(5969,5904),(7645,5905),(6851,5905),
    (6299,5905),(5911,5905),(6994,5906),(6553,5906),(6031,5906),(5793,5906),(6730,5907),(6152,5907),
    (5928,5907),(7167,5908),(6467,5908),(5779,5908),(5630,5908),(6919,5909),(6438,5909),(5900,5909),
    (5556,5909),(6432,5910),(688,5910)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block34 : PLift (RangeResult 8912896 9175040 597016 613334) :=
  ⟨oneBlock 8912896 262144 597016 613334 [
    (6199,5910),(5886,5910),(5647,5910),(7049,5911),(6619,5911),(6127,5911),(5633,5911),(7054,5912),
    (6097,5912),(5829,5912),(5231,5912),(6536,5913),(6323,5913),(6024,5913),(5769,5913),(6601,5914),
    (5921,5914),(5427,5914),(5113,5914),(6291,5915),(5892,5915),(5398,5915),(5159,5915),(6446,5916),
    (5788,5916),(5399,5916),(5130,5916),(4771,5916),(6077,5917),(5774,5917),(5610,5917),(5145,5917),
    (6427,5918),(6194,5918),(5356,5918),(4907,5918),(6177,5919),(5671,5919),(5402,5919),(5357,5919),
    (5103,5919),(6332,5920),(5687,5920),(5193,5920),(4954,5920),(1419,5921)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block35 : PLift (RangeResult 9175040 9437184 613334 629686) :=
  ⟨oneBlock 9175040 262144 613334 629686 [
    (6175,5921),(6018,5921),(5673,5921),(5300,5921),(6655,5922),(6064,5922),(5704,5922),(5405,5922),
    (5241,5922),(6721,5923),(6305,5923),(5900,5923),(5331,5923),(6981,5924),(6680,5924),(5916,5924),
    (5587,5924),(6852,5925),(6426,5925),(5857,5925),(5513,5925),(6932,5926),(6368,5926),(6143,5926),
    (5528,5926),(6967,5927),(6384,5927),(6084,5927),(5515,5927),(7167,5928),(6700,5928),(6310,5928),
    (5950,5928),(7023,5929),(6521,5929),(6206,5929),(5607,5929),(6892,5930),(6313,5930),(5952,5930),
    (5623,5930),(6763,5931),(2892,5931)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block36 : PLift (RangeResult 9437184 9699328 629686 646005) :=
  ⟨oneBlock 9437184 262144 629686 646005 [
    (5926,5931),(5579,5931),(5218,5931),(6514,5932),(5819,5932),(5505,5932),(5310,5932),(6683,5933),
    (5986,5933),(5745,5933),(5386,5933),(4756,5933),(6613,5934),(6212,5934),(5597,5934),(5162,5934),
    (6348,5935),(6228,5935),(5778,5935),(5538,5935),(6653,5936),(6485,5936),(5749,5936),(5373,5936),
    (5179,5936),(6809,5937),(6681,5937),(6125,5937),(5825,5937),(6995,5938),(6472,5938),(6006,5938),
    (5796,5938),(7076,5939),(6487,5939),(6263,5939),(5917,5939),(7216,5940),(6805,5940),(6444,5940),
    (6068,5940),(7387,5941),(6430,5941)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block37 : PLift (RangeResult 9699328 9961472 646005 662226) :=
  ⟨oneBlock 9699328 262144 646005 662226 [
    (6069,5941),(5679,5941),(7167,5942),(6506,5942),(6101,5942),(6010,5942),(7413,5943),(6943,5943),
    (6448,5943),(5801,5943),(7267,5944),(6539,5944),(6088,5944),(5607,5944),(7032,5945),(6706,5945),
    (6419,5945),(5999,5945),(7158,5946),(7158,5946),(6586,5946),(6045,5946),(7284,5947),(6692,5947),
    (5941,5947),(5821,5947),(5384,5947),(6718,5948),(6108,5948),(5596,5948),(5355,5948),(6979,5949),
    (6274,5949),(5777,5949),(5296,5949),(4950,5949),(6263,5950),(5853,5950),(5583,5950),(5342,5950),
    (6569,5951),(5618,5951)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block38 : PLift (RangeResult 9961472 10223616 662226 678426) :=
  ⟨oneBlock 9961472 262144 662226 678426 [
    (5625,5951),(5298,5951),(4846,5951),(6318,5952),(5720,5952),(5194,5952),(4847,5952),(4456,5952),
    (5901,5953),(5391,5953),(5209,5953),(4803,5953),(4683,5953),(4321,5953),(5832,5954),(5587,5954),
    (5376,5954),(5015,5954),(4728,5954),(6244,5955),(5965,5955),(5301,5955),(5001,5955),(4865,5955),
    (6430,5956),(5890,5956),(5574,5956),(4881,5956),(4760,5956),(6195,5957),(5831,5957),(5530,5957),
    (5062,5957),(4761,5957),(6457,5958),(6088,5958),(5606,5958),(5304,5958),(4778,5958),(6265,5959),
    (5743,5959),(5321,5959),(5034,5959),(4386,5959),(5789,5960),(5593,5960),(5065,5960),(4583,5960),
    (4070,5960),(622,5961)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block39 : PLift (RangeResult 10223616 10485760 678426 694716) :=
  ⟨oneBlock 10223616 262144 678426 694716 [
    (5745,5961),(5624,5961),(5458,5961),(4855,5961),(4433,5961),(5980,5962),(5731,5962),(5399,5962),
    (5142,5962),(4902,5962),(4690,5962),(6152,5963),(5535,5963),(5264,5963),(4918,5963),(4298,5963),
    (5991,5964),(5266,5964),(5129,5964),(4858,5964),(4526,5964),(6312,5965),(5900,5965),(5402,5965),
    (4859,5965),(4542,5965),(4330,5965),(5912,5966),(5659,5966),(5101,5966),(4739,5966),(4542,5966),
    (6143,5967),(6084,5967),(5796,5967),(5207,5967),(4891,5967),(6632,5968),(6084,5968),(5872,5968),
    (5375,5968),(4922,5968),(6667,5969),(6131,5969),(5692,5969),(5421,5969),(5270,5969),(6855,5970),
    (1908,5970)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block40 : PLift (RangeResult 10485760 10747904 694716 710976) :=
  ⟨oneBlock 10485760 262144 694716 710976 [
    (6217,5970),(6041,5970),(5603,5970),(7132,5971),(6767,5971),(6359,5971),(5755,5971),(5151,5971),
    (6655,5972),(6255,5972),(6088,5972),(5650,5972),(5394,5972),(7053,5973),(6694,5973),(5939,5973),
    (5470,5973),(7164,5974),(6620,5974),(6015,5974),(5622,5974),(5335,5974),(6672,5975),(6515,5975),
    (6107,5975),(5563,5975),(7160,5976),(6834,5976),(6395,5976),(5927,5976),(5760,5976),(7560,5977),
    (7107,5977),(6774,5977),(6230,5977),(7793,5978),(7562,5978),(7244,5978),(6610,5978),(7904,5979),
    (5448,5979)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block41 : PLift (RangeResult 10747904 11010048 710976 727128) :=
  ⟨oneBlock 10747904 262144 710976 727128 [
    (7032,5979),(6565,5979),(7925,5980),(7111,5980),(6536,5980),(6309,5980),(5447,5980),(7144,5981),
    (6810,5981),(6356,5981),(5932,5981),(7377,5982),(6901,5982),(6448,5982),(6281,5982),(5933,5982),
    (7459,5983),(7009,5983),(6509,5983),(5995,5983),(7465,5984),(6919,5984),(6465,5984),(6223,5984),
    (5874,5984),(7396,5985),(6845,5985),(6693,5985),(6148,5985),(7735,5986),(7406,5986),(6876,5986),
    (6634,5986),(8104,5987),(7408,5987),(7089,5987),(6378,5987),(7898,5988),(3509,5988)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block42 : PLift (RangeResult 11010048 11272192 727128 743287) :=
  ⟨oneBlock 11010048 262144 727128 743287 [
    (7006,5988),(6363,5988),(5894,5988),(7495,5989),(6895,5989),(6592,5989),(6168,5989),(5819,5989),
    (7774,5990),(7260,5990),(6821,5990),(6441,5990),(7947,5991),(7716,5991),(7140,5991),(6943,5991),
    (8468,5992),(7248,5992),(6747,5992),(6111,5992),(8034,5993),(7476,5993),(7158,5993),(6627,5993),
    (8617,5994),(8205,5994),(7387,5994),(7008,5994),(8395,5995),(7752,5995),(7252,5995),(6523,5995),
    (8083,5996),(7693,5996),(7374,5996),(6919,5996),(2793,5997)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block43 : PLift (RangeResult 11272192 11534336 743287 759401) :=
  ⟨oneBlock 11272192 262144 743287 759401 [
    (7876,5997),(7163,5997),(6844,5997),(6723,5997),(7883,5998),(7255,5998),(7028,5998),(6481,5998),
    (6360,5998),(7677,5999),(6969,5999),(6664,5999),(6331,5999),(7789,6000),(7212,6000),(6575,6000),
    (6241,6000),(7627,6001),(7412,6001),(6803,6001),(6212,6001),(5998,6001),(7680,6002),(6821,6002),
    (6440,6002),(6121,6002),(5560,6002),(7580,6003),(7140,6003),(7004,6003),(6487,6003),(7859,6004),
    (7279,6004),(6959,6004),(6336,6004),(5713,6004),(7243,6005),(6799,6005)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block44 : PLift (RangeResult 11534336 11796480 759401 775549) :=
  ⟨oneBlock 11534336 262144 759401 775549 [
    (6788,6005),(6581,6005),(8479,6006),(7844,6006),(7266,6006),(6855,6006),(8273,6007),(7997,6007),
    (7434,6007),(6826,6007),(6705,6007),(8569,6008),(8515,6008),(7649,6008),(6751,6008),(8257,6009),
    (8182,6009),(7665,6009),(7057,6009),(8354,6010),(7864,6010),(7241,6010),(7149,6010),(8619,6011),
    (7972,6011),(7394,6011),(6785,6011),(8534,6012),(8019,6012),(7411,6012),(6847,6012),(8571,6013),
    (7640,6013),(7731,6013),(2320,6013)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block45 : PLift (RangeResult 11796480 12058624 775549 791652) :=
  ⟨oneBlock 11796480 262144 775549 791652 [
    (6919,6013),(8820,6014),(8159,6014),(7733,6014),(7124,6014),(8599,6015),(7734,6015),(7202,6015),
    (6759,6015),(8834,6016),(7979,6016),(7812,6016),(7172,6016),(8733,6017),(8331,6017),(7692,6017),
    (7112,6017),(9380,6018),(8409,6018),(8027,6018),(7800,6018),(9462,6019),(8548,6019),(7892,6019),
    (7526,6019),(9241,6020),(8214,6020),(7863,6020),(7268,6020),(8867,6021),(8154,6021),(7621,6021),
    (5158,6021)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block46 : PLift (RangeResult 12058624 12320768 791652 807738) :=
  ⟨oneBlock 12058624 262144 791652 807738 [
    (9217,6022),(8811,6022),(8018,6022),(7378,6022),(8925,6023),(8142,6023),(7669,6023),(7349,6023),
    (8962,6024),(8204,6024),(7793,6024),(7640,6024),(9274,6025),(8404,6025),(7931,6025),(7153,6025),
    (8884,6026),(8085,6026),(7475,6026),(7536,6026),(6986,6026),(8724,6027),(8224,6027),(7583,6027),
    (6835,6027),(8822,6028),(8119,6028),(7752,6028),(6913,6028),(8874,6029),(8547,6029),(8044,6029),
    (3871,6029)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block47 : PLift (RangeResult 12320768 12582912 807738 823749) :=
  ⟨oneBlock 12320768 262144 807738 823749 [
    (7652,6029),(9218,6030),(8350,6030),(7633,6030),(7098,6030),(9056,6031),(9223,6031),(8382,6031),
    (7848,6031),(9536,6032),(8918,6032),(8659,6032),(10489,6033),(9501,6033),(8874,6033),(8324,6033),
    (9977,6034),(9120,6034),(8815,6034),(8142,6034),(9603,6035),(8495,6035),(7991,6035),(7884,6035),
    (9687,6036),(8527,6036),(8084,6036),(7702,6036),(9174,6037),(8529,6037),(1653,6037)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block48 : PLift (RangeResult 12582912 12845056 823749 839845) :=
  ⟨oneBlock 12582912 262144 823749 839845 [
    (7793,6037),(7535,6037),(9104,6038),(8790,6038),(8164,6038),(7689,6038),(9585,6039),(8960,6039),
    (8318,6039),(7614,6039),(9149,6040),(8594,6040),(8289,6040),(7646,6040),(9722,6041),(8580,6041),
    (8627,6041),(8107,6041),(9957,6042),(9485,6042),(8690,6042),(10683,6043),(9991,6043),(9456,6043),
    (8691,6043),(10492,6044),(9779,6044),(8968,6044),(8616,6044),(5070,6045)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block49 : PLift (RangeResult 12845056 13107200 839845 855732) :=
  ⟨oneBlock 12845056 262144 839845 855732 [
    (9930,6045),(9536,6045),(8984,6045),(10829,6046),(9644,6046),(9278,6046),(10421,6047),(9646,6047),
    (8927,6047),(8269,6047),(9908,6048),(9265,6048),(8622,6048),(7933,6048),(9762,6049),(8777,6049),
    (8179,6049),(7965,6049),(9724,6050),(9452,6050),(8564,6050),(7920,6050),(9517,6051),(9132,6051),
    (7876,6051),(7293,6051),(9339,6052),(8475,6052),(7755,6052),(1222,6052)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block50 : PLift (RangeResult 13107200 13369344 855732 871735) :=
  ⟨oneBlock 13107200 262144 855732 871735 [
    (7238,6052),(8901,6053),(8308,6053),(8001,6053),(7480,6053),(6974,6053),(8802,6054),(7926,6054),
    (7313,6054),(7083,6054),(8992,6055),(8633,6055),(8127,6055),(7544,6055),(7115,6055),(9138,6056),
    (8343,6056),(7683,6056),(7193,6056),(8960,6057),(8360,6057),(7992,6057),(7424,6057),(6887,6057),
    (8569,6058),(8193,6058),(7870,6058),(7517,6058),(9006,6059),(8715,6059),(7995,6059),(7381,6059),
    (6481,6059)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block51 : PLift (RangeResult 13369344 13631488 871735 887642) :=
  ⟨oneBlock 13369344 262144 871735 887642 [
    (9299,6060),(8640,6060),(7935,6060),(7458,6060),(9435,6061),(8642,6061),(7935,6061),(7353,6061),
    (7046,6061),(8843,6062),(8060,6062),(7477,6062),(6816,6062),(8758,6063),(8200,6063),(7463,6063),
    (7124,6063),(6711,6063),(8411,6064),(8033,6064),(7372,6064),(6788,6064),(6419,6064),(8204,6065),
    (7727,6065),(7112,6065),(6759,6065),(6374,6065),(8304,6066),(7989,6066),(7359,6066),(7220,6066),
    (6914,6066),(7964,6067)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block52 : PLift (RangeResult 13631488 13893632 887642 903648) :=
  ⟨oneBlock 13631488 262144 887642 903648 [
    (8168,6067),(7652,6067),(7176,6067),(6700,6067),(8809,6068),(8684,6068),(8084,6068),(7438,6068),
    (9401,6069),(8623,6069),(8178,6069),(7793,6069),(7317,6069),(8978,6070),(8194,6070),(8057,6070),
    (7395,6070),(6949,6070),(8755,6071),(8288,6071),(8150,6071),(7657,6071),(9592,6072),(8921,6072),
    (8274,6072),(7567,6072),(7059,6072),(9492,6073),(8907,6073),(8076,6073),(7783,6073),(9776,6074),
    (251,6074)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block53 : PLift (RangeResult 13893632 14155776 903648 919552) :=
  ⟨oneBlock 13893632 262144 903648 919552 [
    (9165,6074),(9062,6074),(8508,6074),(10615,6075),(9725,6075),(9017,6075),(8433,6075),(9914,6076),
    (9157,6076),(8388,6076),(7788,6076),(6972,6076),(9076,6077),(8343,6077),(7743,6077),(7327,6077),
    (9698,6078),(8899,6078),(8067,6078),(7344,6078),(6959,6078),(9106,6079),(8685,6079),(8100,6079),
    (7576,6079),(7068,6079),(9499,6080),(8732,6080),(8101,6080),(7840,6080),(7237,6081)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block54 : PLift (RangeResult 14155776 14417920 919552 935512) :=
  ⟨oneBlock 14155776 262144 919552 935512 [
    (9200,6081),(8519,6081),(8056,6081),(7302,6081),(9220,6082),(8335,6082),(7765,6082),(7257,6082),
    (6748,6082),(8797,6083),(8398,6083),(7859,6083),(7382,6083),(6841,6083),(9051,6084),(8601,6084),
    (8307,6084),(7737,6084),(9674,6085),(8987,6085),(8648,6085),(7800,6085),(7430,6085),(9528,6086),
    (9390,6086),(9019,6086),(8233,6086),(10415,6087),(9962,6087),(9545,6087),(8138,6087)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block55 : PLift (RangeResult 14417920 14680064 935512 951351) :=
  ⟨oneBlock 14417920 262144 935512 951351 [
    (10704,6088),(9824,6088),(9069,6088),(8622,6088),(10599,6089),(9780,6089),(9102,6089),(8823,6089),
    (8083,6089),(9930,6090),(9273,6090),(8501,6090),(8038,6090),(9999,6091),(9274,6091),(8827,6091),
    (8271,6091),(10485,6092),(9986,6092),(9245,6092),(8843,6092),(7995,6092),(9907,6093),(8984,6093),
    (8506,6093),(7502,6093),(9868,6094),(9248,6094),(4856,6094)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block56 : PLift (RangeResult 14680064 14942208 951351 967230) :=
  ⟨oneBlock 14680064 262144 951351 967230 [
    (8360,6094),(7998,6094),(10215,6095),(9235,6095),(8663,6095),(8153,6095),(10377,6096),(9777,6096),
    (9082,6096),(8587,6096),(8201,6096),(10572,6097),(9794,6097),(9098,6097),(8775,6097),(10439,6098),
    (9703,6098),(9162,6098),(9147,6098),(10757,6099),(10122,6099),(9302,6099),(8360,6099),(10626,6100),
    (9845,6100),(9011,6100),(8439,6100),(7774,6100),(2570,6101)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block57 : PLift (RangeResult 14942208 15204352 967230 983029) :=
  ⟨oneBlock 14942208 262144 967230 983029 [
    (9780,6101),(9445,6101),(8394,6101),(7730,6101),(9853,6102),(8937,6102),(8735,6102),(7917,6102),
    (7436,6102),(9599,6103),(9109,6103),(8551,6103),(8026,6103),(10209,6104),(9512,6104),(8692,6104),
    (7966,6104),(7625,6104),(10016,6105),(9112,6105),(8446,6105),(7998,6105),(7441,6105),(9436,6106),
    (8959,6106),(8247,6106),(8184,6106),(7690,6106),(9538,6107),(8681,6107),(880,6107)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block58 : PLift (RangeResult 15204352 15466496 983029 998840) :=
  ⟨oneBlock 15204352 262144 983029 998840 [
    (7895,6107),(7288,6107),(9638,6108),(8899,6108),(8482,6108),(8157,6108),(7677,6108),(9878,6109),
    (9489,6109),(9010,6109),(8297,6109),(7802,6109),(9980,6110),(9460,6110),(8810,6110),(7989,6110),
    (7571,6110),(9849,6111),(9415,6111),(8440,6111),(7696,6111),(9670,6112),(9045,6112),(8116,6112),
    (7590,6112),(7217,6112),(9306,6113),(8490,6113),(7947,6113),(7358,6113),(5683,6113)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block59 : PLift (RangeResult 15466496 15728640 998840 1014733) :=
  ⟨oneBlock 15466496 262144 998840 1014733 [
    (6710,6113),(8865,6114),(8320,6114),(7871,6114),(7329,6114),(7143,6114),(9399,6115),(9128,6115),
    (8508,6115),(8104,6115),(7501,6115),(9997,6116),(9532,6116),(8819,6116),(8199,6116),(8122,6116),
    (10052,6117),(9503,6117),(8898,6117),(8386,6117),(10602,6118),(9799,6118),(9179,6118),(8946,6118),
    (8342,6118),(10239,6119),(9770,6119),(8885,6119),(8654,6119),(7342,6119)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block60 : PLift (RangeResult 15728640 15990784 1014733 1030567) :=
  ⟨oneBlock 15728640 262144 1014733 1030567 [
    (10070,6120),(9538,6120),(8996,6120),(8345,6120),(10503,6121),(9602,6121),(9122,6121),(8268,6121),
    (7509,6121),(9953,6122),(9061,6122),(8751,6122),(8192,6122),(7743,6122),(10644,6123),(10103,6123),
    (9450,6123),(8985,6123),(11118,6124),(10229,6124),(9374,6124),(9018,6124),(8599,6124),(10786,6125),
    (9904,6125),(9221,6125),(8786,6125),(10274,6126)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block61 : PLift (RangeResult 15990784 16252928 1030567 1046324) :=
  ⟨oneBlock 15990784 262144 1030567 1046324 [
    (10317,6126),(9627,6126),(8803,6126),(8260,6126),(10524,6127),(9861,6127),(9146,6127),(8122,6127),
    (7671,6127),(10237,6128),(9599,6128),(8931,6128),(8480,6128),(10416,6129),(9864,6129),(9228,6129),
    (8621,6129),(8451,6129),(10191,6130),(9509,6130),(8717,6130),(8172,6130),(7629,6130),(10029,6131),
    (9634,6131),(9231,6131),(8439,6131),(8049,6131),(6386,6132)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block62 : PLift (RangeResult 16252928 16515072 1046324 1062101) :=
  ⟨oneBlock 16252928 262144 1046324 1062101 [
    (9884,6132),(9481,6132),(9015,6132),(8191,6132),(10574,6133),(9996,6133),(9576,6133),(8581,6133),
    (7587,6133),(10007,6134),(9096,6134),(8691,6134),(7915,6134),(7292,6134),(9798,6135),(9144,6135),
    (8584,6135),(8149,6135),(7542,6135),(9791,6136),(9472,6136),(9224,6136),(8274,6136),(7544,6136),
    (10048,6137),(9489,6137),(8868,6137),(8727,6137),(8167,6137),(3437,6138)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block63 : PLift (RangeResult 16515072 16777216 1062101 1077871) :=
  ⟨oneBlock 16515072 262144 1062101 1077871 [
    (10276,6138),(9491,6138),(8791,6138),(8169,6138),(10049,6139),(9493,6139),(8932,6139),(7999,6139),
    (7781,6139),(7563,6139),(9950,6140),(9494,6140),(9043,6140),(8234,6140),(7704,6140),(10161,6141),
    (9745,6141),(8905,6141),(8577,6141),(7909,6141),(10434,6142),(9482,6142),(8875,6142),(8345,6142),
    (7972,6142),(10381,6143),(9733,6143),(9297,6143),(8549,6143),(810,6143)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block64 : PLift (RangeResult 16777216 17039360 1077871 1093705) :=
  ⟨oneBlock 16777216 262144 1077871 1093705 [
    (11073,6144),(10280,6144),(10186,6144),(9065,6144),(9019,6144),(11301,6145),(10577,6145),(9659,6145),
    (8786,6145),(8287,6145),(10875,6146),(9722,6146),(9317,6146),(8804,6146),(11115,6147),(10301,6147),
    (9818,6147),(9334,6147),(9148,6147),(11936,6148),(11035,6148),(10505,6148),(9944,6148),(12194,6149),
    (11582,6149),(8281,6149)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block65 : PLift (RangeResult 17039360 17301504 1093705 1109376) :=
  ⟨oneBlock 17039360 262144 1093705 1109376 [
    (10411,6149),(9556,6149),(11783,6150),(11382,6150),(10696,6150),(10103,6150),(12431,6151),(11509,6151),
    (10666,6151),(9950,6151),(12190,6152),(11230,6152),(10247,6152),(9296,6152),(8423,6152),(10749,6153),
    (10015,6153),(9298,6153),(8798,6153),(11475,6154),(10657,6154),(10032,6154),(9128,6154),(8643,6154),
    (11126,6155),(2350,6155)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block66 : PLift (RangeResult 17301504 17563648 1109376 1125209) :=
  ⟨oneBlock 17301504 262144 1109376 1125209 [
    (10649,6155),(10097,6155),(9925,6155),(12664,6156),(11893,6156),(10723,6156),(9864,6156),(9193,6156),
    (11878,6157),(11147,6157),(10787,6157),(10318,6157),(12449,6158),(11773,6158),(11023,6158),(10071,6158),
    (12770,6159),(12399,6159),(11853,6159),(11275,6159),(13201,6160),(12277,6160),(11964,6160),(1951,6160)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block67 : PLift (RangeResult 17563648 17825792 1125209 1140879) :=
  ⟨oneBlock 17563648 262144 1125209 1140879 [
    (10872,6160),(13399,6161),(12747,6161),(11685,6161),(10795,6161),(13221,6162),(12703,6162),(11796,6162),
    (10734,6162),(12856,6163),(12048,6163),(11533,6163),(10705,6163),(12787,6164),(12129,6164),(11190,6164),
    (10050,6164),(12375,6165),(11740,6165),(11255,6165),(10771,6165),(13306,6166),(1447,6166)] (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def block68 : PLift (RangeResult 17825792 18000000 1140879 1151367) :=
  ⟨oneBlock 17825792 174208 1140879 1151367 [
    (12077,6166),(11101,6166),(10241,6166),(12455,6167),(12042,6167),(11321,6167),(10540,6167),(12887,6168),
    (11793,6168),(11261,6168),(10839,6168),(13522,6169),(13156,6169),(12546,6169),(8427,6169)] (by decide) (by decide) (by decide +kernel)⟩

private theorem complete : RangeResult 0 18000000 0 1151367 :=
  (join_result (join_result (join_result (join_result (join_result (join_result block0.down block1.down) (join_result block2.down block3.down)) (join_result (join_result block4.down block5.down) (join_result block6.down block7.down))) (join_result (join_result (join_result block8.down block9.down) (join_result block10.down block11.down)) (join_result (join_result block12.down block13.down) (join_result block14.down (join_result block15.down block16.down))))) (join_result (join_result (join_result (join_result block17.down block18.down) (join_result block19.down block20.down)) (join_result (join_result block21.down block22.down) (join_result block23.down block24.down))) (join_result (join_result (join_result block25.down block26.down) (join_result block27.down block28.down)) (join_result (join_result block29.down block30.down) (join_result block31.down (join_result block32.down block33.down)))))) (join_result (join_result (join_result (join_result (join_result block34.down block35.down) (join_result block36.down block37.down)) (join_result (join_result block38.down block39.down) (join_result block40.down block41.down))) (join_result (join_result (join_result block42.down block43.down) (join_result block44.down block45.down)) (join_result (join_result block46.down block47.down) (join_result block48.down (join_result block49.down block50.down))))) (join_result (join_result (join_result (join_result block51.down block52.down) (join_result block53.down block54.down)) (join_result (join_result block55.down block56.down) (join_result block57.down (join_result block58.down block59.down)))) (join_result (join_result (join_result block60.down block61.down) (join_result block62.down block63.down)) (join_result (join_result block64.down block65.down) (join_result block66.down (join_result block67.down block68.down)))))))

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H3

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2.H3 := by
  intro p lower upper _
  exact (OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H3.complete (by rfl)).2 p lower (Nat.zero_le _) upper
