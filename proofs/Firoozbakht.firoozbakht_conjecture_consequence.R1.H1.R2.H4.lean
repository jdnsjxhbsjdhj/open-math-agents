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


namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H4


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


private def CountStep (lo hi a b : ℕ) : Prop :=
  Nat.count Nat.Prime lo = a → Nat.count Nat.Prime hi = b

private theorem join_count {lo mid hi a b c : ℕ}
    (h1 : CountStep lo mid a b) (h2 : CountStep mid hi b c) : CountStep lo hi a c :=
  fun start => h2 (h1 start)

private theorem oneCountBlock (lo w a b : ℕ)
    (hsize : w ≤ 262144) (hbound : lo + w ≤ NMax)
    (hcheck : a + segCount (sieveW lo w ds) 0 w = b) :
    CountStep lo (lo + w) a b := by
  intro start
  rw [Nat.count_add Nat.Prime lo w, start, ← hcheck, segCount_eq _ _ hsize]
  congr 1
  exact count_congr_lt (fun t ht => by
    simpa [Nat.zero_add] using (testBit_sieveW_ds hbound t ht).symm)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock0 : PLift (CountStep 0 262144 0 23000) :=
  ⟨oneCountBlock 0 262144 0 23000 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock1 : PLift (CountStep 262144 524288 23000 43390) :=
  ⟨oneCountBlock 262144 262144 23000 43390 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock2 : PLift (CountStep 524288 786432 43390 62946) :=
  ⟨oneCountBlock 524288 262144 43390 62946 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock3 : PLift (CountStep 786432 1048576 62946 82025) :=
  ⟨oneCountBlock 786432 262144 62946 82025 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock4 : PLift (CountStep 1048576 1310720 82025 100786) :=
  ⟨oneCountBlock 1048576 262144 82025 100786 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock5 : PLift (CountStep 1310720 1572864 100786 119268) :=
  ⟨oneCountBlock 1310720 262144 100786 119268 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock6 : PLift (CountStep 1572864 1835008 119268 137524) :=
  ⟨oneCountBlock 1572864 262144 119268 137524 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock7 : PLift (CountStep 1835008 2097152 137524 155611) :=
  ⟨oneCountBlock 1835008 262144 137524 155611 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock8 : PLift (CountStep 2097152 2359296 155611 173514) :=
  ⟨oneCountBlock 2097152 262144 155611 173514 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock9 : PLift (CountStep 2359296 2621440 173514 191308) :=
  ⟨oneCountBlock 2359296 262144 173514 191308 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock10 : PLift (CountStep 2621440 2883584 191308 209014) :=
  ⟨oneCountBlock 2621440 262144 191308 209014 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock11 : PLift (CountStep 2883584 3145728 209014 226549) :=
  ⟨oneCountBlock 2883584 262144 209014 226549 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock12 : PLift (CountStep 3145728 3407872 226549 244069) :=
  ⟨oneCountBlock 3145728 262144 226549 244069 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock13 : PLift (CountStep 3407872 3670016 244069 261378) :=
  ⟨oneCountBlock 3407872 262144 244069 261378 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock14 : PLift (CountStep 3670016 3932160 261378 278737) :=
  ⟨oneCountBlock 3670016 262144 261378 278737 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock15 : PLift (CountStep 3932160 4194304 278737 295947) :=
  ⟨oneCountBlock 3932160 262144 278737 295947 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock16 : PLift (CountStep 4194304 4456448 295947 313085) :=
  ⟨oneCountBlock 4194304 262144 295947 313085 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock17 : PLift (CountStep 4456448 4718592 313085 330177) :=
  ⟨oneCountBlock 4456448 262144 313085 330177 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock18 : PLift (CountStep 4718592 4980736 330177 347259) :=
  ⟨oneCountBlock 4718592 262144 330177 347259 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock19 : PLift (CountStep 4980736 5242880 347259 364195) :=
  ⟨oneCountBlock 4980736 262144 347259 364195 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock20 : PLift (CountStep 5242880 5505024 364195 381113) :=
  ⟨oneCountBlock 5242880 262144 364195 381113 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock21 : PLift (CountStep 5505024 5767168 381113 397906) :=
  ⟨oneCountBlock 5505024 262144 381113 397906 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock22 : PLift (CountStep 5767168 6029312 397906 414771) :=
  ⟨oneCountBlock 5767168 262144 397906 414771 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock23 : PLift (CountStep 6029312 6291456 414771 431502) :=
  ⟨oneCountBlock 6029312 262144 414771 431502 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock24 : PLift (CountStep 6291456 6553600 431502 448182) :=
  ⟨oneCountBlock 6291456 262144 431502 448182 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock25 : PLift (CountStep 6553600 6815744 448182 464881) :=
  ⟨oneCountBlock 6553600 262144 448182 464881 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock26 : PLift (CountStep 6815744 7077888 464881 481615) :=
  ⟨oneCountBlock 6815744 262144 464881 481615 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock27 : PLift (CountStep 7077888 7340032 481615 498177) :=
  ⟨oneCountBlock 7077888 262144 481615 498177 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock28 : PLift (CountStep 7340032 7602176 498177 514705) :=
  ⟨oneCountBlock 7340032 262144 498177 514705 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock29 : PLift (CountStep 7602176 7864320 514705 531252) :=
  ⟨oneCountBlock 7602176 262144 514705 531252 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock30 : PLift (CountStep 7864320 8126464 531252 547712) :=
  ⟨oneCountBlock 7864320 262144 531252 547712 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock31 : PLift (CountStep 8126464 8388608 547712 564163) :=
  ⟨oneCountBlock 8126464 262144 547712 564163 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock32 : PLift (CountStep 8388608 8650752 564163 580619) :=
  ⟨oneCountBlock 8388608 262144 564163 580619 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock33 : PLift (CountStep 8650752 8912896 580619 597016) :=
  ⟨oneCountBlock 8650752 262144 580619 597016 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock34 : PLift (CountStep 8912896 9175040 597016 613334) :=
  ⟨oneCountBlock 8912896 262144 597016 613334 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock35 : PLift (CountStep 9175040 9437184 613334 629686) :=
  ⟨oneCountBlock 9175040 262144 613334 629686 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock36 : PLift (CountStep 9437184 9699328 629686 646005) :=
  ⟨oneCountBlock 9437184 262144 629686 646005 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock37 : PLift (CountStep 9699328 9961472 646005 662226) :=
  ⟨oneCountBlock 9699328 262144 646005 662226 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock38 : PLift (CountStep 9961472 10223616 662226 678426) :=
  ⟨oneCountBlock 9961472 262144 662226 678426 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock39 : PLift (CountStep 10223616 10485760 678426 694716) :=
  ⟨oneCountBlock 10223616 262144 678426 694716 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock40 : PLift (CountStep 10485760 10747904 694716 710976) :=
  ⟨oneCountBlock 10485760 262144 694716 710976 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock41 : PLift (CountStep 10747904 11010048 710976 727128) :=
  ⟨oneCountBlock 10747904 262144 710976 727128 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock42 : PLift (CountStep 11010048 11272192 727128 743287) :=
  ⟨oneCountBlock 11010048 262144 727128 743287 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock43 : PLift (CountStep 11272192 11534336 743287 759401) :=
  ⟨oneCountBlock 11272192 262144 743287 759401 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock44 : PLift (CountStep 11534336 11796480 759401 775549) :=
  ⟨oneCountBlock 11534336 262144 759401 775549 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock45 : PLift (CountStep 11796480 12058624 775549 791652) :=
  ⟨oneCountBlock 11796480 262144 775549 791652 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock46 : PLift (CountStep 12058624 12320768 791652 807738) :=
  ⟨oneCountBlock 12058624 262144 791652 807738 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock47 : PLift (CountStep 12320768 12582912 807738 823749) :=
  ⟨oneCountBlock 12320768 262144 807738 823749 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock48 : PLift (CountStep 12582912 12845056 823749 839845) :=
  ⟨oneCountBlock 12582912 262144 823749 839845 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock49 : PLift (CountStep 12845056 13107200 839845 855732) :=
  ⟨oneCountBlock 12845056 262144 839845 855732 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock50 : PLift (CountStep 13107200 13369344 855732 871735) :=
  ⟨oneCountBlock 13107200 262144 855732 871735 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock51 : PLift (CountStep 13369344 13631488 871735 887642) :=
  ⟨oneCountBlock 13369344 262144 871735 887642 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock52 : PLift (CountStep 13631488 13893632 887642 903648) :=
  ⟨oneCountBlock 13631488 262144 887642 903648 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock53 : PLift (CountStep 13893632 14155776 903648 919552) :=
  ⟨oneCountBlock 13893632 262144 903648 919552 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock54 : PLift (CountStep 14155776 14417920 919552 935512) :=
  ⟨oneCountBlock 14155776 262144 919552 935512 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock55 : PLift (CountStep 14417920 14680064 935512 951351) :=
  ⟨oneCountBlock 14417920 262144 935512 951351 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock56 : PLift (CountStep 14680064 14942208 951351 967230) :=
  ⟨oneCountBlock 14680064 262144 951351 967230 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock57 : PLift (CountStep 14942208 15204352 967230 983029) :=
  ⟨oneCountBlock 14942208 262144 967230 983029 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock58 : PLift (CountStep 15204352 15466496 983029 998840) :=
  ⟨oneCountBlock 15204352 262144 983029 998840 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock59 : PLift (CountStep 15466496 15728640 998840 1014733) :=
  ⟨oneCountBlock 15466496 262144 998840 1014733 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock60 : PLift (CountStep 15728640 15990784 1014733 1030567) :=
  ⟨oneCountBlock 15728640 262144 1014733 1030567 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock61 : PLift (CountStep 15990784 16252928 1030567 1046324) :=
  ⟨oneCountBlock 15990784 262144 1030567 1046324 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock62 : PLift (CountStep 16252928 16515072 1046324 1062101) :=
  ⟨oneCountBlock 16252928 262144 1046324 1062101 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock63 : PLift (CountStep 16515072 16777216 1062101 1077871) :=
  ⟨oneCountBlock 16515072 262144 1062101 1077871 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock64 : PLift (CountStep 16777216 17039360 1077871 1093705) :=
  ⟨oneCountBlock 16777216 262144 1077871 1093705 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock65 : PLift (CountStep 17039360 17301504 1093705 1109376) :=
  ⟨oneCountBlock 17039360 262144 1093705 1109376 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock66 : PLift (CountStep 17301504 17563648 1109376 1125209) :=
  ⟨oneCountBlock 17301504 262144 1109376 1125209 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock67 : PLift (CountStep 17563648 17825792 1125209 1140879) :=
  ⟨oneCountBlock 17563648 262144 1125209 1140879 (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def cblock68 : PLift (CountStep 17825792 18000000 1140879 1151367) :=
  ⟨oneCountBlock 17825792 174208 1140879 1151367 (by decide) (by decide) (by decide +kernel)⟩

private theorem count_18M : CountStep 0 18000000 0 1151367 :=
  (join_count (join_count (join_count (join_count (join_count (join_count cblock0.down cblock1.down) (join_count cblock2.down cblock3.down)) (join_count (join_count cblock4.down cblock5.down) (join_count cblock6.down cblock7.down))) (join_count (join_count (join_count cblock8.down cblock9.down) (join_count cblock10.down cblock11.down)) (join_count (join_count cblock12.down cblock13.down) (join_count cblock14.down (join_count cblock15.down cblock16.down))))) (join_count (join_count (join_count (join_count cblock17.down cblock18.down) (join_count cblock19.down cblock20.down)) (join_count (join_count cblock21.down cblock22.down) (join_count cblock23.down cblock24.down))) (join_count (join_count (join_count cblock25.down cblock26.down) (join_count cblock27.down cblock28.down)) (join_count (join_count cblock29.down cblock30.down) (join_count cblock31.down (join_count cblock32.down cblock33.down)))))) (join_count (join_count (join_count (join_count (join_count cblock34.down cblock35.down) (join_count cblock36.down cblock37.down)) (join_count (join_count cblock38.down cblock39.down) (join_count cblock40.down cblock41.down))) (join_count (join_count (join_count cblock42.down cblock43.down) (join_count cblock44.down cblock45.down)) (join_count (join_count cblock46.down cblock47.down) (join_count cblock48.down (join_count cblock49.down cblock50.down))))) (join_count (join_count (join_count (join_count cblock51.down cblock52.down) (join_count cblock53.down cblock54.down)) (join_count (join_count cblock55.down cblock56.down) (join_count cblock57.down (join_count cblock58.down cblock59.down)))) (join_count (join_count (join_count cblock60.down cblock61.down) (join_count cblock62.down cblock63.down)) (join_count (join_count cblock64.down cblock65.down) (join_count cblock66.down (join_count cblock67.down cblock68.down)))))))

theorem h4_proof : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2.H4 := by
  have h0 : Nat.count Nat.Prime 18000000 = 1151367 := count_18M (by rfl)
  have hmono : Nat.primeCounting' 18000000 ≤ Nat.primeCounting' 18000001 :=
    Nat.monotone_primeCounting' (by omega)
  change 1151350 ≤ Nat.primeCounting' 18000001
  change Nat.primeCounting' 18000000 = 1151367 at h0
  omega

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H4

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2.H4 :=
  OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H4.h4_proof
