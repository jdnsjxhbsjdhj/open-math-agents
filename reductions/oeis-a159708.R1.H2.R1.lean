import OMAReductions.R_oeis_a159708_R1
import Mathlib

-- Reduction oeis-a159708.R1.H2.R1 of step oeis-a159708.R1.H2
-- Credit: @Genbox

/-
Bit i represents 2i+1. A prime gap of six corresponds to the pattern
prime, composite, composite, prime on these four odd numbers.
The two endpoint masks give a sumset certificate by taking a union
of translations. In each interval a fixed prime separates both summands.

The geometric masking technique is adapted from my A216497 submission
(PR 370692), which used the shifted intersections of @sturdy4days.
-/

namespace OMA.R_oeis_a159708_R1_H2_R1

open OMA.S_oeis_a159708
private lemma period_bit (d n j : ℕ) (hd : 0 < d) (hj : j < n) :
    (((2 ^ (d * (n/d+1)) - 1) / (2 ^ d - 1) : ℕ).testBit j = true) ↔ d ∣ j := by
  have ht := Nat.one_lt_two_pow hd.ne'
  have aux (k r : ℕ) (hr : r < k * d) :
      (∑ i ∈ Finset.range k, (2 ^ d : ℕ) ^ i).testBit r = true ↔ d ∣ r := by
    induction k generalizing r with
    | zero => simp at hr
    | succ k ih =>
      rw [geom_sum_succ, Nat.testBit_two_pow_mul_add _ ht]
      by_cases h : r < d
      · rw [if_pos h]
        by_cases hz : r = 0
        · subst r
          simp
        · have hn : ¬ d ∣ r := fun dvd => h.not_ge (Nat.le_of_dvd (by omega) dvd)
          simp [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hz), hn]
      · rw [Nat.succ_mul] at hr
        rw [if_neg h, ih (r-d) (by omega), Nat.dvd_sub_iff_left (by omega) (dvd_refl d)]
  rw [pow_mul, ← geom_sum_mul_of_one_le ht.le, Nat.mul_div_cancel _ (by omega)]
  exact aux _ _ (hj.trans ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)))

private lemma composite_iff (i : ℕ) (hi : i < 2000005) (pos : 0 < i) :
    (2*i+1).Prime ↔ ¬ ∃ d ∈ (List.range 2002).filter (fun d => decide (3 ≤ d ∧ d % 2 = 1)),
      let k := (3*d-1)/2
      k ≤ i ∧ d ∣ i-k := by
  constructor
  · rintro p ⟨d, mem, hk⟩
    obtain ⟨hd, ho⟩ := of_decide_eq_true (List.mem_filter.mp mem).2
    obtain ⟨hle, t, ht⟩ := hk
    have fac : d ∣ 2*i+1 := by
      refine ⟨3+2*t, ?_⟩
      rw [show d*(3+2*t) = 3*d+2*(d*t) by ring, ← ht]
      omega
    have := (Nat.dvd_prime p).mp fac
    omega
  · intro h
    by_contra hn
    let d := (2*i+1).minFac
    have hd : 2 ≤ d := (Nat.minFac_prime (by omega : 2*i+1 ≠ 1)).two_le
    have hs : d^2 ≤ 2*i+1 := Nat.minFac_sq_le_self (by omega) hn
    have hb : d < 2002 := by nlinarith
    obtain ⟨q, hq⟩ : d ∣ 2*i+1 := Nat.minFac_dvd _
    have ho : Odd (2*i+1) := ⟨i, rfl⟩
    rw [hq, Nat.odd_mul, Nat.odd_iff, Nat.odd_iff] at ho
    have hle : d ≤ q := by nlinarith
    refine h ⟨d, List.mem_filter.mpr ⟨List.mem_range.mpr hb, decide_eq_true (by omega)⟩, ?_⟩
    let t := (q-3)/2
    have eq : 2*i+1 = 3*d + 2*(d*t) := by
      rw [hq, show q = 3+2*t by unfold t; omega]
      ring
    exact ⟨by omega, t, by omega⟩


private lemma neighbor_bit (v i : ℕ) (hi : i ≤ 2000000)
    (bits : ∀ j < 2000005, v.testBit j = true ↔ (2*j+1).Prime) :
    let starts := (v &&& (v >>> 3)) &&& ((v &&& (v >>> 3)) ^^^ ((v >>> 1) ||| (v >>> 2)))
    let allowed := starts ||| (starts <<< 3)
    allowed.testBit i = true → (2*i+1).Prime ∧ HasConsecutiveSexyNeighbor (2*i+1) := by
  intro starts allowed hit
  have locate : ∃ j, (i = j ∨ i = j + 3) ∧ starts.testBit j = true := by
    unfold allowed at hit
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at hit
    rcases hit with h | ⟨hl, h⟩
    · exact ⟨i, Or.inl rfl, h⟩
    · exact ⟨i-3, Or.inr (by omega), h⟩
  obtain ⟨j, pos, ok⟩ := locate
  have shift (k : ℕ) : (v >>> k).testBit j = v.testBit (j+k) := by
    simp [Nat.testBit_shiftRight, Nat.add_comm]
  have mask : ∀ a b c d : Bool, ((a && d) && ((a && d) != (b || c))) = true →
      a = true ∧ d = true ∧ b ≠ true ∧ c ≠ true := by decide
  simp only [starts, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, shift] at ok
  obtain ⟨ha, hd, hb, hc⟩ := mask _ _ _ _ ok
  have pa := (bits j (by omega)).mp ha
  have pd := (bits (j+3) (by omega)).mp hd
  have pair : IsConsecutiveSexyPair (2*j+1) (2*(j+3)+1) := by
    refine ⟨⟨pa, pd, by omega, ?_⟩, by omega⟩
    intro z pz hz
    have := pa.two_le
    have odd := pz.eq_two_or_odd
    by_contra! h
    rcases (show z = 2*(j+1)+1 ∨ z = 2*(j+2)+1 by omega) with rfl | rfl
    · exact hb ((bits (j+1) (by omega)).mpr pz)
    · exact hc ((bits (j+2) (by omega)).mpr pz)
  refine ⟨?_, _, _, pair, ?_⟩
  · rcases pos with rfl | rfl
    · exact pa
    · exact pd
  · omega


private lemma cover_shift (u m l h n : ℕ) (xs : List ℕ) (a : l ≤ n) (b : n < h)
    (lim : xs.all (fun i => decide (2*i+1 < m) && u.testBit i) = true)
    (check : ((xs.foldr (fun i v => (u <<< (i+1)) ||| v) 0) &&&
      ((2^h-1) ^^^ (2^l-1))) = (2^h-1) ^^^ (2^l-1)) :
    ∃ i j : ℕ, n = i+j+1 ∧ 2*i+1 < m ∧ u.testBit i = true ∧ u.testBit j = true := by
  have mask : ((2^h-1 : ℕ) ^^^ (2^l-1)).testBit n = true := by
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [b, a.not_gt]
  have hit := congrArg (fun v : ℕ => v.testBit n) check
  simp only [Nat.testBit_and, mask, Bool.and_true] at hit
  have pick (ys : List ℕ) :
      (ys.foldr (fun i v => (u <<< (i+1)) ||| v) 0).testBit n = true ↔
        ∃ i ∈ ys, (u <<< (i+1)).testBit n = true := by
    induction ys with
    | nil => simp
    | cons i ys ih =>
      simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons,
        exists_eq_or_imp]
  obtain ⟨i, hi, bit⟩ := (pick xs).mp hit
  have ok := List.all_eq_true.mp lim i hi
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at bit
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨i, n-(i+1), by omega, ok.1, ok.2, bit.2⟩

private lemma union_bit (f : ℕ → ℕ) (xs : List ℕ) (i : ℕ) :
    (xs.foldr (fun d c => f d ||| c) 0).testBit i = true ↔
      ∃ d ∈ xs, (f d).testBit i = true := by
  induction xs with
  | nil => simp
  | cons d xs ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons,
      exists_eq_or_imp]

set_option maxHeartbeats 1600000 in
private lemma block (l h m : ℕ) (xs : List ℕ)
    (pm : m.Prime) (ml : m ≤ l) (mm : m ≤ 16567) (ub : h ≤ 2000001)
    (check :
    let ds := (List.range 2002).filter (fun d => decide (3 ≤ d ∧ d % 2 = 1))
    let mask := fun d : ℕ =>
      ((2 ^ (d * (2000005/d+1)) - 1) / (2 ^ d - 1)) <<< ((3*d-1)/2)
    let composite := ds.foldr (fun d c => mask d ||| c) 0
    let cap : ℕ := (2^2000005-1) ^^^ (2^1-1)
    let v := cap &&& (cap ^^^ composite)
    let starts := (v &&& (v >>> 3)) &&& ((v &&& (v >>> 3)) ^^^ ((v >>> 1) ||| (v >>> 2)))
    let u := starts ||| (starts <<< 3)
    (xs.all (fun i => decide (2*i+1 < m) && u.testBit i) = true) ∧
    ((xs.foldr (fun i v => (u <<< (i+1)) ||| v) 0) &&& ((2^h-1) ^^^ (2^l-1))) =
      (2^h-1) ^^^ (2^l-1)) :
    ∀ n : ℕ, l ≤ n → n < h → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 16567 ∧ p < q ∧ p + q = 2 * n ∧
        ¬ ConsecutivePrimes p q ∧ HasConsecutiveSexyNeighbor p ∧ HasConsecutiveSexyNeighbor q := by
  intro n hn high
  let ds := (List.range 2002).filter (fun d => decide (3 ≤ d ∧ d % 2 = 1))
  let mask := fun d : ℕ =>
      ((2 ^ (d * (2000005/d+1)) - 1) / (2 ^ d - 1)) <<< ((3*d-1)/2)
  let composite := ds.foldr (fun d c => mask d ||| c) 0
  let cap : ℕ := (2^2000005-1) ^^^ (2^1-1)
  let v := cap &&& (cap ^^^ composite)
  let starts := (v &&& (v >>> 3)) &&& ((v &&& (v >>> 3)) ^^^ ((v >>> 1) ||| (v >>> 2)))
  let u := starts ||| (starts <<< 3)
  change (xs.all (fun i => decide (2*i+1 < m) && u.testBit i) = true) ∧
    ((xs.foldr (fun i v => (u <<< (i+1)) ||| v) 0) &&& ((2^h-1) ^^^ (2^l-1))) =
      (2^h-1) ^^^ (2^l-1) at check
  have bits (i : ℕ) (hi : i < 2000005) : v.testBit i = true ↔ (2*i+1).Prime := by
    have cap_bit : cap.testBit i = decide (0 < i) := by
      unfold cap
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
      by_cases good : 0 < i
      · simp [hi,good,show ¬i < 1 by omega]
      · simp [show i = 0 by omega]
    unfold v
    rw [Nat.testBit_and, cap_bit, Nat.testBit_xor, cap_bit]
    by_cases gt : 0 < i
    · have factors : composite.testBit i = true ↔ ∃ d ∈ ds, (3*d-1)/2 ≤ i ∧ d ∣ i - (3*d-1)/2 := by
        rw [show composite = ds.foldr (fun d c => mask d ||| c) 0 from rfl, union_bit]
        apply exists_congr
        intro d
        apply and_congr_right
        intro hd
        have lo := (of_decide_eq_true (List.mem_filter.mp hd).2).1
        unfold mask
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
          period_bit d 2000005 (i-(3*d-1)/2) (by omega) (by omega)]
      rw [composite_iff i hi gt, ← factors]
      simp [gt]
    · simp [show i = 0 by omega, Nat.not_prime_one]
  obtain ⟨i,j,eq,lt,pi,pj⟩ := cover_shift u m l h n xs hn high check.1 check.2
  obtain ⟨hp,pa⟩ := neighbor_bit v i (by omega) bits pi
  obtain ⟨hq,qa⟩ := neighbor_bit v j (by omega) bits pj
  refine ⟨2*i+1, 2*j+1, hp,hq,by omega,by omega,by omega,?_,pa,qa⟩
  intro con
  have := con.2.2.2 m pm lt
  omega

def H1 : Prop := ∀ n : ℕ, 4300 < n → n ≤ 2000000 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 16567 ∧ p < q ∧ p + q = 2 * n ∧
        ¬ ConsecutivePrimes p q ∧ HasConsecutiveSexyNeighbor p ∧ HasConsecutiveSexyNeighbor q

def H2 : Prop := ∀ n : ℕ, 2000000 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * n ∧
        ¬ ConsecutivePrimes p q ∧ HasConsecutiveSexyNeighbor p ∧ HasConsecutiveSexyNeighbor q

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
theorem H1_holds : H1 := by
  intro n lo hi
  by_cases cut : n < 24358
  · exact block 4301 24358 4297 [11,14,15,18,23,26,29,30,33,36,39,41,44,65,68,75,78,81,83,86,89,116,119,125,128,131,134,135,138,165,168,176,179,183,186,189,191,194,216,219,221,224,251,254,270,273,278,281,284,285,288,293,296,299,300,303,306,323,326,329,338,341,363,366,369,375,378,470,473,476,485,488,491,495,498,506,509,516,519,531,534,548,551,554,558,561,564,590,593,596,608,611,614,615,618,641,644,645,648,660,663,680,683,686,716,719,726,729,746,749,771,774,776,779,800,803,806,809,810,813,828,831,870,873,876,879,888,891,930,933,950,953,956,986,989,993,996,1005,1008,1031,1034,1065,1068,1103,1106,1140,1143,1146,1166,1169,1170,1173,1175,1178,1185,1188,1191,1194,1196,1199,1205,1208,1211,1220,1223,1233,1236,1271,1274,1275,1278,1335,1338,1341,1346,1349,1356,1359,1395,1398,1418,1421,1425,1428,1448,1451,1454,1478,1481,1484,1530,1533,1541,1544,1590,1593,1601,1604,1650,1653,1656,1659,1661,1664,1703,1706,1755,1758,1766,1769,1770,1773,1803,1806,1808,1811,1815,1818,1821,1845,1848,1863,1866,1869,1880,1883,1898,1901,1955,1958,1961,1964,2003,2006,2009,2010,2013,2025,2028,2036,2039,2046,2049,2066,2069,2105,2108,2126,2129,2141,2144]
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) n lo cut
  · exact block 24358 2000001 16567 [11,14,15,18,23,26,29,30,33,36,39,41,44,65,68,75,78,81,83,86,89,116,119,125,128,131,134,135,138,165,168,176,179,183,186,189,191,194,216,219,221,224,251,254,270,273,278,281,284,285,288,293,296,299,300,303,306,323,326,329,338,341,363,366,369,375,378,470,473,476,485,488,491,495,498,506,509,516,519,531,534,548,551,554,558,561,564,590,593,596,608,611,614,615,618,641,644,645,648,660,663,680,683,686,716,719,726,729,746,749,771,774,776,779,800,803,806,809,810,813,828,831,870,873,876,879,888,891,930,933,950,953,956,986,989,993,996,1005,1008,1031,1034,1065,1068,1103,1106,1140,1143,1146,1166,1169,1170,1173,1175,1178,1185,1188,1191,1194,1196,1199,1205,1208,1211,1220,1223,1233,1236,1271,1274,1275,1278,1335,1338,1341,1346,1349,1356,1359,1395,1398,1418,1421,1425,1428,1448,1451,1454,1478,1481,1484,1530,1533,1541,1544,1590,1593,1601,1604,1650,1653,1656,1659,1661,1664,1703,1706,1755,1758,1766,1769,1770,1773,1803,1806,1808,1811,1815,1818,1821,1845,1848,1863,1866,1869,1880,1883,1898,1901,1955,1958,1961,1964,2003,2006,2009,2010,2013,2025,2028,2036,2039,2046,2049,2066,2069,2105,2108,2126,2129,2141,2144,2178,2181,2195,2198,2220,2223,2225,2228,2231,2253,2256,2280,2283,2295,2298,2301,2321,2324,2325,2328,2331,2336,2339,2361,2364,2396,2399,2435,2438,2451,2454,2468,2471,2475,2478,2493,2496,2499,2501,2504,2540,2543,2550,2553,2556,2559,2573,2576,2636,2639,2648,2651,2654,2690,2693,2696,2699,2703,2706,2715,2718,2721,2724,2735,2738,2760,2763,2778,2781,2784,2820,2823,2841,2844,2855,2858,2871,2874,2900,2903,2906,2910,2913,2921,2924,2925,2928,2930,2933,2948,2951,2990,2993,3018,3021,3023,3026,3033,3036,3039,3105,3108,3128,3131,3134,3135,3138,3155,3158,3161,3164,3168,3171,3176,3179,3180,3183,3186,3189,3210,3213,3281,3284,3285,3288,3326,3329,3336,3339,3351,3354,3428,3431,3434,3455,3458,3480,3483,3485,3488,3491,3495,3498,3506,3509,3551,3554,3560,3563,3593,3596,3606,3609,3618,3621,3623,3626,3705,3708,3725,3728,3740,3743,3758,3761,3764,3770,3773,3788,3794,3824,3840,3843,3858,3861,3908,3914,3933,3936,3950,3963,3966,4005,4026,4029,4040,4043,4055,4058,4080,4083,4118,4131,4134,4155,4158,4184,4211,4214,4230,4233,4260,4263,4320,4323,4331,4334,4346,4349,4353,4356,4359,4365,4368,4370,4373,4415,4443,4446,4461,4464,4484,4500,4503,4521,4524,4551,4554,4563,4566,4575,4578,4590,4601,4610,4671,4685,4695,4701,4706,4709,4733,4739,4745,4766,4806,4809,4814,4821,4869,4871,4890,4905,4908,4925,4950,4964,4983,5030,5046,5049,5084,5123,5129,5300,5325,5361,5364,5366,5369,5430,5444,5451,5454,5543,5636,5639,5655,5699,5718,5751,5796,5891,5900,5903,5910,5919,5976,5990,6050,6074,6164,6225,6228,6270,6276,6288,6306,6320,6351,6411,6486,6489,6521,6524,6549,6705,6725,6840,7316,7461,7800,7950,8280]
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) n (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a159708_R1.H2 := by
  intro low high n lo _
  by_cases cut : n ≤ 2000000
  · obtain ⟨p,q,hp,hq,_,h⟩ := low n lo cut
    exact ⟨p,q,hp,hq,h⟩
  · exact high n (by omega)

end OMA.R_oeis_a159708_R1_H2_R1
