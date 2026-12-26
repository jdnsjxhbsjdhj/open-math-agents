import OMAReductions.R_oeis_a024675_R1_H1_R1_H2_R1

-- Step oeis-a024675.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a024675.R1.H1.R1.H2.R1
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 301 → (∑ k ∈ Finset.Icc 1 n, ((d k).factorization 2 - min ((d k).factorization 2) 1)) ≤       ∑ k ∈ Finset.Icc 1 n, ((a k).factorization 2 - min ((a k).factorization 2) 1)
-- Method: `Nat.nth Nat.Prime` is pinned on a table of the first 320 primes (factorial-gcd
-- primality test and `consecutive`/`rank`, adapted from @QYshen-0521, #204342), the 2-adic
-- valuation is evaluated by a fuelled halving function, and the two running sums are compared
-- against explicit prefix-sum tables checked by `decide +kernel`.

open OMA.S_oeis_a024675

namespace A024675Leaf

private theorem gcd_iff {q m : ℕ} (hm : 2 ≤ m) (lo : m < q) (hi : q ≤ m ^ 2) :
    q.gcd (Nat.factorial m) = 1 ↔ q.Prime := by
  constructor
  · intro hc
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hn
    have hl := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    have hq : q.minFac ≤ m := by nlinarith
    have hh := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial (by omega) hq)
    rw [hc] at hh
    have := Nat.dvd_one.mp hh
    omega
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => lo.not_ge (hp.dvd_factorial.mp h))

private def test (q : ℕ) : Bool :=
  if q ≤ 32 then decide q.Prime
  else if q ≤ 1024 then q.gcd (Nat.factorial 32) == 1
  else q.gcd (Nat.factorial 100) == 1

private theorem test_eq {q : ℕ} (h : q ≤ 10000) : test q = true ↔ q.Prime := by
  unfold test
  split_ifs with h₁ h₂
  · simp
  · rw [beq_iff_eq]
    exact gcd_iff (by decide) (by omega) h₂
  · rw [beq_iff_eq]
    exact gcd_iff (by decide) (by omega) h

private def block (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => block x i + if test (x + i) then 1 else 0

private theorem block_add (x n : ℕ) (h : x + n ≤ 10000) :
    Nat.count Nat.Prime (x + n) = Nat.count Nat.Prime x + block x n := by
  induction n with
  | zero => simp [block]
  | succ i ih =>
    rw [← add_assoc, Nat.count_succ, ih (by omega), block, add_assoc]
    simp only [test_eq (by omega : x + i ≤ 10000)]

private def consecutive : ℕ → List ℕ → Bool
  | _, [] => true
  | x, p :: ps => decide (x ≤ p ∧ p ≤ 10000 ∧ block x (p-x) = 0) &&
      test p && consecutive (p+1) ps

private theorem rank (ps : List ℕ) (x i : ℕ) (h : consecutive x ps = true)
    (hi : i < ps.length) : Nat.nth Nat.Prime (Nat.count Nat.Prime x + i) = ps.getD i 0 := by
  induction ps generalizing x i with
  | nil => simp at hi
  | cons p ps ih =>
    simp only [consecutive, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl,hu,hb⟩,ht⟩,hs⟩ := h
    have hp := (test_eq hu).mp ht
    have hc := block_add x (p-x) (by omega)
    rw [Nat.add_sub_of_le hl, hb, Nat.add_zero] at hc
    cases i with
    | zero =>
      rw [Nat.add_zero, ← hc, Nat.nth_count hp]
      rfl
    | succ i =>
      have hh := ih (p+1) i hs (by simpa using hi)
      rw [Nat.count_succ, if_pos hp, hc, add_right_comm] at hh
      exact hh

private def primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
   199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
   383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
   467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
   577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
   661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
   769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
   877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977,
   983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
   1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187,
   1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291,
   1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
   1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
   1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613,
   1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733,
   1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867,
   1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987,
   1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087,
   2089, 2099, 2111, 2113, 2129]

set_option maxHeartbeats 4000000 in
private theorem table : primes.length = 320 ∧ consecutive 0 primes = true := by decide +kernel

private theorem lookup (i : ℕ) (hi : i < 320) : Nat.nth Nat.Prime i = primes.getD i 0 := by
  have h := rank primes 0 i table.2 (by rw [table.1]; exact hi)
  simpa using h

/-- 2-adic valuation with fuel. -/
private def v2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => if m % 2 = 0 then v2 f (m / 2) + 1 else 0

private theorem v2_eq : ∀ f m : ℕ, 0 < m → m < 2 ^ f → m.factorization 2 = v2 f m := by
  intro f
  induction f with
  | zero => intro m h0 h1; simp at h1; omega
  | succ f ih =>
    intro m h0 h1
    simp only [v2]
    split_ifs with he
    · have hm : m = 2 * (m / 2) := by omega
      have h2 : 0 < m / 2 := by omega
      have h3 : m / 2 < 2 ^ f := by rw [pow_succ] at h1; omega
      rw [← ih (m / 2) h2 h3]
      conv_lhs => rw [hm]
      rw [Nat.factorization_mul (by norm_num) (by omega)]
      simp [Nat.Prime.factorization_self Nat.prime_two]
      ring
    · exact Nat.factorization_eq_zero_of_not_dvd (by omega)

private def w (m : ℕ) : ℕ := v2 12 m - min (v2 12 m) 1

private def gd (k : ℕ) : ℕ := w ((primes.getD (k + 1) 0 - primes.getD k 0) / 2)

private def ga (k : ℕ) : ℕ := w ((primes.getD k 0 + primes.getD (k + 1) 0) / 2)

private theorem bounds : ∀ k < 302, 1 ≤ k →
    0 < (primes.getD (k + 1) 0 - primes.getD k 0) / 2 ∧
    (primes.getD (k + 1) 0 - primes.getD k 0) / 2 < 2 ^ 12 ∧
    0 < (primes.getD k 0 + primes.getD (k + 1) 0) / 2 ∧
    (primes.getD k 0 + primes.getD (k + 1) 0) / 2 < 2 ^ 12 := by
  decide +kernel

private theorem d_eq (k : ℕ) (h1 : 1 ≤ k) (h2 : k < 302) :
    (d k).factorization 2 - min ((d k).factorization 2) 1 = gd k := by
  have hb := bounds k h2 h1
  unfold d gd w
  rw [lookup k (by omega), lookup (k + 1) (by omega), v2_eq 12 _ hb.1 hb.2.1]

private theorem a_eq (k : ℕ) (h1 : 1 ≤ k) (h2 : k < 302) :
    (a k).factorization 2 - min ((a k).factorization 2) 1 = ga k := by
  have hb := bounds k h2 h1
  unfold a ga w
  rw [lookup k (by omega), lookup (k + 1) (by omega), v2_eq 12 _ hb.2.2.1 hb.2.2.2]

private def SD : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5,
   5, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
   7, 7, 7, 8, 8, 9, 9, 10, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
   12, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
   15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18,
   18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20,
   21, 21, 21, 21, 21, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 25,
   25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 30, 30, 30, 30, 31, 31,
   31, 31]

private def SA : List ℕ :=
  [0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 5, 10, 10, 12, 13, 13, 13, 13, 13, 13, 13, 14, 14, 16,
   16, 16, 16, 19, 19, 19, 23, 23, 23, 26, 27, 27, 32, 32, 32, 32, 32, 32, 33, 33, 34, 37, 37, 37, 38, 38, 38, 38, 38, 38,
   42, 43, 43, 45, 45, 46, 46, 46, 47, 47, 48, 48, 48, 50, 50, 50, 50, 50, 50, 50, 51, 51, 54, 55, 55, 55, 55, 55, 55, 55,
   55, 55, 55, 55, 55, 55, 55, 55, 56, 60, 62, 65, 65, 65, 65, 65, 65, 66, 68, 69, 69, 69, 69, 69, 70, 70, 70, 70, 73, 74,
   74, 74, 76, 76, 78, 78, 78, 78, 78, 82, 82, 82, 82, 82, 82, 82, 83, 85, 85, 85, 88, 88, 88, 89, 89, 89, 89, 89, 89, 89,
   89, 89, 89, 89, 89, 89, 90, 90, 90, 93, 93, 98, 98, 98, 99, 99, 99, 99, 99, 101, 102, 102, 104, 105, 106, 106, 110, 110, 110, 110,
   110, 111, 111, 112, 112, 112, 116, 116, 117, 123, 123, 123, 125, 129, 129, 129, 129, 129, 130, 130, 130, 130, 130, 130, 131, 131, 131, 131, 131, 131,
   131, 131, 131, 131, 133, 134, 139, 140, 140, 140, 140, 141, 143, 143, 144, 144, 145, 145, 145, 146, 149, 149, 150, 150, 150, 153, 153, 155, 155, 155,
   155, 155, 155, 155, 156, 156, 156, 156, 156, 156, 156, 157, 159, 159, 162, 163, 165, 169, 169, 170, 170, 171, 171, 171, 171, 173, 173, 173, 178, 178,
   181, 181, 182, 184, 185, 185, 186, 186, 186, 186, 186, 186, 186, 188, 188, 191, 191, 191, 192, 192, 195, 195, 195, 196, 196, 196, 196, 198, 198, 198,
   198, 198]

private theorem steps : SD.getD 0 0 = 0 ∧ SA.getD 0 0 = 0 ∧
    (∀ k < 301, SD.getD (k + 1) 0 = SD.getD k 0 + gd (k + 1) ∧
      SA.getD (k + 1) 0 = SA.getD k 0 + ga (k + 1)) ∧
    ∀ n < 302, SD.getD n 0 ≤ SA.getD n 0 := by
  decide +kernel

private theorem sumD : ∀ n ≤ 301,
    ∑ k ∈ Finset.Icc 1 n, ((d k).factorization 2 - min ((d k).factorization 2) 1) = SD.getD n 0 := by
  intro n
  induction n with
  | zero => intro _; rw [steps.1]; simp
  | succ n ih =>
    intro hn
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), d_eq (n + 1) (by omega) (by omega),
      (steps.2.2.1 n (by omega)).1]

private theorem sumA : ∀ n ≤ 301,
    ∑ k ∈ Finset.Icc 1 n, ((a k).factorization 2 - min ((a k).factorization 2) 1) = SA.getD n 0 := by
  intro n
  induction n with
  | zero => intro _; rw [steps.2.1]; simp
  | succ n ih =>
    intro hn
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), a_eq (n + 1) (by omega) (by omega),
      (steps.2.2.1 n (by omega)).2]

end A024675Leaf

open A024675Leaf in
theorem OMA.solution : OMA.R_oeis_a024675_R1_H1_R1_H2_R1.H1 := by
  intro n _ hn
  rw [sumD n hn, sumA n hn]
  exact steps.2.2.2 n (by omega)
