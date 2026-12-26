import OMAReductions.R_oeis_a232502_R1_H2_R1

-- Step oeis-a232502.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a232502.R1.H2.R1
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 301 → (a n = 1 ↔ n ∈ ({5, 6, 7, 9, 11, 14, 17, 21, 34, 43} : Finset ℕ))
-- Method: the prime table, factorial-gcd primality test and `Nat.nth` pinning are copied from the
-- merged sibling proof oeis-a232502.R1.H3.R1.H2.R1.H1 (adapted from @QYshen-0521, #204342).
-- For n < 44, a(n) is computed exactly by `decide +kernel`; for 44 ≤ n ≤ 301 two witnesses k < l
-- are checked, so a(n) ≥ 2 while n is not in the listed set.

open OMA.S_oeis_a232502

namespace PrimeSums

-- Factorial sieve and block count adapted from @QYshen-0521 (#204342).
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

-- At each step x is one past the preceding prime. Check that there
-- are no primes in [x,p), and that p itself is prime.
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

private def atIndex (i : ℕ) := primes.getD (i-1) 0

set_option maxHeartbeats 4000000 in
private theorem table : primes.length = 320 ∧ consecutive 0 primes = true := by decide +kernel

private theorem lookup (i : ℕ) (hi : i ≤ 320) : prime i = atIndex i := by
  have h := rank primes 0 (i-1) table.2 (by rw [table.1]; omega)
  simpa [prime, atIndex] using h


private theorem atIndex_le : ∀ i < 321, atIndex i ≤ 2129 := by decide +kernel

private theorem val_le (n k : ℕ) (h1 : n - k ≤ 320) (h2 : k ≤ 320) :
    2 * prime (n - k) - prime k ≤ 10000 := by
  rw [lookup _ h1, lookup _ h2]
  have := atIndex_le (n - k) (by omega)
  omega

/-- Computable version of `a` for `n ≤ 320`. -/
private def aC (n : ℕ) : ℕ :=
  ((Finset.Ioo 0 n).filter fun k => 2 * k < n ∧
    test (2 * atIndex (n - k) - atIndex k) = true).card

private theorem a_eq (n : ℕ) (hn : n ≤ 320) : a n = aC n := by
  unfold a aC
  congr 1
  apply Finset.filter_congr
  intro k hk
  rw [Finset.mem_Ioo] at hk
  rw [← test_eq (val_le n k (by omega) (by omega)), lookup _ (by omega : n - k ≤ 320),
    lookup _ (by omega : k ≤ 320)]

set_option maxHeartbeats 4000000 in
private theorem small : ∀ n < 44, 1 ≤ n →
    (aC n = 1 ↔ n ∈ ({5, 6, 7, 9, 11, 14, 17, 21, 34, 43} : Finset ℕ)) := by
  decide +kernel

private def verify2 : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (k, l) :: ks =>
    let v := 2 * atIndex (n - k) - atIndex k
    let w := 2 * atIndex (n - l) - atIndex l
    decide (0 < k ∧ k < l ∧ 2 * l < n ∧ v ≤ 10000 ∧ w ≤ 10000) && test v && test w &&
      verify2 (n + 1) ks

private theorem sound2 (ks : List (ℕ × ℕ)) (a n : ℕ) (h : verify2 a ks = true)
    (lo : a ≤ n) (hi : n < a + ks.length) (hu : n ≤ 320) :
    ∃ k l, 0 < k ∧ k < l ∧ 2 * l < n ∧ (2 * prime (n - k) - prime k).Prime ∧
      (2 * prime (n - l) - prime l).Prime := by
  induction ks generalizing a with
  | nil => simp at hi; omega
  | cons kl ks ih =>
    obtain ⟨k, l⟩ := kl
    simp only [verify2, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hk, hkl, hl, hv, hw⟩, ht⟩, hu'⟩, hs⟩ := h
    by_cases he : n = a
    · subst n
      refine ⟨k, l, hk, hkl, hl, ?_, ?_⟩
      · rw [lookup (a - k) (by omega), lookup k (by omega)]
        exact (test_eq hv).mp ht
      · rw [lookup (a - l) (by omega), lookup l (by omega)]
        exact (test_eq hw).mp hu'
    · rw [List.length_cons] at hi
      exact ih (a + 1) hs (by omega) (by omega)

private def choices : List (ℕ × ℕ) :=
  [(2, 3), (2, 10), (2, 5), (11, 17), (3, 4), (2, 12), (2, 5), (14, 22), (3, 4), (2, 6),
   (3, 5), (2, 16), (2, 12), (5, 11), (2, 3), (3, 5), (5, 9), (8, 14), (10, 12), (2, 3),
   (7, 9), (6, 9), (2, 8), (3, 4), (2, 18), (2, 4), (11, 15), (2, 6), (10, 14), (7, 8),
   (3, 4), (8, 12), (2, 7), (4, 14), (4, 11), (3, 4), (3, 6), (10, 14), (3, 4), (8, 22),
   (2, 4), (2, 9), (2, 3), (14, 16), (2, 4), (3, 10), (2, 6), (2, 10), (4, 5), (8, 11),
   (3, 4), (2, 3), (10, 12), (3, 4), (8, 14), (4, 5), (2, 3), (15, 27), (10, 13), (2, 4),
   (10, 14), (2, 3), (6, 10), (5, 9), (2, 8), (2, 7), (7, 13), (3, 6), (3, 5), (8, 10),
   (2, 5), (2, 14), (3, 7), (2, 6), (2, 4), (2, 3), (2, 7), (2, 3), (3, 21), (2, 5), (15, 18),
   (5, 7), (7, 11), (3, 7), (2, 9), (8, 10), (8, 10), (2, 3), (11, 16), (4, 5), (2, 4),
   (2, 3), (2, 6), (17, 25), (8, 10), (2, 6), (2, 4), (8, 17), (4, 11), (2, 3), (5, 9),
   (3, 5), (9, 26), (6, 7), (9, 13), (11, 17), (21, 29), (3, 4), (2, 10), (3, 6), (2, 17),
   (4, 7), (11, 25), (2, 4), (22, 23), (6, 12), (10, 16), (2, 4), (2, 10), (3, 4), (3, 20),
   (2, 3), (11, 20), (2, 12), (3, 7), (2, 5), (9, 16), (39, 50), (4, 10), (4, 7), (2, 9),
   (18, 34), (2, 5), (8, 13), (6, 11), (2, 9), (6, 10), (5, 16), (9, 14), (5, 6), (2, 4),
   (6, 8), (10, 12), (2, 4), (17, 19), (3, 28), (2, 17), (5, 12), (4, 10), (3, 4), (16, 19),
   (2, 13), (20, 22), (2, 3), (2, 11), (2, 3), (2, 10), (12, 16), (7, 10), (3, 6), (2, 5),
   (8, 23), (5, 7), (4, 17), (2, 7), (3, 9), (10, 12), (4, 5), (2, 13), (2, 28), (13, 21),
   (7, 8), (15, 16), (3, 5), (3, 13), (6, 10), (2, 22), (2, 4), (3, 7), (3, 5), (14, 15),
   (10, 14), (2, 4), (2, 6), (9, 10), (12, 17), (3, 4), (26, 35), (7, 11), (2, 3), (15, 20),
   (2, 7), (9, 13), (2, 3), (2, 14), (3, 8), (27, 36), (4, 5), (2, 15), (7, 9), (3, 18),
   (2, 5), (22, 40), (4, 9), (6, 10), (9, 10), (9, 16), (3, 8), (2, 7), (2, 6), (9, 25),
   (4, 11), (3, 10), (5, 6), (3, 5), (20, 39), (2, 10), (2, 12), (7, 9), (2, 6), (2, 4),
   (3, 4), (6, 7), (2, 4), (3, 9), (8, 25), (3, 4), (8, 15), (2, 5), (3, 23), (2, 9), (6, 12),
   (20, 35), (4, 6), (4, 10), (2, 4), (4, 15), (6, 35), (4, 8), (2, 3), (2, 7), (2, 12),
   (2, 8), (8, 12), (2, 12), (4, 11), (6, 7), (4, 10), (9, 15), (6, 11), (3, 21), (2, 5),
   (3, 18), (2, 5), (28, 30), (5, 7), (2, 9), (6, 25)]

set_option maxHeartbeats 4000000 in
private theorem checked : choices.length = 258 ∧ verify2 44 choices = true := by decide +kernel

end PrimeSums

open PrimeSums in
theorem OMA.solution : OMA.R_oeis_a232502_R1_H2_R1.H1 := by
  intro n lo hi
  by_cases hs : n < 44
  · rw [a_eq n (by omega)]
    exact small n hs lo
  · obtain ⟨k, l, hk, hkl, hl, hpk, hpl⟩ :=
      sound2 choices 44 n checked.2 (by omega) (by rw [checked.1]; omega) (by omega)
    have h2 : 1 < a n := by
      unfold a
      rw [Finset.one_lt_card]
      refine ⟨k, ?_, l, ?_, by omega⟩
      · simp only [Finset.mem_filter, Finset.mem_Ioo]
        exact ⟨⟨hk, by omega⟩, by omega, hpk⟩
      · simp only [Finset.mem_filter, Finset.mem_Ioo]
        exact ⟨⟨by omega, by omega⟩, hl, hpl⟩
    have hn : n ∉ ({5, 6, 7, 9, 11, 14, 17, 21, 34, 43} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    constructor
    · intro h; omega
    · intro h; exact absurd h hn
