import OMAReductions.R_oeis_a375552_R1_H1_R1_H1_R1

/-!
Proof of `oeis-a375552.R1.H1.R1.H1.R1.H1` by certifying the first 301 primes
`p_0, ..., p_300` (proving `Nat.nth Nat.Prime n = P n`) together with verified
prime witnesses `q` such that `cat (p_n + q) q` is prime.
-/

namespace A375552Proof

open OMA.S_oeis_a375552

private def noDivRange (n lo : ℕ) : ℕ → Bool
  | 0 => decide (n = 2 * lo + 3 ∨ n % (2 * lo + 3) ≠ 0)
  | d + 1 => noDivRange n lo d && noDivRange n (lo + 2 ^ d) d

private theorem noDivRange_sound (n : ℕ) :
    ∀ d lo, noDivRange n lo d = true → ∀ j, lo ≤ j → j < lo + 2 ^ d →
      n = 2 * j + 3 ∨ n % (2 * j + 3) ≠ 0
  | 0, lo, h, j, hlo, hhi => by
      have : j = lo := by omega
      subst this
      exact of_decide_eq_true h
  | d + 1, lo, h, j, hlo, hhi => by
      simp only [noDivRange, Bool.and_eq_true] at h
      by_cases hmid : j < lo + 2 ^ d
      · exact noDivRange_sound n d lo h.1 j hlo hmid
      · exact noDivRange_sound n d (lo + 2 ^ d) h.2 j (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private theorem noDivRange_complete (n : ℕ) (hp : n.Prime) :
    ∀ d lo, noDivRange n lo d = true
  | 0, lo => by
      simp only [noDivRange, decide_eq_true_eq]
      by_cases heq : n = 2 * lo + 3
      · exact Or.inl heq
      · right
        intro hmod
        have hdvd : (2 * lo + 3) ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hmod
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hs <;> omega
  | d + 1, lo => by
      simp only [noDivRange, Bool.and_eq_true]
      exact ⟨noDivRange_complete n hp d lo, noDivRange_complete n hp d (lo + 2 ^ d)⟩

private theorem prime_of_noDivRange (n d : ℕ)
    (hgt : 2 < n) (hodd : n % 2 ≠ 0)
    (hlt : n < (2 * 2 ^ d + 3) ^ 2)
    (hnd : noDivRange n 0 d = true) : n.Prime := by
  by_contra hnp
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_two : 2 ≤ n.minFac := hmf_prime.two_le
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt_n : n.minFac < n := by nlinarith
  have hmf_lt : n.minFac < 2 * 2 ^ d + 3 := by
    by_contra hge
    have hge' : 2 * 2 ^ d + 3 ≤ n.minFac := by omega
    have hsq : (2 * 2 ^ d + 3) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge' 2
    omega
  have hmf_odd : n.minFac % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ n.minFac := by omega
    have h2n : 2 ∣ n := dvd_trans h2 hmf_dvd
    omega
  have hmf_ge3 : 3 ≤ n.minFac := by omega
  set j := (n.minFac - 3) / 2
  have hj_lt : j < 0 + 2 ^ d := by omega
  have hj_eq : 2 * j + 3 = n.minFac := by omega
  have hndj := noDivRange_sound n d 0 hnd j (Nat.zero_le j) hj_lt
  rw [hj_eq] at hndj
  rcases hndj with hne | hmod
  · omega
  · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hmf_dvd)

private def isPrime2000 (n : ℕ) : Bool :=
  n == 2 || (decide (2 < n) && decide (n < 4489) && decide (n % 2 ≠ 0) && noDivRange n 0 5)

private theorem isPrime2000_sound (n : ℕ) (h : isPrime2000 n = true) : n.Prime := by
  simp only [isPrime2000, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨⟨hgt, hlt⟩, hodd⟩, hnd⟩
  · exact Nat.prime_two
  · exact prime_of_noDivRange n 5 hgt hodd (by omega) hnd

private theorem isPrime2000_complete (n : ℕ) (hlt : n < 4489) (hp : n.Prime) :
    isPrime2000 n = true := by
  simp only [isPrime2000, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h2 : n = 2
  · exact Or.inl h2
  · right
    have hgt : 2 < n := by have := hp.two_le; omega
    have hodd : n % 2 ≠ 0 := by
      intro hev
      have hdvd : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hev
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | hs <;> omega
    exact ⟨⟨⟨hgt, hlt⟩, hodd⟩, noDivRange_complete n hp 5 0⟩

private def isOddPrimeBig (n : ℕ) : Bool :=
  if n ≤ 2 || n % 2 == 0 then false
  else if n < 16641 then noDivRange n 0 6
  else if n < 66049 then noDivRange n 0 7
  else if n < 263169 then noDivRange n 0 8
  else if n < 1050625 then noDivRange n 0 9
  else false

private theorem isOddPrimeBig_prime (n : ℕ) (h : isOddPrimeBig n = true) : n.Prime := by
  unfold isOddPrimeBig at h
  split at h
  · simp at h
  next hbase =>
    have hgt : 2 < n := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hbase; omega
    have hodd : n % 2 ≠ 0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hbase; exact hbase.2
    split at h
    · exact prime_of_noDivRange n 6 hgt hodd (by omega) h
    split at h
    · exact prime_of_noDivRange n 7 hgt hodd (by omega) h
    split at h
    · exact prime_of_noDivRange n 8 hgt hodd (by omega) h
    split at h
    · exact prime_of_noDivRange n 9 hgt hodd (by omega) h
    · simp at h

private def pow10Digits (y : ℕ) : ℕ :=
  if y < 10 then 10
  else if y < 100 then 100
  else 1000

private theorem pow10Digits_eq (y : ℕ) (hy1 : 1 ≤ y) (hy2 : y < 1000) :
    10 ^ (Nat.digits 10 y).length = pow10Digits y := by
  unfold pow10Digits
  by_cases h1 : y < 10
  · simp only [h1, ↓reduceIte]
    rw [Nat.digits_def' (by omega) (by omega)]
    have h0 : y / 10 = 0 := by omega
    rw [h0]; simp
  · simp only [h1, ↓reduceIte]
    by_cases h2 : y < 100
    · simp only [h2, ↓reduceIte]
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      have h0 : y / 10 / 10 = 0 := by omega
      rw [h0]; simp
    · simp only [h2, ↓reduceIte]
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      have h0 : y / 10 / 10 / 10 = 0 := by omega
      rw [h0]; simp

private def w0 : Array (ℕ × ℕ) := #[(2, 3), (3, 7), (5, 3), (7, 3), (11, 19), (13, 3), (17, 31), (19, 3), (23, 3), (29, 7), (31, 11), (37, 17), (41, 3), (43, 3), (47, 3), (53, 3), (59, 13), (61, 3), (67, 29), (71, 3), (73, 23), (79, 3), (83, 3), (89, 7), (97, 41), (101, 7), (103, 3), (107, 3), (109, 3), (113, 3), (127, 3), (131, 31), (137, 7), (139, 3), (149, 3), (151, 3), (157, 11), (163, 3), (167, 7), (173, 19), (179, 3), (181, 11), (191, 7), (193, 11), (197, 3), (199, 11), (211, 3), (223, 23), (227, 7), (229, 47), (233, 19), (239, 3), (241, 23), (251, 3), (257, 7), (263, 3), (269, 7), (271, 11), (277, 3), (281, 3), (283, 11), (293, 3), (307, 23), (311, 7), (313, 3), (317, 3), (331, 3), (337, 29), (347, 7), (349, 11), (353, 7), (359, 3), (367, 11), (373, 23), (379, 3), (383, 3), (389, 3), (397, 3), (401, 13), (409, 23)]
private def w1 : Array (ℕ × ℕ) := #[(419, 139), (421, 3), (431, 61), (433, 3), (439, 3), (443, 3), (449, 3), (457, 3), (461, 3), (463, 3), (467, 3), (479, 31), (487, 3), (491, 3), (499, 3), (503, 7), (509, 7), (521, 37), (523, 11), (541, 3), (547, 3), (557, 7), (563, 37), (569, 37), (571, 3), (577, 17), (587, 3), (593, 7), (599, 7), (601, 3), (607, 17), (613, 3), (617, 3), (619, 17), (631, 3), (641, 13), (643, 53), (647, 7), (653, 3), (659, 13), (661, 11), (673, 3), (677, 3), (683, 3), (691, 47), (701, 3), (709, 17), (719, 19), (727, 29), (733, 11), (739, 11), (743, 7), (751, 41), (757, 3), (761, 3), (769, 3), (773, 67), (787, 11), (797, 13), (809, 3), (811, 23), (821, 3), (823, 3), (827, 31), (829, 11), (839, 3), (853, 3), (857, 7), (859, 3), (863, 3), (877, 3), (881, 7), (883, 3), (887, 19), (907, 3), (911, 7), (919, 59), (929, 3), (937, 3), (941, 13)]
private def w2 : Array (ℕ × ℕ) := #[(947, 7), (953, 43), (967, 23), (971, 3), (977, 3), (983, 7), (991, 89), (997, 11), (1009, 59), (1013, 3), (1019, 3), (1021, 3), (1031, 3), (1033, 41), (1039, 41), (1049, 7), (1051, 47), (1061, 7), (1063, 3), (1069, 3), (1087, 3), (1091, 7), (1093, 23), (1097, 3), (1103, 43), (1109, 13), (1117, 17), (1123, 59), (1129, 17), (1151, 7), (1153, 11), (1163, 19), (1171, 3), (1181, 7), (1187, 3), (1193, 7), (1201, 3), (1213, 3), (1217, 3), (1223, 3), (1229, 3), (1231, 3), (1237, 23), (1249, 11), (1259, 19), (1277, 37), (1279, 3), (1283, 7), (1289, 3), (1291, 11), (1297, 3), (1301, 3), (1303, 3), (1307, 3), (1319, 7), (1321, 29), (1327, 11), (1361, 7), (1367, 31), (1373, 3), (1381, 23), (1399, 23), (1409, 31), (1423, 47), (1427, 3), (1429, 3), (1433, 7), (1439, 3), (1447, 3), (1451, 3), (1453, 3), (1459, 11), (1471, 17), (1481, 3), (1483, 11), (1487, 7), (1489, 3), (1493, 61), (1499, 13), (1511, 7)]
private def w3 : Array (ℕ × ℕ) := #[(1523, 3), (1531, 11), (1543, 23), (1549, 11), (1553, 7), (1559, 7), (1567, 23), (1571, 7), (1579, 3), (1583, 7), (1597, 29), (1601, 7), (1607, 3), (1609, 11), (1613, 31), (1619, 3), (1621, 11), (1627, 11), (1637, 7), (1657, 3), (1663, 41), (1667, 3), (1669, 17), (1693, 3), (1697, 7), (1699, 17), (1709, 3), (1721, 19), (1723, 17), (1733, 13), (1741, 3), (1747, 11), (1753, 23), (1759, 3), (1777, 23), (1783, 3), (1787, 3), (1789, 3), (1801, 3), (1811, 3), (1823, 7), (1831, 11), (1847, 3), (1861, 11), (1867, 17), (1871, 3), (1873, 17), (1877, 3), (1879, 11), (1889, 37), (1901, 7), (1907, 13), (1913, 3), (1931, 7), (1933, 41), (1949, 31), (1951, 3), (1973, 3), (1979, 7), (1987, 11), (1993, 3)]

private def getPair (n : ℕ) : ℕ × ℕ :=
  if n < 80 then w0.getD n (0, 0)
  else if n < 160 then w1.getD (n - 80) (0, 0)
  else if n < 240 then w2.getD (n - 160) (0, 0)
  else w3.getD (n - 240) (0, 0)

private def P (n : ℕ) : ℕ := (getPair n).1
private def Q (n : ℕ) : ℕ := (getPair n).2

private def noPrimeInGap (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => !isPrime2000 (a + 1 + k) && noPrimeInGap a k

private theorem noPrimeInGap_sound (a : ℕ) :
    ∀ len, noPrimeInGap a len = true → ∀ x, a < x → x ≤ a + len → x < 4489 → ¬ x.Prime
  | 0, _, x, h1, h2, _ => by omega
  | len + 1, h, x, h1, h2, hlt => by
      simp only [noPrimeInGap, Bool.and_eq_true, Bool.not_eq_true'] at h
      by_cases hx : x = a + 1 + len
      · subst hx
        intro hp
        have := isPrime2000_complete (a + 1 + len) hlt hp
        rw [h.1] at this; simp at this
      · exact noPrimeInGap_sound a len h.2 x h1 (by omega) hlt

private def checkStep (n : ℕ) : Bool :=
  if 300 < n then true
  else
    let p := P n
    let q := Q n
    let gapOk :=
      if n < 300 then
        let pnext := P (n + 1)
        decide (p < pnext ∧ pnext < 4489) && noPrimeInGap p (pnext - p - 1)
      else true
    isPrime2000 p && isPrime2000 q && decide (1 ≤ q ∧ q < 1000) &&
    isOddPrimeBig ((p + q) * pow10Digits q + q) && gapOk

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => checkStep lo
  | d + 1 => checkRange lo d && checkRange (lo + 2 ^ d) d

private theorem checkRange_sound :
    ∀ d lo, checkRange lo d = true → ∀ n, lo ≤ n → n < lo + 2 ^ d → checkStep n = true
  | 0, lo, h, n, hlo, hhi => by
      have : n = lo := by omega
      subst this; exact h
  | d + 1, lo, h, n, hlo, hhi => by
      simp only [checkRange, Bool.and_eq_true] at h
      by_cases hmid : n < lo + 2 ^ d
      · exact checkRange_sound d lo h.1 n hlo hmid
      · exact checkRange_sound d (lo + 2 ^ d) h.2 n (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private theorem chk0 : checkRange 0 7 = true := by decide +kernel
private theorem chk1 : checkRange 128 7 = true := by decide +kernel
private theorem chk2 : checkRange 256 6 = true := by decide +kernel

private theorem checkStep_true (n : ℕ) (hn : n ≤ 300) : checkStep n = true := by
  by_cases h0 : n < 128
  · exact checkRange_sound 7 0 chk0 n (Nat.zero_le n) h0
  by_cases h1 : n < 256
  · exact checkRange_sound 7 128 chk1 n (by omega) (by omega)
  exact checkRange_sound 6 256 chk2 n (by omega) (by omega)

private theorem P_prime (n : ℕ) (hn : n ≤ 300) : (P n).Prime := by
  have hc := checkStep_true n hn
  have hnot : ¬ 300 < n := by omega
  simp only [checkStep, hnot, ↓reduceIte, Bool.and_eq_true] at hc
  exact isPrime2000_sound _ hc.1.1.1.1

private theorem count_eq_between (a b : ℕ) (hab : a < b)
    (ha : a.Prime) (hgap : ∀ x, a < x → x < b → ¬ x.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
  have hstep : ∀ k, Nat.count Nat.Prime (a + 1 + k) =
      if a + 1 + k ≤ b then Nat.count Nat.Prime a + 1 else Nat.count Nat.Prime (a + 1 + k) := by
    intro k
    induction k with
    | zero =>
        split
        · rw [Nat.count_succ, if_pos ha]
        · rfl
    | succ k ih =>
        split
        next hle =>
          have hle' : a + 1 + k ≤ b := by omega
          rw [if_pos hle'] at ih
          have hnp : ¬ (a + 1 + k).Prime := hgap (a + 1 + k) (by omega) (by omega)
          rw [show a + 1 + (k + 1) = (a + 1 + k) + 1 by omega, Nat.count_succ, if_neg hnp, ih]
        · rfl
  have := hstep (b - a - 1)
  have h1 : a + 1 + (b - a - 1) = b := by omega
  rw [h1, if_pos (le_refl b)] at this
  exact this

private theorem count_P : ∀ n, n ≤ 300 → Nat.count Nat.Prime (P n) = n
  | 0, _ => by
      change Nat.count Nat.Prime 2 = 0
      decide
  | n + 1, hn => by
      have ih := count_P n (by omega)
      have hc := checkStep_true n (by omega)
      have hnot : ¬ 300 < n := by omega
      have hlt300 : n < 300 := by omega
      simp only [checkStep, hnot, hlt300, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc.2 with ⟨⟨hplt, hpbnd⟩, hngap⟩
      have hgap : ∀ x, P n < x → x < P (n + 1) → ¬ x.Prime := by
        intro x hx1 hx2
        exact noPrimeInGap_sound (P n) (P (n + 1) - P n - 1) hngap x hx1 (by omega) (by omega)
      rw [count_eq_between (P n) (P (n + 1)) hplt (P_prime n (by omega)) hgap, ih]

private theorem nth_prime_eq_P (n : ℕ) (hn : n ≤ 300) :
    Nat.nth Nat.Prime n = P n := by
  have h := Nat.nth_count (P_prime n hn)
  rwa [count_P n hn] at h

end A375552Proof

theorem OMA.solution : OMA.R_oeis_a375552_R1_H1_R1_H1_R1.H1 := by
  intro n hn
  have hc := A375552Proof.checkStep_true n hn
  have hnot : ¬ 300 < n := by omega
  simp only [A375552Proof.checkStep, hnot, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc.1 with ⟨⟨⟨_, hq_p⟩, ⟨hq1, hq2⟩⟩, hcat_p⟩
  refine ⟨A375552Proof.Q n, A375552Proof.isPrime2000_sound _ hq_p, ?_⟩
  rw [A375552Proof.nth_prime_eq_P n hn]
  unfold OMA.S_oeis_a375552.cat
  rw [A375552Proof.pow10Digits_eq _ hq1 hq2]
  exact A375552Proof.isOddPrimeBig_prime _ hcat_p
