import OMAReductions.R_oeis_a159804_R1_H2_R1_H2_R1

namespace OeisA159804H1Proof

private def coprime19 (x : ℕ) : Bool :=
  x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0 &&
  x % 11 != 0 && x % 13 != 0 && x % 17 != 0 && x % 19 != 0

private lemma bne_zero_of_prime {x d : ℕ} (hx : x.Prime) (hd1 : 1 < d) (hdx : d < x) :
    (x % d != 0) = true := by
  rw [bne_iff_ne]
  intro h0
  rcases hx.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with rfl | rfl <;> omega

private lemma coprime19_of_prime {x : ℕ} (hx : x.Prime) (hgt : 19 < x) :
    coprime19 x = true := by
  unfold coprime19
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact bne_zero_of_prime hx (by omega) (by omega)

private def candList : List ℕ := [
  1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1073, 1081, 1087, 1091, 1093, 1097,
  1103, 1109, 1117, 1123, 1129, 1147, 1151, 1153, 1163, 1171, 1181, 1187, 1189, 1193, 1201, 1213, 1217, 1219,
  1223, 1229, 1231, 1237, 1247, 1249, 1259, 1271, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319,
  1321, 1327, 1333, 1357, 1361, 1363, 1367, 1369, 1373, 1381, 1399, 1403, 1409, 1423, 1427, 1429, 1433, 1439,
  1447, 1451, 1453, 1457, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1517, 1523, 1531, 1537, 1541,
  1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1591, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1633,
  1637, 1643, 1657, 1663, 1667, 1669, 1679, 1681, 1693, 1697, 1699, 1709, 1711, 1721, 1723, 1733, 1739, 1741,
  1747, 1753, 1759, 1763, 1769, 1777, 1783, 1787, 1789, 1801, 1811, 1817, 1823, 1829, 1831, 1847, 1849, 1861,
  1867, 1871, 1873, 1877, 1879, 1889, 1891, 1901, 1907, 1909, 1913, 1927, 1931, 1933, 1943, 1949, 1951, 1961,
  1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2021, 2027, 2029, 2039, 2047, 2053, 2059, 2063, 2069,
  2077, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2117, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2173, 2179,
  2183, 2201, 2203, 2207, 2209, 2213, 2221, 2231, 2237, 2239, 2243, 2251, 2257, 2263, 2267, 2269, 2273, 2279,
  2281, 2287, 2291, 2293, 2297, 2309, 2311, 2323, 2333, 2339, 2341, 2347, 2351, 2357, 2369, 2371, 2377, 2381,
  2383, 2389, 2393, 2399, 2407, 2411, 2417, 2419, 2423, 2437, 2441, 2447, 2449, 2459, 2461, 2467, 2473, 2477,
  2479, 2491, 2501, 2503, 2507, 2521, 2531, 2537, 2539, 2543, 2549, 2551, 2557, 2573, 2579, 2581, 2591, 2593,
  2599, 2609, 2617, 2621, 2623, 2627, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699,
  2701, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2747, 2749, 2753, 2759, 2767, 2773, 2777, 2789, 2791, 2797,
  2801, 2803, 2809, 2813, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2867, 2879, 2881, 2887, 2897, 2903, 2909,
  2911, 2917, 2921, 2923, 2927, 2929, 2939, 2953, 2957, 2963, 2969, 2971, 2987, 2993, 2999, 3001
]

private lemma candList_complete_aux :
    (List.range 2001).all (fun i => !coprime19 (1001 + i) || candList.contains (1001 + i)) = true := by
  decide +kernel

private lemma mem_candList {p : ℕ} (hlo : 1001 ≤ p) (hhi : p ≤ 3001) (hc : coprime19 p = true) :
    p ∈ candList := by
  have h := List.all_eq_true.mp candList_complete_aux (p - 1001) (List.mem_range.mpr (by omega))
  have heq : 1001 + (p - 1001) = p := by omega
  rw [heq, hc] at h
  simp only [Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at h
  exact h

private def oddQuot (m p : ℕ) : ℕ :=
  let k := (m * m) / p
  if (k + 1) % 2 == 1 then k + 1 else k + 2

private def hitPred (m p : ℕ) : Bool :=
  if m / 2 < p && p ≤ m then
    let r := oddQuot m p
    decide (p * r ≤ m * m + m) && coprime19 r
  else false

private def countHits (m : ℕ) : ℕ :=
  (candList.filter (hitPred m)).length

private def checkChunk (start len : ℕ) : Bool :=
  (List.range len).all (fun i =>
    let m := start + 2 * i
    decide (countHits m ≤ m / 33))

private lemma chunk0 : checkChunk 2001 100 = true := by decide +kernel
private lemma chunk1 : checkChunk 2201 100 = true := by decide +kernel
private lemma chunk2 : checkChunk 2401 100 = true := by decide +kernel
private lemma chunk3 : checkChunk 2601 100 = true := by decide +kernel
private lemma chunk4 : checkChunk 2801 101 = true := by decide +kernel

private lemma countHits_le (m : ℕ) (hlo : 2001 ≤ m) (hhi : m ≤ 3001) (hodd : Odd m) :
    countHits m ≤ m / 33 := by
  obtain ⟨u, hu⟩ := hodd
  have step : ∀ start len, checkChunk start len = true →
      start ≤ m → m < start + 2 * len → Odd start → countHits m ≤ m / 33 := by
    intro start len hchk hs1 hs2 hsodd
    obtain ⟨v, hv⟩ := hsodd
    have hi : (m - start) / 2 < len := by omega
    have hm : start + 2 * ((m - start) / 2) = m := by omega
    have h := List.all_eq_true.mp hchk ((m - start) / 2) (List.mem_range.mpr hi)
    simp only [hm, decide_eq_true_eq] at h
    exact h
  by_cases h1 : m < 2201
  · exact step 2001 100 chunk0 hlo h1 ⟨1000, rfl⟩
  · by_cases h2 : m < 2401
    · exact step 2201 100 chunk1 (by omega) h2 ⟨1100, rfl⟩
    · by_cases h3 : m < 2601
      · exact step 2401 100 chunk2 (by omega) h3 ⟨1200, rfl⟩
      · by_cases h4 : m < 2801
        · exact step 2601 100 chunk3 (by omega) h4 ⟨1300, rfl⟩
        · exact step 2801 101 chunk4 (by omega) (by omega) ⟨1400, rfl⟩

private lemma oddQuot_eq {m q : ℕ} (hm : 2001 ≤ m)
    (hq_lo : m ^ 2 < q) (hq_hi : q ≤ m ^ 2 + m)
    (hmin : m / 2 < q.minFac) (hr : (q / q.minFac).Prime) :
    q / q.minFac = oddQuot m q.minFac := by
  set p := q.minFac
  set r := q / q.minFac
  have hpr : p * r = q := Nat.mul_div_cancel' (Nat.minFac_dvd q)
  have hsq : m ^ 2 = m * m := sq m
  rw [hsq] at hq_lo hq_hi
  have hp_pos : 0 < p := by omega
  set k := (m * m) / p
  have hk_le : k * p ≤ m * m := Nat.div_mul_le_self (m * m) p
  have hk_lt : m * m < (k + 1) * p := by
    have hdm : p * k + (m * m) % p = m * m := Nat.div_add_mod (m * m) p
    have hml : (m * m) % p < p := Nat.mod_lt (m * m) hp_pos
    have hmul : (k + 1) * p = p * k + p := by ring
    omega
  have h2p : m < 2 * p := by omega
  have hr_ge : k + 1 ≤ r := by nlinarith
  have hr_le : r ≤ k + 2 := by nlinarith
  have hpr_le : p ≤ r := by
    have hdvd : r ∣ q := ⟨p, by linarith⟩
    exact Nat.minFac_le_of_dvd hr.two_le hdvd
  have hr_odd : r % 2 = 1 := by
    have hne : r % 2 ≠ 0 := by
      intro h0
      rcases hr.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    omega
  unfold oddQuot
  change r = if (k + 1) % 2 == 1 then k + 1 else k + 2
  split_ifs with h
  · have : (k + 1) % 2 = 1 := beq_iff_eq.mp h
    omega
  · have : (k + 1) % 2 ≠ 1 := fun h1 => h (beq_iff_eq.mpr h1)
    omega

theorem main : OMA.R_oeis_a159804_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi hodd
  let A := (Finset.Ioc (m ^ 2) (m ^ 2 + m)).filter
    (fun q => m / 2 < q.minFac ∧ (q / q.minFac).Prime)
  let B := (candList.filter (hitPred m)).toFinset
  have hcard_le : A.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn Nat.minFac ?_ ?_
    · intro q hq
      simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hq
      obtain ⟨⟨hq_lo, hq_hi⟩, hmin, hr⟩ := hq
      set p := q.minFac
      set r := q / q.minFac
      have hq1 : q ≠ 1 := by nlinarith
      have hp : p.Prime := Nat.minFac_prime hq1
      have hpr : p * r = q := Nat.mul_div_cancel' (Nat.minFac_dvd q)
      have hpr_le : p ≤ r := by
        have hdvd : r ∣ q := ⟨p, by linarith⟩
        exact Nat.minFac_le_of_dvd hr.two_le hdvd
      have hp_le_m : p ≤ m := by nlinarith
      have hr_eq : r = oddQuot m p := oddQuot_eq hlo hq_lo hq_hi hmin hr
      simp only [B, Finset.mem_coe, List.mem_toFinset, List.mem_filter]
      refine ⟨mem_candList (by omega) (by omega) (coprime19_of_prime hp (by omega)), ?_⟩
      unfold hitPred
      have hcond : (decide (m / 2 < p) && decide (p ≤ m)) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨hmin, hp_le_m⟩
      rw [if_pos hcond, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · rw [← hr_eq, hpr, ← sq]
        exact hq_hi
      · rw [← hr_eq]
        exact coprime19_of_prime hr (by omega)
    · intro q₁ hq₁ q₂ hq₂ heq
      simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hq₁ hq₂
      have hr₁ := oddQuot_eq hlo hq₁.1.1 hq₁.1.2 hq₁.2.1 hq₁.2.2
      have hr₂ := oddQuot_eq hlo hq₂.1.1 hq₂.1.2 hq₂.2.1 hq₂.2.2
      have h1 : q₁.minFac * (q₁ / q₁.minFac) = q₁ := Nat.mul_div_cancel' (Nat.minFac_dvd q₁)
      have h2 : q₂.minFac * (q₂ / q₂.minFac) = q₂ := Nat.mul_div_cancel' (Nat.minFac_dvd q₂)
      rw [← h1, ← h2, hr₁, hr₂, heq]
  have hB_le : B.card ≤ countHits m := List.toFinset_card_le _
  have hok : countHits m ≤ m / 33 := countHits_le m hlo hhi hodd
  have hlog : m.log2 ≤ 11 := by
    have hlt : m.log2 < 12 := (Nat.log2_lt (by omega)).mpr (by omega)
    omega
  have hlog_pos : 0 < 3 * m.log2 := by
    have hge : 1 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    omega
  have hdiv : m / 33 ≤ m / (3 * m.log2) := Nat.div_le_div_left (by omega) hlog_pos
  exact le_trans hcard_le (le_trans hB_le (le_trans hok hdiv))

end OeisA159804H1Proof

theorem OMA.solution : OMA.R_oeis_a159804_R1_H2_R1_H2_R1.H1 :=
  OeisA159804H1Proof.main
