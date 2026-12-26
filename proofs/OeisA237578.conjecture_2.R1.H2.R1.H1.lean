import OMAReductions.R_OeisA237578_conjecture_2_R1_H2_R1
import Mathlib

/-!
Proof of `OMA.R_OeisA237578_conjecture_2_R1_H2_R1.H1`:
for every `n ≤ 300`, `OeisA237578.a n = 1` implies `n = 5 ∨ n = 8 ∨ n = 13`.
-/

namespace OeisA237578_H1_Proof

private def noDivFrom (m d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > m then true
    else (m % d != 0) && noDivFrom m (d + 1) fuel

private def isPrimeLt10000 (m : ℕ) : Bool :=
  decide (2 ≤ m) && noDivFrom m 2 100

private lemma noDivFrom_iff (m d fuel : ℕ) (hfuel : ∀ k, k * k ≤ m → k < d + fuel) :
    noDivFrom m d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ m → m % k ≠ 0 := by
  induction fuel generalizing d with
  | zero =>
    simp only [noDivFrom, true_iff]
    intro k hdk hsq
    have := hfuel k hsq
    omega
  | succ fuel ih =>
    simp only [noDivFrom]
    split_ifs with hgt
    · simp only [true_iff]
      intro k hdk hsq
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hfuel' : ∀ k, k * k ≤ m → k < d + 1 + fuel := fun k hsq => by
        have := hfuel k hsq
        omega
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, ih (d + 1) hfuel']
      constructor
      · rintro ⟨hd, hrest⟩ k hdk hsq
        rcases eq_or_lt_of_le hdk with rfl | hlt
        · exact hd
        · exact hrest k (by omega) hsq
      · intro h
        exact ⟨h d le_rfl (by omega), fun k hdk hsq => h k (by omega) hsq⟩

private lemma isPrimeLt10000_iff {m : ℕ} (hm : m < 10000) :
    isPrimeLt10000 m = true ↔ m.Prime := by
  have hfuel : ∀ k, k * k ≤ m → k < 2 + 100 := fun k hsq => by
    by_contra h
    have hk : 102 ≤ k := by omega
    have : 102 * 102 ≤ k * k := Nat.mul_le_mul hk hk
    omega
  simp only [isPrimeLt10000, Bool.and_eq_true, decide_eq_true_eq, noDivFrom_iff m 2 100 hfuel]
  constructor
  · rintro ⟨hm2, hnd⟩
    by_contra hnp
    have hmf_ge : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
    have hmf_sq : m.minFac * m.minFac ≤ m := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    exact hnd m.minFac hmf_ge hmf_sq (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · intro hp
    refine ⟨hp.two_le, fun k hk2 hsq hmod => ?_⟩
    have hdvd : k ∣ m := Nat.dvd_of_mod_eq_zero hmod
    have hlt : k < m := by
      have : k * 2 ≤ k * k := Nat.mul_le_mul_left k hk2
      omega
    rcases hp.eq_one_or_self_of_dvd k hdvd with h1 | hself <;> omega

private lemma primeCounting_succ (m : ℕ) :
    Nat.primeCounting (m + 1) =
      Nat.primeCounting m + if (m + 1).Prime then 1 else 0 := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]

private def checkQueries : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | fuel + 1, m, cnt, (q, p) :: qs =>
    if m < q then
      decide (m + 1 < 10000) &&
      checkQueries fuel (m + 1) (cnt + if isPrimeLt10000 (m + 1) then 1 else 0) ((q, p) :: qs)
    else if m == q then
      (cnt == p) && checkQueries fuel m cnt qs
    else
      false

private lemma checkQueries_sound (fuel m cnt : ℕ) (qs : List (ℕ × ℕ))
    (hcnt : cnt = Nat.primeCounting m)
    (hchk : checkQueries fuel m cnt qs = true) :
    ∀ qp ∈ qs, qp.2 = Nat.primeCounting qp.1 := by
  induction fuel generalizing m cnt qs with
  | zero =>
    cases qs with
    | nil => simp
    | cons _ _ => simp [checkQueries] at hchk
  | succ fuel ih =>
    cases qs with
    | nil => simp
    | cons qp qs =>
      rcases qp with ⟨q, p⟩
      simp only [checkQueries] at hchk
      by_cases hlt : m < q
      · rw [if_pos hlt] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨hm1, hrec⟩
        have hcnt' : cnt + (if isPrimeLt10000 (m + 1) then 1 else 0) =
            Nat.primeCounting (m + 1) := by
          rw [hcnt, primeCounting_succ]
          congr 1
          by_cases hp : (m + 1).Prime
          · simp [hp, (isPrimeLt10000_iff hm1).mpr hp]
          · have hf : isPrimeLt10000 (m + 1) = false := by
              cases h : isPrimeLt10000 (m + 1) with
              | false => rfl
              | true => exact absurd ((isPrimeLt10000_iff hm1).mp h) hp
            simp [hp, hf]
        exact ih (m + 1) _ ((q, p) :: qs) hcnt' hrec
      · rw [if_neg hlt] at hchk
        by_cases heq : m = q
        · have hbeq : (m == q) = true := beq_iff_eq.mpr heq
          rw [if_pos hbeq] at hchk
          simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          rcases hchk with ⟨hcp, hrec⟩
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · simp [← hcp, hcnt, heq]
          · exact ih m cnt qs hcnt hrec x hx'
        · have hbeq : (m == q) = false := beq_false_of_ne heq
          rw [if_neg (by simp [hbeq])] at hchk
          simp at hchk

private def queries : List (ℕ × ℕ) := [
  (3, 2), (4, 2), (6, 3), (11, 5), (12, 5), (17, 7), (18, 7), (31, 11),
  (32, 11), (33, 11), (34, 11), (35, 11), (36, 11), (41, 13), (42, 13), (59, 17),
  (60, 17), (67, 19), (68, 19), (69, 19), (70, 19), (83, 23), (84, 23), (85, 23),
  (86, 23), (87, 23), (88, 23), (109, 29), (110, 29), (111, 29), (112, 29), (127, 31),
  (128, 31), (129, 31), (130, 31), (157, 37), (158, 37), (159, 37), (160, 37), (161, 37),
  (162, 37), (179, 41), (180, 41), (191, 43), (192, 43), (211, 47), (212, 47), (213, 47),
  (214, 47), (215, 47), (216, 47), (217, 47), (218, 47), (219, 47), (220, 47), (221, 47),
  (222, 47), (241, 53), (242, 53), (243, 53), (244, 53), (245, 53), (246, 53), (247, 53),
  (248, 53), (249, 53), (250, 53), (277, 59), (278, 59), (279, 59), (280, 59), (283, 61),
  (284, 61), (285, 61), (286, 61), (287, 61), (288, 61), (289, 61), (290, 61), (291, 61),
  (292, 61), (332, 67), (334, 67), (335, 67), (336, 67), (354, 71), (356, 71), (357, 71),
  (358, 71), (368, 73), (369, 73), (370, 73), (372, 73), (402, 79), (404, 79), (405, 79),
  (406, 79), (408, 79), (432, 83), (462, 89), (510, 97), (512, 97), (513, 97), (514, 97),
  (515, 97), (516, 97), (517, 97), (518, 97), (519, 97), (520, 97), (548, 101), (549, 101),
  (550, 101), (552, 101), (553, 101), (554, 101), (555, 101), (556, 101), (564, 103), (565, 103),
  (566, 103), (567, 103), (568, 103), (588, 107), (590, 107), (591, 107), (592, 107), (600, 109),
  (618, 113), (711, 127), (712, 127), (714, 127), (715, 127), (717, 127), (740, 131), (741, 131),
  (742, 131), (774, 137), (775, 137), (776, 137), (777, 137), (780, 137), (783, 137), (784, 137),
  (785, 137), (786, 137), (798, 139), (800, 139), (801, 139), (804, 139), (805, 139), (807, 139),
  (808, 139), (860, 149), (861, 149), (879, 151), (880, 151), (920, 157), (924, 157), (928, 157),
  (968, 163), (970, 163), (992, 167), (995, 167), (996, 167), (1064, 179), (1065, 179), (1066, 179),
  (1068, 179), (1088, 181), (1089, 181), (1090, 181), (1155, 191), (1156, 191), (1158, 191), (1160, 191),
  (1172, 193), (1175, 193), (1176, 193), (1177, 193), (1179, 193), (1180, 193), (1205, 197), (1208, 197),
  (1211, 197), (1218, 199), (1220, 199), (1222, 199), (1410, 223), (1416, 223), (1422, 223), (1434, 227),
  (1435, 227), (1448, 229), (1449, 229), (1476, 233), (1477, 233), (1480, 233), (1500, 239), (1503, 239),
  (1504, 239), (1506, 239), (1507, 239), (1510, 239), (1524, 241), (1528, 241), (1530, 241), (1626, 257),
  (1672, 263), (1674, 263), (1680, 263), (1683, 263), (1686, 263), (1690, 263), (1728, 269), (1729, 269),
  (1746, 271), (1788, 277), (1824, 281), (1827, 281), (1830, 281), (1848, 283), (1854, 283), (1855, 283),
  (1859, 283), (1860, 283), (1914, 293), (1918, 293), (1920, 293), (1921, 293), (1925, 293), (1926, 293),
  (1930, 293), (2028, 307), (2067, 311), (2100, 317), (2104, 317), (2106, 317), (2223, 331), (2230, 331),
  (2235, 331), (2270, 337), (2346, 347), (2353, 349), (2421, 359), (2482, 367), (2484, 367), (2486, 367),
  (2496, 367), (2497, 367), (2650, 383), (2652, 383), (2720, 397), (2805, 409), (2808, 409), (2810, 409),
  (2816, 409), (2898, 419), (2899, 419), (2912, 421), (2916, 421), (3003, 431), (3075, 439), (3116, 443),
  (3180, 449), (3230, 457), (3240, 457), (3260, 461), (3262, 461), (3263, 461), (3267, 461), (3472, 487),
  (3484, 487), (3523, 491), (3564, 499), (3570, 499), (3598, 503), (3600, 503), (3640, 509), (3762, 523),
  (3912, 541), (3945, 547), (4032, 557), (4048, 557), (4137, 569), (4218, 577), (4275, 587), (4347, 593),
  (4470, 607), (4554, 617), (4560, 617), (4572, 619), (4576, 619), (4577, 619), (4580, 619), (4672, 631),
  (4788, 643), (4809, 647), (5060, 677), (5070, 677), (5382, 709), (5635, 739), (5764, 757), (5876, 773),
  (6600, 853), (6825, 877), (7290, 929), (7665, 971), (8854, 1103), (9867, 1217)
]

private def witnessTable : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (1, 2, 2, 3), (1, 2, 3, 5), (0, 0, 0, 0),
  (1, 3, 2, 5), (5, 11, 6, 13), (0, 0, 0, 0), (2, 7, 4, 11), (6, 17, 7, 19), (1, 5, 3, 11),
  (1, 5, 3, 11), (0, 0, 0, 0), (3, 13, 5, 19), (4, 17, 12, 41), (2, 11, 7, 29), (1, 7, 2, 11),
  (1, 7, 2, 11), (13, 53, 15, 61), (3, 17, 8, 37), (2, 13, 4, 23), (4, 23, 5, 29), (3, 19, 7, 37),
  (8, 43, 9, 47), (10, 53, 22, 101), (5, 31, 11, 61), (6, 37, 8, 47), (3, 23, 4, 29), (3, 23, 10, 61),
  (2, 17, 6, 41), (1, 11, 7, 47), (1, 11, 4, 31), (1, 11, 14, 89), (1, 11, 2, 19), (1, 11, 2, 19),
  (1, 11, 5, 41), (3, 29, 6, 47), (21, 139, 28, 179), (19, 131, 20, 137), (4, 37, 7, 59), (1, 13, 6, 53),
  (1, 13, 2, 23), (2, 23, 3, 31), (2, 23, 5, 47), (4, 41, 9, 79), (8, 73, 12, 101), (11, 97, 12, 103),
  (4, 43, 6, 61), (5, 53, 12, 107), (5, 53, 11, 101), (7, 71, 8, 79), (10, 97, 15, 137), (3, 37, 4, 47),
  (3, 37, 4, 47), (2, 29, 4, 47), (2, 29, 5, 59), (5, 61, 9, 97), (5, 61, 7, 79), (1, 17, 6, 71),
  (1, 17, 3, 41), (4, 53, 9, 101), (4, 53, 6, 73), (9, 103, 23, 229), (2, 31, 3, 43), (2, 31, 8, 97),
  (7, 89, 14, 157), (1, 19, 5, 67), (1, 19, 6, 79), (1, 19, 8, 101), (1, 19, 4, 59), (3, 47, 4, 61),
  (3, 47, 4, 61), (3, 47, 4, 61), (3, 47, 5, 73), (8, 109, 20, 239), (14, 179, 22, 263), (6, 89, 12, 157),
  (10, 137, 26, 307), (2, 37, 7, 101), (2, 37, 10, 139), (2, 37, 3, 53), (3, 53, 13, 179), (1, 23, 3, 53),
  (1, 23, 4, 67), (1, 23, 6, 97), (1, 23, 6, 97), (1, 23, 9, 137), (1, 23, 10, 151), (4, 71, 8, 127),
  (2, 41, 17, 241), (19, 269, 32, 421), (4, 73, 6, 101), (3, 59, 4, 73), (6, 103, 13, 199), (3, 61, 34, 457),
  (2, 43, 3, 61), (3, 61, 8, 137), (6, 107, 8, 137), (11, 181, 17, 263), (6, 109, 8, 139), (4, 79, 8, 139),
  (4, 79, 5, 97), (5, 97, 6, 113), (5, 97, 24, 367), (11, 191, 16, 263), (2, 47, 7, 131), (2, 47, 11, 193),
  (2, 47, 4, 83), (1, 29, 2, 47), (1, 29, 2, 47), (1, 29, 2, 47), (1, 29, 3, 67), (5, 103, 17, 293),
  (7, 139, 16, 281), (7, 139, 8, 157), (8, 157, 10, 191), (18, 317, 19, 331), (3, 71, 5, 107), (3, 71, 6, 127),
  (5, 109, 14, 263), (2, 53, 8, 163), (2, 53, 10, 199), (2, 53, 3, 73), (2, 53, 3, 73), (2, 53, 12, 239),
  (23, 419, 32, 557), (1, 31, 12, 241), (1, 31, 4, 97), (1, 31, 4, 97), (1, 31, 4, 97), (6, 137, 9, 193),
  (7, 157, 14, 283), (6, 139, 8, 179), (3, 79, 6, 139), (3, 79, 24, 457), (3, 79, 8, 181), (4, 101, 11, 239),
  (4, 101, 17, 347), (2, 59, 4, 101), (2, 59, 12, 263), (4, 103, 10, 223), (2, 61, 4, 103), (2, 61, 5, 127),
  (2, 61, 3, 83), (2, 61, 8, 191), (2, 61, 17, 367), (4, 107, 8, 193), (4, 107, 5, 131), (12, 277, 15, 331),
  (4, 109, 10, 239), (8, 197, 10, 239), (7, 179, 11, 263), (10, 241, 11, 263), (3, 89, 6, 157), (5, 137, 12, 283),
  (5, 137, 13, 307), (1, 37, 5, 137), (1, 37, 9, 223), (1, 37, 13, 311), (1, 37, 5, 139), (1, 37, 5, 139),
  (1, 37, 13, 317), (20, 461, 24, 541), (9, 233, 19, 443), (7, 191, 17, 409), (2, 67, 6, 167), (2, 67, 9, 239),
  (2, 67, 7, 193), (10, 263, 11, 283), (3, 97, 9, 241), (3, 97, 13, 331), (3, 97, 5, 149), (3, 97, 7, 197),
  (7, 199, 11, 293), (11, 293, 12, 317), (5, 151, 16, 409), (2, 71, 8, 223), (2, 71, 4, 127), (1, 41, 2, 71),
  (1, 41, 18, 457), (8, 229, 13, 349), (16, 421, 20, 509), (3, 101, 10, 281), (2, 73, 3, 101), (2, 73, 3, 101),
  (2, 73, 9, 263), (9, 263, 15, 409), (3, 103, 8, 239), (3, 103, 23, 593), (17, 457, 24, 617), (1, 43, 8, 241),
  (1, 43, 9, 269), (6, 191, 10, 293), (4, 137, 5, 163), (4, 137, 26, 677), (3, 107, 4, 137), (3, 107, 21, 569),
  (18, 499, 19, 523), (5, 167, 23, 619), (3, 109, 4, 139), (2, 79, 4, 139), (2, 79, 4, 139), (2, 79, 6, 199),
  (2, 79, 13, 383), (7, 227, 15, 439), (3, 113, 9, 283), (7, 229, 12, 367), (12, 367, 14, 421), (8, 263, 18, 523),
  (8, 263, 10, 317), (1, 47, 7, 233), (1, 47, 15, 449), (1, 47, 5, 179), (1, 47, 9, 293), (1, 47, 4, 149),
  (1, 47, 2, 83), (1, 47, 16, 487), (1, 47, 5, 181), (1, 47, 35, 971), (1, 47, 4, 151), (1, 47, 12, 383),
  (1, 47, 19, 577), (10, 331, 13, 419), (13, 421, 18, 557), (16, 503, 19, 587), (11, 367, 26, 773), (10, 337, 11, 367),
  (8, 281, 20, 617), (20, 619, 21, 647), (4, 157, 22, 677), (2, 89, 4, 157), (4, 157, 5, 191), (14, 461, 38, 1103),
  (9, 317, 12, 409), (5, 193, 6, 223), (5, 193, 6, 223), (3, 127, 6, 223), (3, 127, 15, 499), (3, 127, 6, 227),
  (7, 263, 8, 293), (1, 53, 5, 197), (1, 53, 4, 163), (1, 53, 12, 421), (1, 53, 5, 199), (1, 53, 23, 739),
  (1, 53, 6, 233), (1, 53, 3, 131), (1, 53, 4, 167), (1, 53, 4, 167), (1, 53, 6, 239), (6, 239, 13, 461),
  (16, 557, 19, 643), (16, 557, 18, 617), (6, 241, 18, 619), (2, 97, 6, 241), (2, 97, 11, 409), (2, 97, 14, 503),
  (2, 97, 3, 137), (2, 97, 3, 137), (2, 97, 3, 137), (3, 137, 7, 281), (3, 137, 22, 757), (8, 317, 15, 547),
  (7, 283, 25, 853), (7, 283, 10, 383), (3, 139, 4, 179), (3, 139, 4, 179), (3, 139, 13, 487), (3, 139, 9, 359),
  (12, 457, 27, 929), (6, 257, 13, 491), (4, 181, 10, 397), (11, 431, 25, 877), (2, 101, 7, 293), (2, 101, 7, 293),
  (2, 101, 9, 367), (1, 59, 2, 101), (1, 59, 2, 101), (1, 59, 6, 263), (1, 59, 6, 263), (6, 263, 10, 409),
  (2, 103, 5, 223), (1, 61, 2, 103), (1, 61, 2, 103), (1, 61, 15, 587), (1, 61, 16, 619), (1, 61, 3, 149),
  (1, 61, 6, 269), (1, 61, 4, 191), (1, 61, 4, 191), (1, 61, 6, 271), (1, 61, 16, 631), (3, 151, 4, 193),
  (2, 107, 4, 193), (2, 107, 4, 193), (2, 107, 5, 233), (11, 461, 12, 499), (6, 277, 15, 607), (18, 709, 33, 1217),
  (2, 109, 5, 239)
]

private def checkWitnesses : Bool :=
  (List.range 301).all fun n =>
    if n == 0 || n == 1 || n == 2 || n == 5 || n == 8 || n == 13 then true
    else
      let (k1, p1, k2, p2) := witnessTable.getD n (0, 0, 0, 0)
      decide (1 ≤ k1) && decide (k1 < k2) && decide (k2 < n) &&
      decide (p1 < 10000) && decide (p2 < 10000) &&
      isPrimeLt10000 p1 && isPrimeLt10000 p2 &&
      queries.contains (k1 * n, p1) && queries.contains (k2 * n, p2)

private lemma queries_ok : checkQueries 11000 0 0 queries = true := by
  decide +kernel

private lemma witnesses_ok : checkWitnesses = true := by
  decide +kernel

private lemma queries_sound : ∀ qp ∈ queries, qp.2 = Nat.primeCounting qp.1 :=
  checkQueries_sound 11000 0 0 queries (by decide) queries_ok

private lemma a_eq_zero_of_le_two {n : ℕ} (hn : n ≤ 2) : OeisA237578.a n = 0 := by
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl | rfl
  · simp [OeisA237578.a]
  · simp [OeisA237578.a]
  · unfold OeisA237578.a
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton]
    have hpc : Nat.primeCounting (1 * 2) = 1 := by decide
    rw [hpc]
    decide

private lemma two_le_a_of_witnesses {n k1 k2 : ℕ}
    (hk1 : 1 ≤ k1) (hk12 : k1 < k2) (hk2 : k2 < n)
    (hp1 : (Nat.primeCounting (k1 * n)).Prime)
    (hp2 : (Nat.primeCounting (k2 * n)).Prime) :
    2 ≤ OeisA237578.a n := by
  unfold OeisA237578.a
  have hsub : ({k1, k2} : Finset ℕ) ⊆ Finset.Ico 1 n := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_Ico]
    rcases hk with rfl | rfl <;> omega
  have hle := Finset.sum_le_sum_of_subset (f := fun k => if (Nat.primeCounting (k * n)).Prime then 1 else 0) hsub
  have hne : k1 ≠ k2 := by omega
  rw [Finset.sum_pair hne, if_pos hp1, if_pos hp2] at hle
  exact hle

end OeisA237578_H1_Proof

open OeisA237578_H1_Proof in
theorem OMA.solution : OMA.R_OeisA237578_conjecture_2_R1_H2_R1.H1 := by
  intro n hn ha
  by_cases h5 : n = 5
  · exact Or.inl h5
  by_cases h8 : n = 8
  · exact Or.inr (Or.inl h8)
  by_cases h13 : n = 13
  · exact Or.inr (Or.inr h13)
  exfalso
  by_cases hle2 : n ≤ 2
  · have h0 := a_eq_zero_of_le_two hle2
    omega
  have hmem : n ∈ List.range 301 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp witnesses_ok n hmem
  have hcond : (n == 0 || n == 1 || n == 2 || n == 5 || n == 8 || n == 13) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    omega
  simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hall
  rcases hget : witnessTable.getD n (0, 0, 0, 0) with ⟨k1, p1, k2, p2⟩
  rw [hget] at hall
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem, decide_eq_true_eq] at hall
  rcases hall with ⟨⟨⟨⟨⟨⟨⟨⟨hk1, hk12⟩, hk2⟩, hp1_lt⟩, hp2_lt⟩, hp1_b⟩, hp2_b⟩, hq1⟩, hq2⟩
  have hp1_eq : p1 = Nat.primeCounting (k1 * n) := queries_sound (k1 * n, p1) hq1
  have hp2_eq : p2 = Nat.primeCounting (k2 * n) := queries_sound (k2 * n, p2) hq2
  have hp1 : (Nat.primeCounting (k1 * n)).Prime := hp1_eq ▸ (isPrimeLt10000_iff hp1_lt).mp hp1_b
  have hp2 : (Nat.primeCounting (k2 * n)).Prime := hp2_eq ▸ (isPrimeLt10000_iff hp2_lt).mp hp2_b
  have h2 := two_le_a_of_witnesses hk1 hk12 hk2 hp1 hp2
  omega
