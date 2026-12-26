import OMAReductions.R_oeis_a246826_R1_H1_R1

/-!
Prove `OMA.R_oeis_a246826_R1_H1_R1.H1`:
every `n ≤ 300` outside `{0, 10, 26, 30, 36, 136, 156}` has a twin prime member
strictly between `n ^ 2 + n` and `n ^ 2 + 3 * n + 2`.
-/

namespace A246826H1

private def noDivStep (p d : ℕ) : ℕ → Bool
  | 0 => d * d > p
  | f + 1 =>
    if d * d > p then true
    else p % d != 0 && p % (d + 2) != 0 && noDivStep p (d + 6) f

private lemma noDivStep_sound (p d f : ℕ) (hd : d % 6 = 5)
    (h : noDivStep p d f = true) :
    ∀ k : ℕ, d ≤ k → k * k ≤ p → k % 2 ≠ 0 → k % 3 ≠ 0 → p % k ≠ 0 := by
  induction f generalizing d with
  | zero =>
    intro k hdk hkp _ _
    simp only [noDivStep, decide_eq_true_eq] at h
    have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    omega
  | succ f ih =>
    unfold noDivStep at h
    by_cases hgt : d * d > p
    · intro k hdk hkp _ _
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases h with ⟨⟨h1, h2⟩, hrec⟩
      intro k hdk hkp hk2 hk3
      by_cases heq1 : k = d
      · subst heq1; exact h1
      · by_cases heq2 : k = d + 2
        · subst heq2; exact h2
        · have hge : d + 6 ≤ k := by omega
          exact ih (d + 6) (by omega) hrec k hge hkp hk2 hk3

private def isPrimeB (p : ℕ) : Bool :=
  if p < 2 then false
  else if p == 2 || p == 3 then true
  else if p % 2 == 0 || p % 3 == 0 then false
  else noDivStep p 5 55

private lemma isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  unfold isPrimeB at h
  by_cases hlt2 : p < 2
  · simp [hlt2] at h
  · simp only [hlt2, ↓reduceIte] at h
    by_cases h23 : p = 2 ∨ p = 3
    · rcases h23 with rfl | rfl <;> norm_num
    · have hne2 : p ≠ 2 := fun he => h23 (Or.inl he)
      have hne3 : p ≠ 3 := fun he => h23 (Or.inr he)
      have hcond : (p == 2 || p == 3) = false := by
        simp [hne2, hne3]
      rw [hcond] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hdiv : p % 2 = 0 ∨ p % 3 = 0
      · have : (p % 2 == 0 || p % 3 == 0) = true := by
          rcases hdiv with h2 | h3
          · simp [h2]
          · simp [h3]
        simp [this] at h
      · push Not at hdiv
        have hcond2 : (p % 2 == 0 || p % 3 == 0) = false := by
          simp [hdiv.1, hdiv.2]
        rw [hcond2] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_contra hnp
        have h1 : p ≠ 1 := by omega
        have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
        have hm_prime : p.minFac.Prime := Nat.minFac_prime h1
        have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
        have hm_mod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
        have hm2 : p.minFac ≠ 2 := fun he => hdiv.1 (by rwa [he] at hm_mod)
        have hm3 : p.minFac ≠ 3 := fun he => hdiv.2 (by rwa [he] at hm_mod)
        have hm_ge2 : 2 ≤ p.minFac := hm_prime.two_le
        have hm_mod2 : p.minFac % 2 ≠ 0 := by
          intro h0
          rcases hm_prime.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h' | h'
          · omega
          · exact hm2 h'.symm
        have hm_mod3 : p.minFac % 3 ≠ 0 := by
          intro h0
          rcases hm_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h' | h'
          · omega
          · exact hm3 h'.symm
        have hm_ge5 : 5 ≤ p.minFac := by omega
        have hsq' : p.minFac * p.minFac ≤ p := by simpa [sq] using hsq
        exact noDivStep_sound p 5 55 (by norm_num) h p.minFac hm_ge5 hsq' hm_mod2 hm_mod3 hm_mod

private def checkWitness (w : ℕ × ℕ × Bool) : Bool :=
  let (n, p, isPlus) := w
  decide (n * n + n < p) && decide (p < n * n + 3 * n + 2) && isPrimeB p &&
    if isPlus then isPrimeB (p + 2) else decide (2 ≤ p) && isPrimeB (p - 2)

private lemma checkWitness_sound (w : ℕ × ℕ × Bool) (h : checkWitness w = true) :
    let (n, p, _) := w
    n ^ 2 + n < p ∧ p < n ^ 2 + 3 * n + 2 ∧ _root_.OMA.S_oeis_a246826.IsTwinPrimeMember p := by
  rcases w with ⟨n, p, isPlus⟩
  unfold checkWitness at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hlo, hhi⟩, hp⟩, htwin⟩
  refine ⟨by simpa [sq] using hlo, by simpa [sq] using hhi, isPrimeB_sound p hp, ?_⟩
  cases isPlus
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at htwin
    exact Or.inr ⟨htwin.1, isPrimeB_sound (p - 2) htwin.2⟩
  · simp only [↓reduceIte] at htwin
    exact Or.inl (isPrimeB_sound (p + 2) htwin)

private def isExcB (n : ℕ) : Bool :=
  n == 0 || n == 10 || n == 26 || n == 30 || n == 36 || n == 136 || n == 156

private def coveredIn (xs : List (ℕ × ℕ × Bool)) (n : ℕ) : Bool :=
  isExcB n || xs.any (fun w => w.1 == n)

private lemma extract_from_chunk {xs : List (ℕ × ℕ × Bool)} {n : ℕ}
    (hvalid : xs.all checkWitness = true)
    (hcov : coveredIn xs n = true)
    (hn : ∀ p : ℕ, n ^ 2 + n < p → p < n ^ 2 + 3 * n + 2 →
      ¬ _root_.OMA.S_oeis_a246826.IsTwinPrimeMember p) :
    n = 0 ∨ n = 10 ∨ n = 26 ∨ n = 30 ∨ n = 36 ∨ n = 136 ∨ n = 156 ∨ n = 433 := by
  unfold coveredIn at hcov
  rw [Bool.or_eq_true] at hcov
  rcases hcov with hexc | hwit
  · unfold isExcB at hexc
    simp only [Bool.or_eq_true, beq_iff_eq] at hexc
    rcases hexc with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
      simp
  · rw [List.any_eq_true] at hwit
    rcases hwit with ⟨⟨n', p, isPlus⟩, hmem, heq⟩
    simp only [beq_iff_eq] at heq
    subst heq
    rw [List.all_eq_true] at hvalid
    have hw := checkWitness_sound (n', p, isPlus) (hvalid (n', p, isPlus) hmem)
    exact False.elim (hn p hw.1 hw.2.1 hw.2.2)

private def chunk0 : List (ℕ × ℕ × Bool) :=
[
    (1, 3, true), (2, 7, false), (3, 13, false), (4, 29, true), (5, 31, false),
    (6, 43, false), (7, 59, true), (8, 73, false), (9, 101, true), (11, 137, true),
    (12, 179, true), (13, 191, true), (14, 227, true), (15, 241, false), (16, 281, true),
    (17, 311, true), (18, 347, true), (19, 419, true), (20, 421, false), (21, 463, false),
    (22, 521, true), (23, 569, true), (24, 601, false), (25, 659, true), (27, 809, true),
    (28, 821, true), (29, 881, true), (31, 1019, true), (32, 1061, true), (33, 1151, true),
    (34, 1229, true), (35, 1277, true), (37, 1427, true), (38, 1483, false), (39, 1607, true),
    (40, 1667, true), (41, 1723, false), (42, 1871, true), (43, 1931, true), (44, 1997, true),
    (45, 2081, true), (46, 2237, true), (47, 2267, true), (48, 2381, true), (49, 2549, true) ]

private lemma chunk0_valid : chunk0.all checkWitness = true := by decide
private lemma chunk0_cov : (List.range 50).all (fun k => coveredIn chunk0 (0 + k)) = true := by decide

private def chunk1 : List (ℕ × ℕ × Bool) :=
[
    (50, 2551, false), (51, 2657, true), (52, 2789, true), (53, 2969, true), (54, 2971, false),
    (55, 3119, true), (56, 3251, true), (57, 3329, true), (58, 3461, true), (59, 3541, false),
    (60, 3671, true), (61, 3821, true), (62, 3917, true), (63, 4049, true), (64, 4217, true),
    (65, 4337, true), (66, 4423, false), (67, 4637, true), (68, 4721, true), (69, 4931, true),
    (70, 5009, true), (71, 5231, true), (72, 5279, true), (73, 5417, true), (74, 5639, true),
    (75, 5741, true), (76, 5867, true), (77, 6089, true), (78, 6197, true), (79, 6359, true),
    (80, 6551, true), (81, 6659, true), (82, 6827, true), (83, 7127, true), (84, 7211, true),
    (85, 7331, true), (86, 7487, true), (87, 7757, true), (88, 7877, true), (89, 8011, false),
    (90, 8219, true), (91, 8387, true), (92, 8597, true), (93, 8819, true), (94, 8969, true),
    (95, 9239, true), (96, 9341, true), (97, 9629, true), (98, 9719, true), (99, 9929, true) ]

private lemma chunk1_valid : chunk1.all checkWitness = true := by decide
private lemma chunk1_cov : (List.range 50).all (fun k => coveredIn chunk1 (50 + k)) = true := by decide

private def chunk2 : List (ℕ × ℕ × Bool) :=
[
    (100, 10139, true), (101, 10303, false), (102, 10529, true), (103, 10859, true), (104, 10937, true),
    (105, 11159, true), (106, 11351, true), (107, 11699, true), (108, 11777, true), (109, 12041, true),
    (110, 12239, true), (111, 12539, true), (112, 12821, true), (113, 12917, true), (114, 13217, true),
    (115, 13397, true), (116, 13679, true), (117, 13829, true), (118, 14081, true), (119, 14321, true),
    (120, 14549, true), (121, 14867, true), (122, 15137, true), (123, 15269, true), (124, 15581, true),
    (125, 15887, true), (126, 16061, true), (127, 16361, true), (128, 16631, true), (129, 16829, true),
    (130, 17189, true), (131, 17293, false), (132, 17579, true), (133, 17837, true), (134, 18119, true),
    (135, 18521, true), (137, 18911, true), (138, 19183, false), (139, 19469, true), (140, 19751, true),
    (141, 20023, false), (142, 20357, true), (143, 20639, true), (144, 20897, true), (145, 21191, true),
    (146, 21491, true), (147, 21839, true), (148, 22091, true), (149, 22367, true) ]

private lemma chunk2_valid : chunk2.all checkWitness = true := by decide
private lemma chunk2_cov : (List.range 50).all (fun k => coveredIn chunk2 (100 + k)) = true := by decide

private def chunk3 : List (ℕ × ℕ × Bool) :=
[
    (150, 22697, true), (151, 22961, true), (152, 23291, true), (153, 23563, false), (154, 23909, true),
    (155, 24181, false), (157, 24917, true), (158, 25169, true), (159, 25469, true), (160, 25799, true),
    (161, 26111, true), (162, 26681, true), (163, 26861, true), (164, 27061, false), (165, 27407, true),
    (166, 27737, true), (167, 28097, true), (168, 28409, true), (169, 28751, true), (170, 29129, true),
    (171, 29567, true), (172, 29759, true), (173, 30137, true), (174, 30467, true), (175, 30839, true),
    (176, 31153, false), (177, 31511, true), (178, 32027, true), (179, 32297, true), (180, 32609, true),
    (181, 32969, true), (182, 33329, true), (183, 33749, true), (184, 34127, true), (185, 34469, true),
    (186, 34841, true), (187, 35279, true), (188, 35533, false), (189, 36011, true), (190, 36341, true),
    (191, 36779, true), (192, 37199, true), (193, 37547, true), (194, 37991, true), (195, 38237, true),
    (196, 38651, true), (197, 39041, true), (198, 39509, true), (199, 39827, true) ]

private lemma chunk3_valid : chunk3.all checkWitness = true := by decide
private lemma chunk3_cov : (List.range 50).all (fun k => coveredIn chunk3 (150 + k)) = true := by decide

private def chunk4 : List (ℕ × ℕ × Bool) :=
[
    (200, 40427, true), (201, 40637, true), (202, 41141, true), (203, 41413, false), (204, 41849, true),
    (205, 42281, true), (206, 42643, false), (207, 43319, true), (208, 43541, true), (209, 43891, false),
    (210, 44381, true), (211, 44771, true), (212, 45179, true), (213, 45587, true), (214, 46049, true),
    (215, 46441, false), (216, 47057, true), (217, 47351, true), (218, 47743, false), (219, 48311, true),
    (220, 48647, true), (221, 49121, true), (222, 49529, true), (223, 49991, true), (224, 50459, true),
    (225, 50891, true), (226, 51341, true), (227, 51767, true), (228, 52289, true), (229, 52709, true),
    (230, 53147, true), (231, 53593, false), (232, 54401, true), (233, 54539, true), (234, 55049, true),
    (235, 55619, true), (236, 55933, false), (237, 56477, true), (238, 56891, true), (239, 57527, true),
    (240, 57899, true), (241, 58367, true), (242, 58907, true), (243, 59357, true), (244, 60089, true),
    (245, 60647, true), (246, 60763, false), (247, 61331, true), (248, 61979, true), (249, 62297, true) ]

private lemma chunk4_valid : chunk4.all checkWitness = true := by decide
private lemma chunk4_cov : (List.range 50).all (fun k => coveredIn chunk4 (200 + k)) = true := by decide

private def chunk5 : List (ℕ × ℕ × Bool) :=
[
    (250, 62927, true), (251, 63311, true), (252, 63839, true), (253, 64301, true), (254, 64781, true),
    (255, 65447, true), (256, 65837, true), (257, 66359, true), (258, 66851, true), (259, 67409, true),
    (260, 67931, true), (261, 68447, true), (262, 69029, true), (263, 69491, true), (264, 70001, true),
    (265, 70571, true), (266, 71261, true), (267, 71711, true), (268, 72101, true), (269, 72647, true),
    (270, 73361, true), (271, 73847, true), (272, 74381, true), (273, 75011, true), (274, 75389, true),
    (275, 75989, true), (276, 76541, true), (277, 77237, true), (278, 77687, true), (279, 78137, true),
    (280, 78779, true), (281, 79397, true), (282, 79811, true), (283, 80447, true), (284, 81017, true),
    (285, 81551, true), (286, 82139, true), (287, 82721, true), (288, 83233, false), (289, 84059, true),
    (290, 84391, false), (291, 84977, true), (292, 85619, true), (293, 86291, true), (294, 86927, true),
    (295, 87509, true), (296, 87959, true), (297, 88589, true), (298, 89519, true), (299, 89819, true) ]

private lemma chunk5_valid : chunk5.all checkWitness = true := by decide
private lemma chunk5_cov : (List.range 50).all (fun k => coveredIn chunk5 (250 + k)) = true := by decide

theorem solution_impl : OMA.R_oeis_a246826_R1_H1_R1.H1 := by
  intro n hle hn
  by_cases h0 : n < 50
  · exact extract_from_chunk chunk0_valid
      (by simpa [Nat.zero_add] using (List.all_eq_true.mp chunk0_cov n (List.mem_range.mpr (by omega)))) hn
  · by_cases h1 : n < 100
    · have hc := List.all_eq_true.mp chunk1_cov (n - 50) (List.mem_range.mpr (by omega))
      have heq : 50 + (n - 50) = n := by omega
      exact extract_from_chunk chunk1_valid (by simpa [heq] using hc) hn
    · by_cases h2 : n < 150
      · have hc := List.all_eq_true.mp chunk2_cov (n - 100) (List.mem_range.mpr (by omega))
        have heq : 100 + (n - 100) = n := by omega
        exact extract_from_chunk chunk2_valid (by simpa [heq] using hc) hn
      · by_cases h3 : n < 200
        · have hc := List.all_eq_true.mp chunk3_cov (n - 150) (List.mem_range.mpr (by omega))
          have heq : 150 + (n - 150) = n := by omega
          exact extract_from_chunk chunk3_valid (by simpa [heq] using hc) hn
        · by_cases h4 : n < 250
          · have hc := List.all_eq_true.mp chunk4_cov (n - 200) (List.mem_range.mpr (by omega))
            have heq : 200 + (n - 200) = n := by omega
            exact extract_from_chunk chunk4_valid (by simpa [heq] using hc) hn
          · by_cases h5 : n < 300
            · have hc := List.all_eq_true.mp chunk5_cov (n - 250) (List.mem_range.mpr (by omega))
              have heq : 250 + (n - 250) = n := by omega
              exact extract_from_chunk chunk5_valid (by simpa [heq] using hc) hn
            · have hn300 : n = 300 := by omega
              subst hn300
              have hw : checkWitness (300, 90371, true) = true := by decide
              have hs := checkWitness_sound (300, 90371, true) hw
              exact False.elim (hn 90371 hs.1 hs.2.1 hs.2.2)

end A246826H1

theorem OMA.solution : OMA.R_oeis_a246826_R1_H1_R1.H1 := A246826H1.solution_impl
