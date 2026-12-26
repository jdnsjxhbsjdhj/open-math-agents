import OMAReductions.R_oeis_a251865_R1_H3_R1

/-!
Prove `OMA.R_oeis_a251865_R1_H3_R1.H1`:
every non-square `m ≤ 300` with `m % 8 ≠ 3` and `m % 8 ≠ 5` has an odd prime `p ≤ 37`
such that `orderOf (m : ZMod (p ^ 2)) = p * (p - 1)`.
-/

namespace A251865H1

private def powModAux (f b e q : ℕ) : ℕ :=
  match f with
  | 0 => 1 % q
  | f + 1 =>
    if e == 0 then 1 % q
    else
      let half := powModAux f ((b * b) % q) (e / 2) q
      if e % 2 == 0 then half else (half * b) % q

private lemma powModAux_eq (f b e q : ℕ) (h : e < 2 ^ f) :
    powModAux f b e q = b ^ e % q := by
  induction f generalizing b e with
  | zero =>
    have he : e = 0 := by omega
    subst he
    simp [powModAux]
  | succ f ih =>
    unfold powModAux
    by_cases he : e = 0
    · subst he; simp
    · simp only [beq_iff_eq, he, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [ih ((b * b) % q) (e / 2) hdiv]
      have hpow : ((b * b) % q) ^ (e / 2) % q = b ^ (2 * (e / 2)) % q := by
        rw [Nat.pow_mod, Nat.mod_mod_of_dvd _ (dvd_refl q), ← Nat.pow_mod, ← sq, ← pow_mul]
      by_cases hpar : e % 2 = 0
      · simp only [hpar, ↓reduceIte]
        have heq : 2 * (e / 2) = e := by omega
        rw [hpow, heq]
      · simp only [hpar, ↓reduceIte]
        have heq : 2 * (e / 2) + 1 = e := by omega
        rw [Nat.mul_mod, hpow, Nat.mod_mod_of_dvd _ (dvd_refl q), ← Nat.mul_mod, ← pow_succ, heq]

private def pfList : ℕ → List ℕ
  | 3 => [2, 3]
  | 5 => [2, 5]
  | 7 => [2, 3, 7]
  | 11 => [2, 5, 11]
  | 13 => [2, 3, 13]
  | 17 => [2, 17]
  | 19 => [2, 3, 19]
  | 23 => [2, 11, 23]
  | 29 => [2, 7, 29]
  | 31 => [2, 3, 5, 31]
  | 37 => [2, 3, 37]
  | _ => []

private def okPrime (p : ℕ) : Bool :=
  p == 3 || p == 5 || p == 7 || p == 11 || p == 13 ||
  p == 17 || p == 19 || p == 23 || p == 29 || p == 31 || p == 37

private lemma dvd_prime_eq {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (h : q ∣ r) : q = r := by
  rcases hr.eq_one_or_self_of_dvd q h with rfl | rfl
  · exact absurd hq Nat.not_prime_one
  · rfl

private lemma okPrime_props {p : ℕ} (hp : okPrime p = true) :
    p.Prime ∧ p ≠ 2 ∧ p * (p - 1) < 2 ^ 12 ∧
      ∀ q : ℕ, q.Prime → q ∣ p * (p - 1) → q ∈ pfList p := by
  unfold okPrime at hp
  simp only [Bool.or_eq_true, beq_iff_eq] at hp
  rcases hp with (((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  all_goals
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    intro q hq hdvd
    simp only [pfList, List.mem_cons, List.not_mem_nil, or_false]
  · have : q ∣ 2 * 3 := hdvd
    rcases hq.dvd_mul.mp this with h | h
    · exact Or.inl (dvd_prime_eq hq (by norm_num) h)
    · exact Or.inr (dvd_prime_eq hq (by norm_num) h)
  · have : q ∣ 2 ^ 2 * 5 := hdvd
    rcases hq.dvd_mul.mp this with h | h
    · exact Or.inl (dvd_prime_eq hq (by norm_num) (hq.dvd_of_dvd_pow h))
    · exact Or.inr (dvd_prime_eq hq (by norm_num) h)
  · have : q ∣ 2 * (3 * 7) := hdvd
    rcases hq.dvd_mul.mp this with h | h
    · exact Or.inl (dvd_prime_eq hq (by norm_num) h)
    · rcases hq.dvd_mul.mp h with h2 | h3
      · exact Or.inr (Or.inl (dvd_prime_eq hq (by norm_num) h2))
      · exact Or.inr (Or.inr (dvd_prime_eq hq (by norm_num) h3))
  · have : q ∣ 2 * (5 * 11) := hdvd
    rcases hq.dvd_mul.mp this with h | h
    · exact Or.inl (dvd_prime_eq hq (by norm_num) h)
    · rcases hq.dvd_mul.mp h with h2 | h3
      · exact Or.inr (Or.inl (dvd_prime_eq hq (by norm_num) h2))
      · exact Or.inr (Or.inr (dvd_prime_eq hq (by norm_num) h3))
  · have : q ∣ 2 ^ 2 * (3 * 13) := hdvd
    rcases hq.dvd_mul.mp this with h | h
    · exact Or.inl (dvd_prime_eq hq (by norm_num) (hq.dvd_of_dvd_pow h))
    · rcases hq.dvd_mul.mp h with h2 | h3
      · exact Or.inr (Or.inl (dvd_prime_eq hq (by norm_num) h2))
      · exact Or.inr (Or.inr (dvd_prime_eq hq (by norm_num) h3))
  · have : q ∣ 2 ^ 4 * 17 := hdvd
    rcases hq.dvd_mul.mp this with h | h
    · exact Or.inl (dvd_prime_eq hq (by norm_num) (hq.dvd_of_dvd_pow h))
    · exact Or.inr (dvd_prime_eq hq (by norm_num) h)
  · have : q ∣ 2 * (3 ^ 2 * 19) := hdvd
    rcases hq.dvd_mul.mp this with h | h
    · exact Or.inl (dvd_prime_eq hq (by norm_num) h)
    · rcases hq.dvd_mul.mp h with h2 | h3
      · exact Or.inr (Or.inl (dvd_prime_eq hq (by norm_num) (hq.dvd_of_dvd_pow h2)))
      · exact Or.inr (Or.inr (dvd_prime_eq hq (by norm_num) h3))
  · have : q ∣ 2 * (11 * 23) := hdvd
    rcases hq.dvd_mul.mp this with h | h
    · exact Or.inl (dvd_prime_eq hq (by norm_num) h)
    · rcases hq.dvd_mul.mp h with h2 | h3
      · exact Or.inr (Or.inl (dvd_prime_eq hq (by norm_num) h2))
      · exact Or.inr (Or.inr (dvd_prime_eq hq (by norm_num) h3))
  · have : q ∣ 2 ^ 2 * (7 * 29) := hdvd
    rcases hq.dvd_mul.mp this with h | h
    · exact Or.inl (dvd_prime_eq hq (by norm_num) (hq.dvd_of_dvd_pow h))
    · rcases hq.dvd_mul.mp h with h2 | h3
      · exact Or.inr (Or.inl (dvd_prime_eq hq (by norm_num) h2))
      · exact Or.inr (Or.inr (dvd_prime_eq hq (by norm_num) h3))
  · have : q ∣ 2 * (3 * (5 * 31)) := hdvd
    rcases hq.dvd_mul.mp this with h | h
    · exact Or.inl (dvd_prime_eq hq (by norm_num) h)
    · rcases hq.dvd_mul.mp h with h2 | h3
      · exact Or.inr (Or.inl (dvd_prime_eq hq (by norm_num) h2))
      · rcases hq.dvd_mul.mp h3 with h4 | h5
        · exact Or.inr (Or.inr (Or.inl (dvd_prime_eq hq (by norm_num) h4)))
        · exact Or.inr (Or.inr (Or.inr (dvd_prime_eq hq (by norm_num) h5)))
  · have : q ∣ 2 ^ 2 * (3 ^ 2 * 37) := hdvd
    rcases hq.dvd_mul.mp this with h | h
    · exact Or.inl (dvd_prime_eq hq (by norm_num) (hq.dvd_of_dvd_pow h))
    · rcases hq.dvd_mul.mp h with h2 | h3
      · exact Or.inr (Or.inl (dvd_prime_eq hq (by norm_num) (hq.dvd_of_dvd_pow h2)))
      · exact Or.inr (Or.inr (dvd_prime_eq hq (by norm_num) h3))

private def checkPair (mp : ℕ × ℕ) : Bool :=
  let (m, p) := mp
  let mod := p * p
  let ord := p * (p - 1)
  okPrime p &&
    (powModAux 12 (m % mod) ord mod == 1) &&
    (pfList p).all (fun q => powModAux 12 (m % mod) (ord / q) mod != 1)

private lemma zmod_pow_eq_one_iff {m e k : ℕ} (hk : 1 < k) :
    ((m : ZMod k) ^ e = 1) ↔ m ^ e % k = 1 := by
  have : NeZero k := ⟨by omega⟩
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod k), ZMod.natCast_eq_natCast_iff']
  rw [Nat.mod_eq_of_lt hk]

private lemma checkPair_sound (mp : ℕ × ℕ) (h : checkPair mp = true) :
    let (m, p) := mp
    p.Prime ∧ p ≠ 2 ∧ orderOf (m : ZMod (p ^ 2)) = p * (p - 1) := by
  rcases mp with ⟨m, p⟩
  unfold checkPair at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨hok, hpow1⟩, hpowq⟩
  rcases okPrime_props hok with ⟨hp, hp2, hlt, hcover⟩
  refine ⟨hp, hp2, ?_⟩
  have hmod_gt : 1 < p * p := by
    have := hp.two_le
    nlinarith
  have hsq_eq : p ^ 2 = p * p := sq p
  rw [hsq_eq]
  have hord_pos : 0 < p * (p - 1) := by
    have := hp.two_le
    have : 1 ≤ p - 1 := by omega
    exact Nat.mul_pos (by omega) (by omega)
  have hbase_mod : ∀ e : ℕ, e < 2 ^ 12 → powModAux 12 (m % (p * p)) e (p * p) = m ^ e % (p * p) := by
    intro e he
    rw [powModAux_eq 12 (m % (p * p)) e (p * p) he, Nat.pow_mod,
      Nat.mod_mod_of_dvd _ (dvd_refl _), ← Nat.pow_mod]
  refine orderOf_eq_of_pow_and_pow_div_prime hord_pos ?_ ?_
  · rw [zmod_pow_eq_one_iff hmod_gt, ← hbase_mod (p * (p - 1)) hlt]
    exact hpow1
  · intro q hq hdvd
    have hq_mem : q ∈ pfList p := hcover q hq hdvd
    have hdiv_lt : p * (p - 1) / q < 2 ^ 12 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    rw [ne_eq, zmod_pow_eq_one_iff hmod_gt, ← hbase_mod (p * (p - 1) / q) hdiv_lt]
    exact hpowq q hq_mem

private def isExcB (m : ℕ) : Bool :=
  m % 8 == 3 || m % 8 == 5 || (List.range 18).any (fun k => k * k == m)

private lemma not_isExcB {m : ℕ} (_hle : m ≤ 300) (hnsq : ¬ IsSquare m)
    (h3 : m % 8 ≠ 3) (h5 : m % 8 ≠ 5) : isExcB m = false := by
  unfold isExcB
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨h3, h5⟩, ?_⟩
  by_contra htrue
  have htrue' : ((List.range 18).any fun k => k * k == m) = true := by
    cases hval : (List.range 18).any fun k => k * k == m <;> simp_all
  rw [List.any_eq_true] at htrue'
  rcases htrue' with ⟨k, _, hk⟩
  simp only [beq_iff_eq] at hk
  exact hnsq ⟨k, hk.symm⟩

private def coveredIn (xs : List (ℕ × ℕ)) (m : ℕ) : Bool :=
  isExcB m || xs.any (fun mp => mp.1 == m)

private lemma extract_from_chunk {xs : List (ℕ × ℕ)} {m : ℕ}
    (hvalid : xs.all checkPair = true)
    (hcov : coveredIn xs m = true)
    (hexc : isExcB m = false) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ orderOf (m : ZMod (p ^ 2)) = p * (p - 1) := by
  unfold coveredIn at hcov
  rw [hexc, Bool.false_or, List.any_eq_true] at hcov
  rcases hcov with ⟨⟨m', p⟩, hmem, heq⟩
  simp only [beq_iff_eq] at heq
  subst heq
  rw [List.all_eq_true] at hvalid
  exact ⟨p, checkPair_sound (m', p) (hvalid (m', p) hmem)⟩

private def chunk0 : List (ℕ × ℕ) :=
[
    (2, 3), (6, 11), (7, 11), (8, 5), (10, 7), (12, 5), (14, 3), (15, 13),
    (17, 5), (18, 11), (20, 3), (22, 5), (23, 3), (24, 7), (26, 7), (28, 5),
    (30, 11), (31, 17), (32, 3), (33, 5), (34, 19), (38, 3), (39, 11), (40, 7),
    (41, 3), (42, 5), (44, 17), (46, 11), (47, 3), (48, 5) ]

private lemma chunk0_valid : chunk0.all checkPair = true := by decide
private lemma chunk0_cov : (List.range 50).all (fun k => coveredIn chunk0 (0 + k)) = true := by decide

private def chunk1 : List (ℕ × ℕ) :=
[
    (50, 3), (52, 5), (54, 7), (55, 29), (56, 3), (57, 11), (58, 5), (60, 19),
    (62, 5), (63, 5), (65, 3), (66, 7), (68, 3), (70, 19), (71, 13), (72, 5),
    (73, 5), (74, 3), (76, 13), (78, 5), (79, 11), (80, 17), (82, 7), (84, 11),
    (86, 3), (87, 5), (88, 5), (89, 7), (90, 11), (92, 3), (94, 7), (95, 3),
    (96, 7), (97, 5), (98, 5) ]

private lemma chunk1_valid : chunk1.all checkPair = true := by decide
private lemma chunk1_cov : (List.range 50).all (fun k => coveredIn chunk1 (50 + k)) = true := by decide

private def chunk2 : List (ℕ × ℕ) :=
[
    (102, 5), (103, 5), (104, 3), (105, 11), (106, 11), (108, 5), (110, 3), (111, 13),
    (112, 5), (113, 3), (114, 17), (116, 11), (118, 29), (119, 3), (120, 23), (122, 3),
    (124, 7), (126, 17), (127, 5), (128, 3), (129, 11), (130, 17), (132, 13), (134, 11),
    (135, 19), (136, 7), (137, 3), (138, 5), (140, 3), (142, 5), (143, 7), (145, 7),
    (146, 3), (148, 5) ]

private lemma chunk2_valid : chunk2.all checkPair = true := by decide
private lemma chunk2_cov : (List.range 50).all (fun k => coveredIn chunk2 (100 + k)) = true := by decide

private def chunk3 : List (ℕ × ℕ) :=
[
    (150, 7), (151, 11), (152, 5), (153, 5), (154, 13), (156, 11), (158, 3), (159, 7),
    (160, 11), (161, 37), (162, 5), (164, 3), (166, 19), (167, 3), (168, 23), (170, 37),
    (172, 5), (174, 19), (175, 13), (176, 3), (177, 5), (178, 5), (180, 7), (182, 3),
    (183, 5), (184, 11), (185, 3), (186, 19), (188, 5), (190, 17), (191, 3), (192, 5),
    (193, 11), (194, 3), (198, 5), (199, 7) ]

private lemma chunk3_valid : chunk3.all checkPair = true := by decide
private lemma chunk3_cov : (List.range 50).all (fun k => coveredIn chunk3 (150 + k)) = true := by decide

private def chunk4 : List (ℕ × ℕ) :=
[
    (200, 3), (201, 7), (202, 5), (204, 11), (206, 7), (207, 17), (208, 5), (209, 3),
    (210, 13), (212, 3), (214, 13), (215, 13), (216, 11), (217, 5), (218, 3), (220, 7),
    (222, 5), (223, 5), (224, 19), (226, 11), (228, 5), (230, 3), (231, 17), (232, 13),
    (233, 5), (234, 7), (236, 3), (238, 5), (239, 3), (240, 13), (241, 7), (242, 5),
    (244, 11), (246, 29), (247, 5), (248, 3), (249, 11) ]

private lemma chunk4_valid : chunk4.all checkPair = true := by decide
private lemma chunk4_cov : (List.range 50).all (fun k => coveredIn chunk4 (200 + k)) = true := by decide

private def chunk5 : List (ℕ × ℕ) :=
[
    (250, 7), (252, 5), (254, 3), (255, 7), (257, 3), (258, 5), (260, 11), (262, 5),
    (263, 3), (264, 23), (265, 17), (266, 3), (268, 19), (270, 11), (271, 7), (272, 3),
    (273, 5), (274, 37), (276, 19), (278, 5), (279, 13), (280, 13), (281, 3), (282, 17),
    (284, 3), (286, 17), (287, 5), (288, 5), (290, 3), (292, 5), (294, 11), (295, 17),
    (296, 17), (297, 5), (298, 5) ]

private lemma chunk5_valid : chunk5.all checkPair = true := by decide
private lemma chunk5_cov : (List.range 50).all (fun k => coveredIn chunk5 (250 + k)) = true := by decide

theorem solution_impl : OMA.R_oeis_a251865_R1_H3_R1.H1 := by
  intro m hle hnsq h3 h5
  have hexc := not_isExcB hle hnsq h3 h5
  by_cases h0 : m < 50
  · exact extract_from_chunk chunk0_valid
      (by simpa [Nat.zero_add] using (List.all_eq_true.mp chunk0_cov m (List.mem_range.mpr (by omega)))) hexc
  · by_cases h1 : m < 100
    · have hc := List.all_eq_true.mp chunk1_cov (m - 50) (List.mem_range.mpr (by omega))
      have heq : 50 + (m - 50) = m := by omega
      exact extract_from_chunk chunk1_valid (by simpa [heq] using hc) hexc
    · by_cases h2 : m < 150
      · have hc := List.all_eq_true.mp chunk2_cov (m - 100) (List.mem_range.mpr (by omega))
        have heq : 100 + (m - 100) = m := by omega
        exact extract_from_chunk chunk2_valid (by simpa [heq] using hc) hexc
      · by_cases h3' : m < 200
        · have hc := List.all_eq_true.mp chunk3_cov (m - 150) (List.mem_range.mpr (by omega))
          have heq : 150 + (m - 150) = m := by omega
          exact extract_from_chunk chunk3_valid (by simpa [heq] using hc) hexc
        · by_cases h4 : m < 250
          · have hc := List.all_eq_true.mp chunk4_cov (m - 200) (List.mem_range.mpr (by omega))
            have heq : 200 + (m - 200) = m := by omega
            exact extract_from_chunk chunk4_valid (by simpa [heq] using hc) hexc
          · by_cases h5' : m < 300
            · have hc := List.all_eq_true.mp chunk5_cov (m - 250) (List.mem_range.mpr (by omega))
              have heq : 250 + (m - 250) = m := by omega
              exact extract_from_chunk chunk5_valid (by simpa [heq] using hc) hexc
            · have hm300 : m = 300 := by omega
              subst hm300
              have hw : checkPair (300, 17) = true := by decide
              exact ⟨17, checkPair_sound (300, 17) hw⟩

end A251865H1

theorem OMA.solution : OMA.R_oeis_a251865_R1_H3_R1.H1 := A251865H1.solution_impl
