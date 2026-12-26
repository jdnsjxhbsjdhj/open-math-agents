import OMAReductions.R_mo_374173_R1_H1_R1_H2_R1_H1_R1

open Finset

private def isPrimeCert (p : ℕ) : Bool :=
  p == 3 || p == 7 || p == 11 || p == 13 || p == 17 || p == 19 || p == 23 || p == 29 || p == 31 || p == 37 || p == 41 || p == 43 || p == 53 || p == 59 || p == 61 || p == 67 || p == 71 || p == 73 || p == 83 || p == 89 || p == 97

private lemma isPrimeCert_sound {p : ℕ} (h : isPrimeCert p = true) : p.Prime := by
  have : p ∈ ([3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 61, 67, 71, 73, 83, 89, 97] : List ℕ) := by
    simpa [isPrimeCert, or_assoc] using h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

private def digitWeight (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, m => (if m % p = 0 then 1 else p - m % p) * digitWeight p n (m / p)

private lemma prod_weight_eq_digitWeight (p n k : ℕ) :
    (∏ i ∈ range n, (if k / p ^ i % p = 0 then 1 else p - k / p ^ i % p)) =
      digitWeight p n k := by
  induction n generalizing k with
  | zero => simp [digitWeight]
  | succ n ih =>
    rw [Finset.prod_range_succ', digitWeight, mul_comm]
    simp only [pow_zero, Nat.div_one]
    congr 1
    have hdiv : ∀ i, k / p ^ (i + 1) = (k / p) / p ^ i := fun i => by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    simp_rw [hdiv]
    exact ih (k / p)

private lemma prod_weight_log_eq_digitWeight {p n k : ℕ} (hp : 1 < p) (hk : 0 < k)
    (hlt : k < p ^ n) : (∏ i ∈ range (1 + Nat.log p k),
      (if k / p ^ i % p = 0 then 1 else p - k / p ^ i % p)) = digitWeight p n k := by
  rw [← prod_weight_eq_digitWeight]
  have hle : 1 + Nat.log p k ≤ n := by
    have := Nat.log_lt_of_lt_pow (by omega) hlt
    omega
  refine Finset.prod_subset (Finset.range_mono hle) ?_
  intro i hi hni
  simp only [Finset.mem_range, not_lt] at hi hni
  have hpow : k < p ^ i := by
    have h1 : k < p ^ (1 + Nat.log p k) := by
      rw [add_comm]; exact Nat.lt_pow_succ_log_self hp k
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hni)
  simp [Nat.div_eq_of_lt hpow]

private def noDigit1Aux : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, m => (m % 5 != 1) && noDigit1Aux n (m / 5)

private lemma noDigit1Aux_sound : ∀ n m i, noDigit1Aux n m = true → i < n →
    m / 5 ^ i % 5 ≠ 1
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, m, 0, h, _ => by
    simp only [noDigit1Aux, Bool.and_eq_true, bne_iff_ne] at h
    simpa using h.1
  | n + 1, m, i + 1, h, hi => by
    simp only [noDigit1Aux, Bool.and_eq_true] at h
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact noDigit1Aux_sound n (m / 5) i h.2 (by omega)

private def prefSumMod (p : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | acc, x :: xs => acc :: prefSumMod p ((acc + x) % p) xs

private lemma length_prefSumMod (p acc : ℕ) (xs : List ℕ) :
    (prefSumMod p acc xs).length = xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [prefSumMod, ih]

private lemma getElem_prefSumMod (p : ℕ) (xs : List ℕ) :
    ∀ (acc k : ℕ), acc < p → ∀ (hk : k < xs.length),
      (prefSumMod p acc xs)[k]'(by rw [length_prefSumMod]; exact hk) =
        (acc + (xs.take k).sum) % p := by
  induction xs with
  | nil => intro _ _ _ hk; simp at hk
  | cons x xs ih =>
    intro acc k hacc hk
    cases k with
    | zero =>
      simp [prefSumMod, Nat.mod_eq_of_lt hacc]
    | succ k =>
      simp only [prefSumMod, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
      have hp0 : 0 < p := by omega
      rw [ih ((acc + x) % p) k (Nat.mod_lt _ hp0) (by simpa using hk)]
      rw [Nat.mod_add_mod, add_assoc]

private def colMod (p : ℕ) : ℕ → List ℕ
  | 0 => List.replicate p (1 % p)
  | d + 1 => prefSumMod p 0 (colMod p d)

private lemma length_colMod (p d : ℕ) : (colMod p d).length = p := by
  induction d with
  | zero => simp [colMod]
  | succ d ih => simp [colMod, length_prefSumMod, ih]

private lemma sum_range_choose_succ (k d : ℕ) :
    (∑ i ∈ range k, i.choose d) = k.choose (d + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma getElem_colMod (p : ℕ) (hp : 0 < p) (d : ℕ) :
    ∀ (f : ℕ) (hf : f < p),
      (colMod p d)[f]'(by rw [length_colMod]; exact hf) = f.choose d % p := by
  induction d with
  | zero => intro f hf; simp [colMod]
  | succ d ih =>
    intro f hf
    have hf' : f < (colMod p d).length := by rw [length_colMod]; exact hf
    have h := getElem_prefSumMod p (colMod p d) 0 f hp hf'
    change (prefSumMod p 0 (colMod p d))[f]'(by rw [length_prefSumMod]; exact hf') = _
    rw [h, zero_add]
    have htake : ∀ m, m ≤ p → ((colMod p d).take m).sum % p = (∑ i ∈ range m, i.choose d) % p := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ihm =>
        have hmp : m < (colMod p d).length := by rw [length_colMod]; omega
        rw [List.take_succ_eq_append_getElem hmp, List.sum_append, List.sum_singleton,
            Finset.sum_range_succ, Nat.add_mod, ihm (by omega), ih m (by omega),
            Nat.mod_mod, ← Nat.add_mod]
    rw [htake f (by omega), sum_range_choose_succ]

private def memZeroOr (xs : List ℕ) (v : ℕ) : Bool := v == 0 || xs.contains v

private def checkColSub (p d : ℕ) (xs : List ℕ) : Bool :=
  (colMod p d).all (memZeroOr xs)

private lemma checkColSub_sound {p d : ℕ} {xs : List ℕ} (hp : 0 < p)
    (h : checkColSub p d xs = true) {f : ℕ} (hf : f < p) :
    f.choose d % p = 0 ∨ f.choose d % p ∈ xs := by
  simp only [checkColSub, List.all_eq_true, memZeroOr, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem] at h
  have hmem : (colMod p d)[f]'(by rw [length_colMod]; exact hf) ∈ colMod p d :=
    List.getElem_mem _
  have := h _ hmem
  rwa [getElem_colMod p hp d f hf] at this

private def missProd (p r acc : ℕ) : List (List ℕ) → Bool
  | [] => acc != r
  | s :: rest => s.all (fun v => missProd p r ((acc * v) % p) rest)

private lemma missProd_sound {p r : ℕ} :
    ∀ (sets : List (List ℕ)) (vals : List ℕ) (acc : ℕ),
      acc < p →
      missProd p r acc sets = true →
      ∀ (hlen : vals.length = sets.length),
      (∀ i (hi : i < sets.length), vals[i]'(by omega) ∈ sets[i]) →
      (acc * vals.prod) % p ≠ r
  | [], [], acc, hacc, h, _, _ => by
    simp only [missProd, bne_iff_ne] at h
    simp only [List.prod_nil, mul_one, Nat.mod_eq_of_lt hacc]
    exact h
  | [], _ :: _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _ => by simp at hlen
  | s :: rest, v :: vs, acc, hacc, h, hlen, hmem => by
    simp only [missProd, List.all_eq_true] at h
    have hv : v ∈ s := hmem 0 (by simp)
    have hrest : missProd p r ((acc * v) % p) rest = true := h v hv
    have hvs : ∀ i (hi : i < rest.length), vs[i]'(by simp at hlen; omega) ∈ rest[i] :=
      fun i hi => by
        have hm := hmem (i + 1) (Nat.succ_lt_succ hi)
        simpa [List.getElem_cons_succ] using hm
    have hp0 : 0 < p := by omega
    have ih := missProd_sound rest vs ((acc * v) % p) (Nat.mod_lt _ hp0) hrest (by simpa using hlen) hvs
    rw [List.prod_cons, ← mul_assoc, ← Nat.mod_mul_mod]
    exact ih

private def checkSetsCols (p k : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | m, s :: rest => checkColSub p (m % p) s && checkSetsCols p k (m / p) rest

private lemma checkSetsCols_sound {p k : ℕ} (hp : 0 < p) :
    ∀ (sets : List (List ℕ)) (m : ℕ),
      checkSetsCols p k m sets = true →
      ∀ (j : ℕ) (hj : j < sets.length) (f : ℕ), f < p →
      f.choose (m / p ^ j % p) % p = 0 ∨ f.choose (m / p ^ j % p) % p ∈ sets[j]
  | [], _, _, j, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | s :: rest, m, h, 0, _, f, hf => by
    simp only [checkSetsCols, Bool.and_eq_true] at h
    simpa using checkColSub_sound hp h.1 hf
  | s :: rest, m, h, j + 1, hj, f, hf => by
    simp only [checkSetsCols, Bool.and_eq_true] at h
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact checkSetsCols_sound hp rest (m / p) h.2 j (by simpa using hj) f hf

private lemma list_prod_mod (p : ℕ) (xs : List ℕ) :
    (xs.map (· % p)).prod % p = xs.prod % p := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Nat.mul_mod, Nat.mod_mod, ih, ← Nat.mul_mod]

private lemma finset_prod_eq_ofFn_prod {L : ℕ} (g : ℕ → ℕ) :
    (∏ i ∈ range L, g i) = (List.ofFn (fun i : Fin L => g i.val)).prod := by
  rw [List.prod_ofFn]
  symm
  exact Fin.prod_univ_eq_prod_range g L

private lemma witness_of_cert {k p r : ℕ} {sets : List (List ℕ)}
    (hprime : isPrimeCert p = true) (hpk : p ≤ k) (hr0 : 0 < r) (hrp : r < p)
    (hk0 : 0 < k) (hlt : k < p ^ sets.length)
    (hcols : checkSetsCols p k k sets = true)
    (hmiss : missProd p r 1 sets = true) :
    ∃ p' r' : ℕ, p'.Prime ∧ p' ≤ k ∧ r' < p' ∧
      ∀ f : ℕ → ℕ, (∀ i, f i < p') →
        ¬ Nat.ModEq p' (∏ i ∈ range (1 + Nat.log p' k), (f i).choose (k / p' ^ i % p')) r' := by
  have hp : p.Prime := isPrimeCert_sound hprime
  have hp1 : 1 < p := hp.one_lt
  have hp0 : 0 < p := hp.pos
  refine ⟨p, r, hp, hpk, hrp, fun f hf hmod => ?_⟩
  have hle : 1 + Nat.log p k ≤ sets.length := by
    have := Nat.log_lt_of_lt_pow (by omega) hlt
    omega
  have hprod_eq : (∏ i ∈ range (1 + Nat.log p k), (f i).choose (k / p ^ i % p)) =
      (∏ i ∈ range sets.length, (f i).choose (k / p ^ i % p)) := by
    refine Finset.prod_subset (Finset.range_mono hle) ?_
    intro i hi hni
    simp only [Finset.mem_range, not_lt] at hi hni
    have hpow : k < p ^ i := by
      have h1 : k < p ^ (1 + Nat.log p k) := by
        rw [add_comm]; exact Nat.lt_pow_succ_log_self hp1 k
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hni)
    simp [Nat.div_eq_of_lt hpow]
  have hr_eq : (∏ i ∈ range sets.length, (f i).choose (k / p ^ i % p)) % p = r := by
    rw [← hprod_eq]
    exact Eq.trans hmod (Nat.mod_eq_of_lt hrp)
  set L := sets.length
  set raw := List.ofFn (fun i : Fin L => (f i.val).choose (k / p ^ i.val % p))
  set vals := raw.map (· % p)
  have hvals_mod : vals.prod % p = r := by
    rw [list_prod_mod]
    have hraw : raw.prod = ∏ i ∈ range L, (f i).choose (k / p ^ i % p) := by
      dsimp only [raw]
      exact (finset_prod_eq_ofFn_prod (L := L) (fun i => (f i).choose (k / p ^ i % p))).symm
    rw [hraw]
    exact hr_eq
  have hmem_or : ∀ i (hi : i < L), vals[i]'(by simp [vals, raw]; exact hi) = 0 ∨
      vals[i]'(by simp [vals, raw]; exact hi) ∈ sets[i] := by
    intro i hi
    have hvi : vals[i]'(by simp [vals, raw]; exact hi) = (f i).choose (k / p ^ i % p) % p := by
      simp [vals, raw]
    rw [hvi]
    exact checkSetsCols_sound hp0 sets k hcols i hi (f i) (hf i)
  by_cases hzero : 0 ∈ vals
  · have : vals.prod = 0 := List.prod_eq_zero hzero
    rw [this, Nat.zero_mod] at hvals_mod
    omega
  · have hmem : ∀ i (hi : i < L), vals[i]'(by simp [vals, raw]; exact hi) ∈ sets[i] := by
      intro i hi
      rcases hmem_or i hi with hz | hm
      · exfalso; exact hzero (hz ▸ List.getElem_mem _)
      · exact hm
    have hne := missProd_sound sets vals 1 hp1 hmiss (by simp [vals, raw, L]) hmem
    rw [one_mul] at hne
    exact hne hvals_mod

private def checkWeightFail (kp : ℕ × ℕ) : Bool :=
  isPrimeCert kp.2 && kp.2 ≤ kp.1 && kp.1 < kp.2 ^ 6 && digitWeight kp.2 6 kp.1 + 2 ≤ kp.2

private def exList : List ℕ := [5, 7, 9, 11, 13, 17, 25, 29, 59, 61, 71, 191, 193]

private def noDigit1List : List ℕ := [
  10, 12, 14, 15, 18, 19, 20, 22, 23, 24, 50, 52, 53,
  54, 60, 62, 63, 64, 65, 67, 68, 69, 70, 72, 73, 74,
  75, 77, 78, 79, 85, 87, 88, 89, 90, 92, 93, 94, 95,
  97, 98, 99, 100, 102, 103, 104, 110, 112, 113, 114, 115, 117,
  118, 119, 120, 122, 123, 124, 250, 252, 253, 254, 260, 262, 263,
  264, 265, 267, 268, 269, 270, 272, 273, 274, 300, 302, 303, 304
]

private def weightFailList : List (ℕ × ℕ) := [
  (6, 3), (8, 3), (21, 7), (26, 3), (27, 7), (28, 7), (32, 11), (33, 11),
  (34, 7), (35, 7), (38, 13), (39, 13), (40, 7), (41, 7), (42, 7), (43, 11),
  (44, 7), (45, 7), (46, 7), (47, 7), (48, 7), (51, 13), (55, 11), (56, 3),
  (57, 19), (58, 29), (66, 11), (76, 11), (80, 3), (82, 41), (84, 17), (86, 11),
  (91, 13), (96, 11), (101, 17), (106, 11), (107, 11), (108, 11), (109, 11), (111, 37),
  (116, 11), (128, 13), (129, 13), (130, 13), (132, 19), (133, 19), (134, 67), (135, 17),
  (136, 17), (137, 23), (138, 23), (140, 7), (141, 13), (142, 13), (143, 13), (144, 29),
  (145, 29), (146, 7), (147, 7), (148, 37), (151, 13), (152, 13), (153, 7), (154, 13),
  (155, 13), (156, 13), (158, 13), (159, 13), (160, 13), (161, 13), (162, 3), (163, 13),
  (164, 3), (165, 13), (166, 13), (167, 13), (168, 3), (169, 17), (170, 3), (171, 19),
  (172, 43), (173, 29), (174, 29), (176, 59), (177, 59), (178, 89), (180, 3), (182, 3),
  (183, 23), (184, 23), (185, 17), (186, 3), (187, 17), (188, 3), (189, 7), (190, 19),
  (194, 97), (195, 7), (196, 7), (200, 67), (201, 67), (202, 7), (203, 17), (204, 17),
  (205, 41), (206, 23), (207, 23), (208, 19), (209, 19), (211, 53), (212, 53), (213, 71),
  (214, 43), (215, 43), (216, 3), (217, 31), (218, 3), (219, 17), (220, 17), (221, 17),
  (222, 3), (224, 3), (226, 19), (227, 19), (228, 19), (229, 23), (230, 23), (231, 29),
  (232, 29), (234, 3), (235, 17), (236, 3), (237, 17), (238, 7), (240, 3), (242, 3),
  (243, 61), (244, 7), (245, 7), (246, 19), (247, 19), (248, 31), (249, 83), (251, 7),
  (255, 17), (257, 43), (258, 37), (259, 37), (261, 29), (266, 17), (271, 17), (275, 17),
  (276, 17), (277, 17), (278, 17), (279, 17), (280, 7), (281, 17), (282, 17), (283, 17),
  (284, 17), (285, 17), (286, 7), (287, 7), (288, 17), (289, 29), (290, 29), (291, 73),
  (292, 7), (293, 7), (294, 7), (295, 37), (296, 7), (297, 7), (298, 7), (299, 7),
  (301, 19), (305, 61)
]

private lemma noDigit1List_ok : noDigit1List.all (fun k => k < 5 ^ 4 && noDigit1Aux 4 k) = true := by
  decide

private lemma weightFailList_ok : weightFailList.all checkWeightFail = true := by
  decide

private def surv_16_sets : List (List ℕ) := [[1, 3, 6], [1, 3, 6]]
private lemma surv_16_ok :
    (isPrimeCert 7 && 7 ≤ 16 && 0 < 5 && 5 < 7 && 0 < 16 && 16 < 7 ^ 2 &&
     checkSetsCols 7 16 16 surv_16_sets && missProd 7 5 1 surv_16_sets) = true := by decide

private def surv_30_sets : List (List ℕ) := [[1, 3, 6], [1, 5]]
private lemma surv_30_ok :
    (isPrimeCert 7 && 7 ≤ 30 && 0 < 4 && 4 < 7 && 0 < 30 && 30 < 7 ^ 2 &&
     checkSetsCols 7 30 30 surv_30_sets && missProd 7 4 1 surv_30_sets) = true := by decide

private def surv_31_sets : List (List ℕ) := [[1, 10], [1, 3, 4, 6, 10]]
private lemma surv_31_ok :
    (isPrimeCert 11 && 11 ≤ 31 && 0 < 2 && 2 < 11 && 0 < 31 && 31 < 11 ^ 2 &&
     checkSetsCols 11 31 31 surv_31_sets && missProd 11 2 1 surv_31_sets) = true := by decide

private def surv_36_sets : List (List ℕ) := [[1, 11], [1, 2, 3, 6, 8, 10]]
private lemma surv_36_ok :
    (isPrimeCert 13 && 13 ≤ 36 && 0 < 4 && 4 < 13 && 0 < 36 && 36 < 13 ^ 2 &&
     checkSetsCols 13 36 36 surv_36_sets && missProd 13 4 1 surv_36_sets) = true := by decide

private def surv_37_sets : List (List ℕ) := [[1, 3, 6], [1, 6]]
private lemma surv_37_ok :
    (isPrimeCert 7 && 7 ≤ 37 && 0 < 2 && 2 < 7 && 0 < 37 && 37 < 7 ^ 2 &&
     checkSetsCols 7 37 37 surv_37_sets && missProd 7 2 1 surv_37_sets) = true := by decide

private def surv_49_sets : List (List ℕ) := [[1, 16], [1, 2, 3, 4, 6, 10, 11, 15]]
private lemma surv_49_ok :
    (isPrimeCert 17 && 17 ≤ 49 && 0 < 5 && 5 < 17 && 0 < 49 && 49 < 17 ^ 2 &&
     checkSetsCols 17 49 49 surv_49_sets && missProd 17 5 1 surv_49_sets) = true := by decide

private def surv_81_sets : List (List ℕ) := [[1, 3, 14, 16], [1, 2, 5, 6, 7, 15]]
private lemma surv_81_ok :
    (isPrimeCert 17 && 17 ≤ 81 && 0 < 8 && 8 < 17 && 0 < 81 && 81 < 17 ^ 2 &&
     checkSetsCols 17 81 81 surv_81_sets && missProd 17 8 1 surv_81_sets) = true := by decide

private def surv_83_sets : List (List ℕ) := [[1, 6, 7], [1, 3, 8, 10]]
private lemma surv_83_ok :
    (isPrimeCert 11 && 11 ≤ 83 && 0 < 2 && 2 < 11 && 0 < 83 && 83 < 11 ^ 2 &&
     checkSetsCols 11 83 83 surv_83_sets && missProd 11 2 1 surv_83_sets) = true := by decide

private def surv_105_sets : List (List ℕ) := [[1, 6, 7], [1, 10]]
private lemma surv_105_ok :
    (isPrimeCert 11 && 11 ≤ 105 && 0 < 2 && 2 < 11 && 0 < 105 && 105 < 11 ^ 2 &&
     checkSetsCols 11 105 105 surv_105_sets && missProd 11 2 1 surv_105_sets) = true := by decide

private def surv_121_sets : List (List ℕ) := [[1, 29], [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30]]
private lemma surv_121_ok :
    (isPrimeCert 31 && 31 ≤ 121 && 0 < 5 && 5 < 31 && 0 < 121 && 121 < 31 ^ 2 &&
     checkSetsCols 31 121 121 surv_121_sets && missProd 31 5 1 surv_121_sets) = true := by decide

private def surv_125_sets : List (List ℕ) := [[1, 6, 9], [1, 3, 10, 12]]
private lemma surv_125_ok :
    (isPrimeCert 13 && 13 ≤ 125 && 0 < 2 && 2 < 13 && 0 < 125 && 125 < 13 ^ 2 &&
     checkSetsCols 13 125 125 surv_125_sets && missProd 13 2 1 surv_125_sets) = true := by decide

private def surv_126_sets : List (List ℕ) := [[1], [1, 5], [1, 3, 6]]
private lemma surv_126_ok :
    (isPrimeCert 7 && 7 ≤ 126 && 0 < 4 && 4 < 7 && 0 < 126 && 126 < 7 ^ 3 &&
     checkSetsCols 7 126 126 surv_126_sets && missProd 7 4 1 surv_126_sets) = true := by decide

private def surv_127_sets : List (List ℕ) := [[1, 11], [1, 3, 10, 12]]
private lemma surv_127_ok :
    (isPrimeCert 13 && 13 ≤ 127 && 0 < 4 && 4 < 13 && 0 < 127 && 127 < 13 ^ 2 &&
     checkSetsCols 13 127 127 surv_127_sets && missProd 13 4 1 surv_127_sets) = true := by decide

private def surv_131_sets : List (List ℕ) := [[1, 18], [1, 6, 7, 8, 9, 12]]
private lemma surv_131_ok :
    (isPrimeCert 19 && 19 ≤ 131 && 0 < 2 && 2 < 19 && 0 < 131 && 131 < 19 ^ 2 &&
     checkSetsCols 19 131 131 surv_131_sets && missProd 19 2 1 surv_131_sets) = true := by decide

private def surv_139_sets : List (List ℕ) := [[1], [1, 6], [1, 3, 6]]
private lemma surv_139_ok :
    (isPrimeCert 7 && 7 ≤ 139 && 0 < 2 && 2 < 7 && 0 < 139 && 139 < 7 ^ 3 &&
     checkSetsCols 7 139 139 surv_139_sets && missProd 7 2 1 surv_139_sets) = true := by decide

private def surv_149_sets : List (List ℕ) := [[1, 2, 6, 7], [1, 12]]
private lemma surv_149_ok :
    (isPrimeCert 13 && 13 ≤ 149 && 0 < 3 && 3 < 13 && 0 < 149 && 149 < 13 ^ 2 &&
     checkSetsCols 13 149 149 surv_149_sets && missProd 13 3 1 surv_149_sets) = true := by decide

private def surv_150_sets : List (List ℕ) := [[1, 3, 5, 8, 10, 12], [1, 12]]
private lemma surv_150_ok :
    (isPrimeCert 13 && 13 ≤ 150 && 0 < 2 && 2 < 13 && 0 < 150 && 150 < 13 ^ 2 &&
     checkSetsCols 13 150 150 surv_150_sets && missProd 13 2 1 surv_150_sets) = true := by decide

private def surv_157_sets : List (List ℕ) := [[1, 15, 21, 35], [1, 2, 3, 4, 5, 6, 8, 10, 14, 15, 17, 18, 20, 21, 23, 24, 26, 27, 31, 33, 35, 36, 37, 38, 39, 40]]
private lemma surv_157_ok :
    (isPrimeCert 41 && 41 ≤ 157 && 0 < 16 && 16 < 41 && 0 < 157 && 157 < 41 ^ 2 &&
     checkSetsCols 41 157 157 surv_157_sets && missProd 41 16 1 surv_157_sets) = true := by decide

private def surv_175_sets : List (List ℕ) := [[1, 5, 13, 15], [1, 5, 8, 9, 10, 13, 14, 15, 18, 22]]
private lemma surv_175_ok :
    (isPrimeCert 23 && 23 ≤ 175 && 0 < 7 && 7 < 23 && 0 < 175 && 175 < 23 ^ 2 &&
     checkSetsCols 23 175 175 surv_175_sets && missProd 23 7 1 surv_175_sets) = true := by decide

private def surv_179_sets : List (List ℕ) := [[1, 6, 19], [1, 5, 8, 9, 10, 13, 14, 15, 18, 22]]
private lemma surv_179_ok :
    (isPrimeCert 23 && 23 ≤ 179 && 0 < 11 && 11 < 23 && 0 < 179 && 179 < 23 ^ 2 &&
     checkSetsCols 23 179 179 surv_179_sets && missProd 23 11 1 surv_179_sets) = true := by decide

private def surv_181_sets : List (List ℕ) := [[1, 21], [1, 5, 8, 9, 10, 13, 14, 15, 18, 22]]
private lemma surv_181_ok :
    (isPrimeCert 23 && 23 ≤ 181 && 0 < 4 && 4 < 23 && 0 < 181 && 181 < 23 ^ 2 &&
     checkSetsCols 23 181 181 surv_181_sets && missProd 23 4 1 surv_181_sets) = true := by decide

private def surv_192_sets : List (List ℕ) := [[1, 4, 9, 12, 13, 18, 22], [1, 4, 9, 12, 13, 18, 22]]
private lemma surv_192_ok :
    (isPrimeCert 23 && 23 ≤ 192 && 0 < 7 && 7 < 23 && 0 < 192 && 192 < 23 ^ 2 &&
     checkSetsCols 23 192 192 surv_192_sets && missProd 23 7 1 surv_192_sets) = true := by decide

private def surv_197_sets : List (List ℕ) := [[1, 2, 6, 7, 8, 11, 12, 13, 17, 18], [1, 9, 11, 13]]
private lemma surv_197_ok :
    (isPrimeCert 19 && 19 ≤ 197 && 0 < 5 && 5 < 19 && 0 < 197 && 197 < 19 ^ 2 &&
     checkSetsCols 19 197 197 surv_197_sets && missProd 19 5 1 surv_197_sets) = true := by decide

private def surv_198_sets : List (List ℕ) := [[1, 3, 6], [1], [1, 5]]
private lemma surv_198_ok :
    (isPrimeCert 7 && 7 ≤ 198 && 0 < 4 && 4 < 7 && 0 < 198 && 198 < 7 ^ 3 &&
     checkSetsCols 7 198 198 surv_198_sets && missProd 7 4 1 surv_198_sets) = true := by decide

private def surv_199_sets : List (List ℕ) := [[1, 6, 13], [1, 5, 7, 10, 12, 16]]
private lemma surv_199_ok :
    (isPrimeCert 17 && 17 ≤ 199 && 0 < 2 && 2 < 17 && 0 < 199 && 199 < 17 ^ 2 &&
     checkSetsCols 17 199 199 surv_199_sets && missProd 17 2 1 surv_199_sets) = true := by decide

private def surv_210_sets : List (List ℕ) := [[1], [1, 3, 6], [1, 5]]
private lemma surv_210_ok :
    (isPrimeCert 7 && 7 ≤ 210 && 0 < 4 && 4 < 7 && 0 < 210 && 210 < 7 ^ 3 &&
     checkSetsCols 7 210 210 surv_210_sets && missProd 7 4 1 surv_210_sets) = true := by decide

private def surv_223_sets : List (List ℕ) := [[1, 6, 15], [1, 2, 3, 7, 12, 16, 17, 18]]
private lemma surv_223_ok :
    (isPrimeCert 19 && 19 ≤ 223 && 0 < 5 && 5 < 19 && 0 < 223 && 223 < 19 ^ 2 &&
     checkSetsCols 19 223 223 surv_223_sets && missProd 19 5 1 surv_223_sets) = true := by decide

private def surv_225_sets : List (List ℕ) := [[1, 2, 5, 6, 7, 15], [1, 3, 14, 16]]
private lemma surv_225_ok :
    (isPrimeCert 17 && 17 ≤ 225 && 0 < 8 && 8 < 17 && 0 < 225 && 225 < 17 ^ 2 &&
     checkSetsCols 17 225 225 surv_225_sets && missProd 17 8 1 surv_225_sets) = true := by decide

private def surv_233_sets : List (List ℕ) := [[1, 6, 13], [1, 3, 14, 16]]
private lemma surv_233_ok :
    (isPrimeCert 17 && 17 ≤ 233 && 0 < 2 && 2 < 17 && 0 < 233 && 233 < 17 ^ 2 &&
     checkSetsCols 17 233 233 surv_233_sets && missProd 17 2 1 surv_233_sets) = true := by decide

private def surv_239_sets : List (List ℕ) := [[1, 2, 3, 7, 12, 16, 17, 18], [1, 13, 15, 18]]
private lemma surv_239_ok :
    (isPrimeCert 19 && 19 ≤ 239 && 0 < 5 && 5 < 19 && 0 < 239 && 239 < 19 ^ 2 &&
     checkSetsCols 19 239 239 surv_239_sets && missProd 19 5 1 surv_239_sets) = true := by decide

private def surv_241_sets : List (List ℕ) := [[1, 5, 9, 10, 14, 18], [1, 13, 15, 18]]
private lemma surv_241_ok :
    (isPrimeCert 19 && 19 ≤ 241 && 0 < 7 && 7 < 19 && 0 < 241 && 241 < 19 ^ 2 &&
     checkSetsCols 19 241 241 surv_241_sets && missProd 19 7 1 surv_241_sets) = true := by decide

private def surv_256_sets : List (List ℕ) := [[1, 6, 25], [1, 2, 8, 9, 11, 16, 20, 23, 26]]
private lemma surv_256_ok :
    (isPrimeCert 29 && 29 ≤ 256 && 0 < 3 && 3 < 29 && 0 < 256 && 256 < 29 ^ 2 &&
     checkSetsCols 29 256 256 surv_256_sets && missProd 29 3 1 surv_256_sets) = true := by decide

private def survKeys : List ℕ := [
  16, 30, 31, 36, 37, 49, 81, 83, 105, 121, 125, 126, 127, 131, 139, 149,
  150, 157, 175, 179, 181, 192, 197, 198, 199, 210, 223, 225, 233, 239, 241, 256
]

private def isCovered (k : ℕ) : Bool :=
  exList.contains k || noDigit1List.contains k ||
  weightFailList.any (fun kp => kp.1 == k) || survKeys.contains k

private lemma cov_1 : (List.range' 5 60).all isCovered = true := by decide
private lemma cov_2 : (List.range' 65 60).all isCovered = true := by decide
private lemma cov_3 : (List.range' 125 60).all isCovered = true := by decide
private lemma cov_4 : (List.range' 185 60).all isCovered = true := by decide
private lemma cov_5 : (List.range' 245 61).all isCovered = true := by decide

private lemma all_covered {k : ℕ} (hlo : 5 ≤ k) (hhi : k ≤ 305) : isCovered k = true := by
  by_cases h1 : k < 65
  · exact List.all_eq_true.mp cov_1 k (List.mem_range'.mpr ⟨k - 5, by omega, by omega⟩)
  · by_cases h2 : k < 125
    · exact List.all_eq_true.mp cov_2 k (List.mem_range'.mpr ⟨k - 65, by omega, by omega⟩)
    · by_cases h3 : k < 185
      · exact List.all_eq_true.mp cov_3 k (List.mem_range'.mpr ⟨k - 125, by omega, by omega⟩)
      · by_cases h4 : k < 245
        · exact List.all_eq_true.mp cov_4 k (List.mem_range'.mpr ⟨k - 185, by omega, by omega⟩)
        · exact List.all_eq_true.mp cov_5 k (List.mem_range'.mpr ⟨k - 245, by omega, by omega⟩)

theorem OMA.solution : OMA.R_mo_374173_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro k hlo hhi hex1 hex2 hwt hd1
  have hcov := all_covered hlo hhi
  simp only [isCovered, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq] at hcov
  rcases hcov with ((hinex | hnod1) | ⟨⟨k', p⟩, hmem_w, hk_eq⟩) | hsurv
  · exfalso
    simp only [exList, List.mem_cons, List.not_mem_nil, or_false] at hinex
    rcases hinex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hex1 (by decide) | exact hex2 (by decide)
  · exfalso
    have hok := List.all_eq_true.mp noDigit1List_ok k hnod1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hd1 with ⟨i, hi, hdi⟩
    have hle : 1 + Nat.log 5 k ≤ 4 := by
      have := Nat.log_lt_of_lt_pow (by omega : k ≠ 0) hok.1
      omega
    have hi4 : i < 4 := lt_of_lt_of_le (Finset.mem_range.mp hi) hle
    exact noDigit1Aux_sound 4 k i hok.2 hi4 hdi
  · exfalso
    dsimp only at hk_eq; subst hk_eq
    have hok := List.all_eq_true.mp weightFailList_ok (k', p) hmem_w
    simp only [checkWeightFail, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hpr, hpk⟩, hlt⟩, hle⟩
    have hp : p.Prime := isPrimeCert_sound hpr
    have hgt := hwt p hp hpk
    rw [prod_weight_log_eq_digitWeight hp.one_lt (by omega) hlt] at hgt
    omega
  · simp only [survKeys, List.mem_cons, List.not_mem_nil, or_false] at hsurv
    rcases hsurv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := surv_16_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_16_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_30_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_30_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_31_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_31_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_36_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_36_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_37_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_37_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_49_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_49_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_81_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_81_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_83_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_83_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_105_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_105_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_121_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_121_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_125_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_125_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_126_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_126_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_127_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_127_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_131_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_131_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_139_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_139_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_149_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_149_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_150_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_150_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_157_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_157_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_175_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_175_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_179_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_179_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_181_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_181_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_192_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_192_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_197_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_197_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_198_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_198_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_199_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_199_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_210_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_210_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_223_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_223_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_225_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_225_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_233_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_233_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_239_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_239_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_241_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_241_sets) h1 h2 h3 h4 h5 h6 h7 h8
    · have h := surv_256_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact witness_of_cert (sets := surv_256_sets) h1 h2 h3 h4 h5 h6 h7 h8
