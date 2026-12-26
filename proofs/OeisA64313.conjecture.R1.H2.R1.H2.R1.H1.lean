import OMAReductions.R_OeisA64313_conjecture_R1_H2_R1_H2_R1

-- Step OeisA64313.conjecture.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA64313.conjecture.R1.H2.R1.H2.R1

private lemma bound_real (n k kmax : ℕ)
    (hpi : 12 * Real.pi * (k : ℝ) + Real.pi ^ 2 ≤ 3 * (n : ℝ) ^ 2)
    (hkmax : 3 * n ^ 2 * 1000000 ^ 2 < 12 * 3141592 * 1000000 * (kmax + 1) + 3141592 ^ 2)
    (hineq : 1000 * n ^ 2 * (12 * 3141593 * 1000000 * kmax + 3141593 ^ 2) + 2172 * 3141593 * 1000000 ≤
      3000 * n ^ 4 * 1000000 ^ 2) :
    1000 * (n : ℝ) ^ 2 * (12 * Real.pi * (k : ℝ) + Real.pi ^ 2) + 2172 * Real.pi ≤
      3000 * (n : ℝ) ^ 4 := by
  have hlo : (3141592 : ℝ) / 1000000 < Real.pi := by
    have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hhi : Real.pi < (3141593 : ℝ) / 1000000 := by
    have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hlo_sq : ((3141592 : ℝ) / 1000000) ^ 2 ≤ Real.pi ^ 2 := by nlinarith
  have hhi_sq : Real.pi ^ 2 ≤ ((3141593 : ℝ) / 1000000) ^ 2 := by nlinarith
  have hk_le : k ≤ kmax := by
    by_contra hkgt
    have hk1 : kmax + 1 ≤ k := Nat.lt_of_not_ge hkgt
    have hk1r : ((kmax + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hlt_r : (3 * (n : ℝ) ^ 2 * (1000000 : ℝ) ^ 2) <
        12 * (3141592 : ℝ) * (1000000 : ℝ) * ((kmax + 1 : ℕ) : ℝ) + (3141592 : ℝ) ^ 2 := by
      exact_mod_cast hkmax
    have hlt : 3 * (n : ℝ) ^ 2 < 12 * ((3141592 : ℝ) / 1000000) * ((kmax + 1 : ℕ) : ℝ) + ((3141592 : ℝ) / 1000000) ^ 2 := by
      linarith
    nlinarith
  have hk_r : (k : ℝ) ≤ (kmax : ℝ) := by exact_mod_cast hk_le
  have hineq_r : 1000 * (n : ℝ) ^ 2 * (12 * (3141593 : ℝ) * (1000000 : ℝ) * (kmax : ℝ) + (3141593 : ℝ) ^ 2) +
      2172 * (3141593 : ℝ) * (1000000 : ℝ) ≤ 3000 * (n : ℝ) ^ 4 * (1000000 : ℝ) ^ 2 := by
    exact_mod_cast hineq
  have hterm : 12 * Real.pi * (k : ℝ) + Real.pi ^ 2 ≤
      12 * ((3141593 : ℝ) / 1000000) * (kmax : ℝ) + ((3141593 : ℝ) / 1000000) ^ 2 := by
    nlinarith
  have hn2 : (0 : ℝ) ≤ 1000 * (n : ℝ) ^ 2 := by positivity
  nlinarith

private def checkN (n : ℕ) : Bool :=
  let kmax := (3 * n ^ 2 * 1000000 ^ 2 - 3141592 ^ 2) / (12 * 3141592 * 1000000)
  decide (3 * n ^ 2 * 1000000 ^ 2 < 12 * 3141592 * 1000000 * (kmax + 1) + 3141592 ^ 2) &&
  decide (1000 * n ^ 2 * (12 * 3141593 * 1000000 * kmax + 3141593 ^ 2) + 2172 * 3141593 * 1000000 ≤
    3000 * n ^ 4 * 1000000 ^ 2)

private lemma checkN_sound (n k : ℕ) (hok : checkN n = true)
    (hpi : 12 * Real.pi * (k : ℝ) + Real.pi ^ 2 ≤ 3 * (n : ℝ) ^ 2) :
    1000 * (n : ℝ) ^ 2 * (12 * Real.pi * (k : ℝ) + Real.pi ^ 2) + 2172 * Real.pi ≤
      3000 * (n : ℝ) ^ 4 := by
  unfold checkN at hok
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hok
  exact bound_real n k _ hpi hok.1 hok.2

private lemma check_chunk_5_34 : ∀ i : Fin 30, checkN (5 + i.1) = true := by
  decide

private lemma check_chunk_35_64 : ∀ i : Fin 30, checkN (35 + i.1) = true := by
  decide

private lemma check_chunk_65_94 : ∀ i : Fin 30, checkN (65 + i.1) = true := by
  decide

private lemma check_chunk_95_124 : ∀ i : Fin 30, checkN (95 + i.1) = true := by
  decide

private lemma check_chunk_125_154 : ∀ i : Fin 30, checkN (125 + i.1) = true := by
  decide

private lemma check_chunk_155_184 : ∀ i : Fin 30, checkN (155 + i.1) = true := by
  decide

private lemma check_chunk_185_214 : ∀ i : Fin 30, checkN (185 + i.1) = true := by
  decide

private lemma check_chunk_215_244 : ∀ i : Fin 30, checkN (215 + i.1) = true := by
  decide

private lemma check_chunk_245_274 : ∀ i : Fin 30, checkN (245 + i.1) = true := by
  decide

private lemma check_chunk_275_300 : ∀ i : Fin 26, checkN (275 + i.1) = true := by
  decide

private lemma check_at {a b n : ℕ} (ha : a ≤ n) (hb : n < a + b)
    (h : ∀ i : Fin b, checkN (a + i.1) = true) : checkN n = true := by
  have h1 := h ⟨n - a, by omega⟩
  rw [show n = a + (n - a) by omega]
  exact h1

private lemma checkN_all (n : ℕ) (hle : n ≤ 300) (h5 : 5 ≤ n) : checkN n = true := by
  by_cases hn35 : n < 35
  · exact check_at h5 hn35 check_chunk_5_34
  by_cases hn65 : n < 65
  · exact check_at (by omega) hn65 check_chunk_35_64
  by_cases hn95 : n < 95
  · exact check_at (by omega) hn95 check_chunk_65_94
  by_cases hn125 : n < 125
  · exact check_at (by omega) hn125 check_chunk_95_124
  by_cases hn155 : n < 155
  · exact check_at (by omega) hn155 check_chunk_125_154
  by_cases hn185 : n < 185
  · exact check_at (by omega) hn185 check_chunk_155_184
  by_cases hn215 : n < 215
  · exact check_at (by omega) hn215 check_chunk_185_214
  by_cases hn245 : n < 245
  · exact check_at (by omega) hn245 check_chunk_215_244
  by_cases hn275 : n < 275
  · exact check_at (by omega) hn275 check_chunk_245_274
  exact check_at (by omega) (by omega) check_chunk_275_300

theorem OMA.solution : OMA.R_OeisA64313_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro n k hle h5 hpi
  exact checkN_sound n k (checkN_all n hle h5) hpi
