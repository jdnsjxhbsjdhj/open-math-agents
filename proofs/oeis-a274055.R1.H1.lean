import OMAReductions.R_oeis_a274055_R1

private def pre : List ℕ := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
  15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
  30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 3, 43,
  44, 5, 45, 6, 7, 46, 48, 10, 8, 48, 52, 12, 49, 14, 54,
  11, 53, 57, 16, 13, 17, 15, 56, 20, 20, 92, 48, 24, 32, 88,
  3, 32, 132, 5, 88, 3, 5, 220, 5, 88, 3, 5, 308, 5, 88,
  5, 8, 396, 3, 8, 704, 5, 396, 3, 5
]

private def b (i : ℕ) : ℕ :=
  if i < 100 then pre.getD i 0
  else if i < 395 then
    let k := i / 5
    match i % 5 with
    | 0 => 704 + 396 * (k - 19)
    | 1 => 5
    | 2 => 396
    | 3 => 3
    | _ => 5
  else if i < 405 then
    match i with
    | 395 => 24464
    | 396 => 5
    | 397 => 396
    | 398 => 5
    | 399 => 8
    | 400 => 24860
    | 401 => 3
    | 402 => 8
    | 403 => 49324
    | _ => 5
  else if i < 24860 then
    let k := i / 5
    match i % 5 with
    | 0 => 24860
    | 1 => 3
    | 2 => 5
    | 3 => 74184 + 24860 * (k - 81)
    | _ => 5
  else
    match i with
    | 24860 => 24860
    | 24861 => 4
    | 24862 => 121639586
    | 24863 => 5
    | _ => 5

private theorem b_zero : b 0 = 0 := by decide

private theorem b_init_check :
    ∀ i ∈ List.range 43, b i = i := by
  decide

private theorem mem_range'_of_le_lt {i s n : ℕ} (h1 : s ≤ i) (h2 : i < s + n) :
    i ∈ List.range' s n := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases h : i = s
    · subst h; simp [List.range']
    · simp [List.range', ih (s := s + 1) (by omega) (by omega)]

private theorem b_pos_pre :
    ∀ i ∈ List.range 100, i = 0 ∨ 1 ≤ b i := by
  have h1 : ∀ i ∈ List.range 25, i = 0 ∨ 1 ≤ b i := by decide
  have h2 : ∀ i ∈ List.range' 25 25, i = 0 ∨ 1 ≤ b i := by decide
  have h3 : ∀ i ∈ List.range' 50 25, i = 0 ∨ 1 ≤ b i := by decide
  have h4 : ∀ i ∈ List.range' 75 25, i = 0 ∨ 1 ≤ b i := by decide
  intro i hi
  have hlt : i < 100 := List.mem_range.mp hi
  by_cases c1 : i < 25
  · exact h1 i (List.mem_range.mpr c1)
  by_cases c2 : i < 50
  · exact h2 i (mem_range'_of_le_lt (by omega) (by omega))
  by_cases c3 : i < 75
  · exact h3 i (mem_range'_of_le_lt (by omega) (by omega))
  · exact h4 i (mem_range'_of_le_lt (by omega) (by omega))

private theorem b_rec_pre :
    ∀ i ∈ List.range 100, i ≤ 42 ∨ b i = b (i - b (i - 1)) + b (i - b (i - 2)) := by
  have h1 : ∀ i ∈ List.range' 43 15, b i = b (i - b (i - 1)) + b (i - b (i - 2)) := by decide
  have h2 : ∀ i ∈ List.range' 58 15, b i = b (i - b (i - 1)) + b (i - b (i - 2)) := by decide
  have h3 : ∀ i ∈ List.range' 73 15, b i = b (i - b (i - 1)) + b (i - b (i - 2)) := by decide
  have h4 : ∀ i ∈ List.range' 88 12, b i = b (i - b (i - 1)) + b (i - b (i - 2)) := by decide
  intro i hi
  have hlt : i < 100 := List.mem_range.mp hi
  by_cases c0 : i ≤ 42
  · exact Or.inl c0
  right
  by_cases c1 : i < 58
  · exact h1 i (mem_range'_of_le_lt (by omega) (by omega))
  by_cases c2 : i < 73
  · exact h2 i (mem_range'_of_le_lt (by omega) (by omega))
  by_cases c3 : i < 88
  · exact h3 i (mem_range'_of_le_lt (by omega) (by omega))
  · exact h4 i (mem_range'_of_le_lt (by omega) (by omega))

private theorem b_eq_mid_0 (k : ℕ) (h1 : 19 ≤ k) (h2 : k ≤ 79) : b (5 * k) = 704 + 396 * (k - 19) := by
  by_cases h19 : k = 19
  · subst h19; decide
  by_cases h79 : k = 79
  · subst h79; decide
  have : ¬ 5 * k < 100 := by omega
  have : 5 * k < 395 := by omega
  simp [b, *]

private theorem b_eq_mid_1 (k : ℕ) (h1 : 19 ≤ k) (h2 : k ≤ 79) : b (5 * k + 1) = 5 := by
  by_cases h19 : k = 19
  · subst h19; decide
  by_cases h79 : k = 79
  · subst h79; decide
  have : ¬ 5 * k + 1 < 100 := by omega
  have : 5 * k + 1 < 395 := by omega
  simp [b, *]

private theorem b_eq_mid_2 (k : ℕ) (h1 : 19 ≤ k) (h2 : k ≤ 79) : b (5 * k + 2) = 396 := by
  by_cases h19 : k = 19
  · subst h19; decide
  by_cases h79 : k = 79
  · subst h79; decide
  have : ¬ 5 * k + 2 < 100 := by omega
  have : 5 * k + 2 < 395 := by omega
  simp [b, *]

private theorem b_eq_mid_3 (k : ℕ) (h1 : 19 ≤ k) (h2 : k ≤ 78) : b (5 * k + 3) = 3 := by
  by_cases h19 : k = 19
  · subst h19; decide
  have : ¬ 5 * k + 3 < 100 := by omega
  have : 5 * k + 3 < 395 := by omega
  simp [b, *]

private theorem b_eq_mid_4 (k : ℕ) (h1 : 19 ≤ k) (h2 : k ≤ 78) : b (5 * k + 4) = 5 := by
  by_cases h19 : k = 19
  · subst h19; decide
  have : ¬ 5 * k + 4 < 100 := by omega
  have : 5 * k + 4 < 395 := by omega
  simp [b, *]

private theorem b_eq_tail_0 (k : ℕ) (h1 : 80 ≤ k) (h2 : k ≤ 4972) : b (5 * k) = 24860 := by
  by_cases h80 : k = 80
  · subst h80; decide
  by_cases h4972 : k = 4972
  · subst h4972; decide
  have : ¬ 5 * k < 100 := by omega
  have : ¬ 5 * k < 395 := by omega
  have : ¬ 5 * k < 405 := by omega
  have : 5 * k < 24860 := by omega
  simp [b, *]

private theorem b_eq_tail_1 (k : ℕ) (h1 : 80 ≤ k) (h2 : k ≤ 4971) : b (5 * k + 1) = 3 := by
  by_cases h80 : k = 80
  · subst h80; decide
  have : ¬ 5 * k + 1 < 100 := by omega
  have : ¬ 5 * k + 1 < 395 := by omega
  have : ¬ 5 * k + 1 < 405 := by omega
  have : 5 * k + 1 < 24860 := by omega
  simp [b, *]

private theorem b_eq_tail_2 (k : ℕ) (h1 : 81 ≤ k) (h2 : k ≤ 4971) : b (5 * k + 2) = 5 := by
  have : ¬ 5 * k + 2 < 100 := by omega
  have : ¬ 5 * k + 2 < 395 := by omega
  have : ¬ 5 * k + 2 < 405 := by omega
  have : 5 * k + 2 < 24860 := by omega
  simp [b, *]

private theorem b_eq_tail_3 (k : ℕ) (h1 : 80 ≤ k) (h2 : k ≤ 4971) :
    b (5 * k + 3) = 49324 + 24860 * (k - 80) := by
  by_cases h80 : k = 80
  · subst h80; decide
  have : ¬ 5 * k + 3 < 100 := by omega
  have : ¬ 5 * k + 3 < 395 := by omega
  have : ¬ 5 * k + 3 < 405 := by omega
  have : 5 * k + 3 < 24860 := by omega
  simp [b, *]; omega

private theorem b_eq_tail_4 (k : ℕ) (h1 : 80 ≤ k) (h2 : k ≤ 4972) : b (5 * k + 4) = 5 := by
  by_cases h80 : k = 80
  · subst h80; decide
  by_cases h4972 : k = 4972
  · subst h4972; decide
  have : ¬ 5 * k + 4 < 100 := by omega
  have : ¬ 5 * k + 4 < 395 := by omega
  have : ¬ 5 * k + 4 < 405 := by omega
  have : 5 * k + 4 < 24860 := by omega
  simp [b, *]

theorem OMA.solution : OMA.R_oeis_a274055_R1.H1 := by
  refine ⟨b, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · intro i hi
    exact b_init_check i (List.mem_range.mpr (by omega))
  · intro i h1 h2
    by_cases h100 : i < 100
    · rcases b_pos_pre i (List.mem_range.mpr h100) with rfl | hpos
      · omega
      · exact hpos
    · by_cases h395 : i < 395
      · simp [b, h100, h395]
        split <;> omega
      · by_cases h405 : i < 405
        · simp [b, h100, h395, h405]
          split <;> omega
        · by_cases h24860 : i < 24860
          · simp [b, h100, h395, h405, h24860]
            split <;> omega
          · simp [b, h100, h395, h405, h24860]
            split <;> omega
  · intro i h1 h2
    by_cases h100 : i < 100
    · rcases b_rec_pre i (List.mem_range.mpr h100) with hle | heq
      · omega
      · exact heq
    · by_cases h395 : i < 395
      · have hrem : ∃ k, 20 ≤ k ∧ k ≤ 78 ∧
            (i = 5 * k ∨ i = 5 * k + 1 ∨ i = 5 * k + 2 ∨ i = 5 * k + 3 ∨ i = 5 * k + 4) :=
          ⟨i / 5, by omega, by omega, by omega⟩
        rcases hrem with ⟨k, hk1, hk2, rfl | rfl | rfl | rfl | rfl⟩
        · rw [b_eq_mid_0 k (by omega) (by omega),
              show 5 * k - 1 = 5 * (k - 1) + 4 by omega, b_eq_mid_4 (k - 1) (by omega) (by omega),
              show 5 * k - 2 = 5 * (k - 1) + 3 by omega, b_eq_mid_3 (k - 1) (by omega) (by omega),
              show 5 * k - 5 = 5 * (k - 1) by omega, b_eq_mid_0 (k - 1) (by omega) (by omega),
              show 5 * k - 3 = 5 * (k - 1) + 2 by omega, b_eq_mid_2 (k - 1) (by omega) (by omega)]
          omega
        · rw [b_eq_mid_1 k (by omega) (by omega),
              show 5 * k + 1 - 1 = 5 * k by omega, b_eq_mid_0 k (by omega) (by omega),
              show 5 * k + 1 - 2 = 5 * (k - 1) + 4 by omega, b_eq_mid_4 (k - 1) (by omega) (by omega),
              show 5 * k + 1 - (704 + 396 * (k - 19)) = 0 by omega, b_zero,
              show 5 * k + 1 - 5 = 5 * (k - 1) + 1 by omega, b_eq_mid_1 (k - 1) (by omega) (by omega)]
        · rw [b_eq_mid_2 k (by omega) (by omega),
              show 5 * k + 2 - 1 = 5 * k + 1 by omega, b_eq_mid_1 k (by omega) (by omega),
              show 5 * k + 2 - 2 = 5 * k by omega, b_eq_mid_0 k (by omega) (by omega),
              show 5 * k + 2 - 5 = 5 * (k - 1) + 2 by omega, b_eq_mid_2 (k - 1) (by omega) (by omega),
              show 5 * k + 2 - (704 + 396 * (k - 19)) = 0 by omega, b_zero]
        · rw [b_eq_mid_3 k (by omega) (by omega),
              show 5 * k + 3 - 1 = 5 * k + 2 by omega, b_eq_mid_2 k (by omega) (by omega),
              show 5 * k + 3 - 2 = 5 * k + 1 by omega, b_eq_mid_1 k (by omega) (by omega),
              show 5 * k + 3 - 396 = 0 by omega, b_zero,
              show 5 * k + 3 - 5 = 5 * (k - 1) + 3 by omega, b_eq_mid_3 (k - 1) (by omega) (by omega)]
        · rw [b_eq_mid_4 k (by omega) (by omega),
              show 5 * k + 4 - 1 = 5 * k + 3 by omega, b_eq_mid_3 k (by omega) (by omega),
              show 5 * k + 4 - 2 = 5 * k + 2 by omega, b_eq_mid_2 k (by omega) (by omega),
              show 5 * k + 4 - 3 = 5 * k + 1 by omega, b_eq_mid_1 k (by omega) (by omega),
              show 5 * k + 4 - 396 = 0 by omega, b_zero]
      · by_cases h405 : i < 405
        · interval_cases i <;> decide
        · by_cases h24860 : i < 24860
          · have hrem : ∃ k, 81 ≤ k ∧ k ≤ 4971 ∧
                (i = 5 * k ∨ i = 5 * k + 1 ∨ i = 5 * k + 2 ∨ i = 5 * k + 3 ∨ i = 5 * k + 4) :=
              ⟨i / 5, by omega, by omega, by omega⟩
            rcases hrem with ⟨k, hk1, hk2, rfl | rfl | rfl | rfl | rfl⟩
            · rw [b_eq_tail_0 k (by omega) (by omega),
                  show 5 * k - 1 = 5 * (k - 1) + 4 by omega, b_eq_tail_4 (k - 1) (by omega) (by omega),
                  show 5 * k - 2 = 5 * (k - 1) + 3 by omega, b_eq_tail_3 (k - 1) (by omega) (by omega),
                  show 5 * k - 5 = 5 * (k - 1) by omega, b_eq_tail_0 (k - 1) (by omega) (by omega),
                  show 5 * k - (49324 + 24860 * (k - 1 - 80)) = 0 by omega, b_zero]
            · rw [b_eq_tail_1 k (by omega) (by omega),
                  show 5 * k + 1 - 1 = 5 * k by omega, b_eq_tail_0 k (by omega) (by omega),
                  show 5 * k + 1 - 2 = 5 * (k - 1) + 4 by omega, b_eq_tail_4 (k - 1) (by omega) (by omega),
                  show 5 * k + 1 - 24860 = 0 by omega, b_zero,
                  show 5 * k + 1 - 5 = 5 * (k - 1) + 1 by omega, b_eq_tail_1 (k - 1) (by omega) (by omega)]
            · rw [b_eq_tail_2 k (by omega) (by omega),
                  show 5 * k + 2 - 1 = 5 * k + 1 by omega, b_eq_tail_1 k (by omega) (by omega),
                  show 5 * k + 2 - 2 = 5 * k by omega, b_eq_tail_0 k (by omega) (by omega),
                  show 5 * k + 2 - 3 = 5 * (k - 1) + 4 by omega, b_eq_tail_4 (k - 1) (by omega) (by omega),
                  show 5 * k + 2 - 24860 = 0 by omega, b_zero]
            · rw [b_eq_tail_3 k (by omega) (by omega),
                  show 5 * k + 3 - 1 = 5 * k + 2 by omega, b_eq_tail_2 k (by omega) (by omega),
                  show 5 * k + 3 - 2 = 5 * k + 1 by omega, b_eq_tail_1 k (by omega) (by omega),
                  show 5 * k + 3 - 5 = 5 * (k - 1) + 3 by omega, b_eq_tail_3 (k - 1) (by omega) (by omega),
                  show 5 * k + 3 - 3 = 5 * k by omega, b_eq_tail_0 k (by omega) (by omega)]
              omega
            · rw [b_eq_tail_4 k (by omega) (by omega),
                  show 5 * k + 4 - 1 = 5 * k + 3 by omega, b_eq_tail_3 k (by omega) (by omega),
                  show 5 * k + 4 - 2 = 5 * k + 2 by omega, b_eq_tail_2 k (by omega) (by omega),
                  show 5 * k + 4 - (49324 + 24860 * (k - 80)) = 0 by omega, b_zero,
                  show 5 * k + 4 - 5 = 5 * (k - 1) + 4 by omega, b_eq_tail_4 (k - 1) (by omega) (by omega)]
          · interval_cases i <;> decide
