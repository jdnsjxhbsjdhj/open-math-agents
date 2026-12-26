import OMAStatements.S_mo_110145

open OMA.S_mo_110145

private lemma sum_sq_ge_counts (dims : List ℕ) :
    dims.count 1 + 4 * dims.count 2 ≤ dims.foldr (fun d acc => d * d + acc) 0 := by
  induction dims with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldr_cons]
    by_cases h1 : d = 1
    · subst h1
      rw [show (1 :: ds).count 1 = ds.count 1 + 1 by simp,
          show (1 :: ds).count 2 = ds.count 2 by simp]
      omega
    · by_cases h2 : d = 2
      · subst h2
        rw [show (2 :: ds).count 1 = ds.count 1 by simp,
            show (2 :: ds).count 2 = ds.count 2 + 1 by simp]
        omega
      · rw [List.count_cons_of_ne h1, List.count_cons_of_ne h2]
        omega

private lemma sum_sq_eq_iff (dims : List ℕ) (hpos : ∀ d ∈ dims, 0 < d) :
    dims.count 1 + 4 * dims.count 2 = dims.foldr (fun d acc => d * d + acc) 0 ↔
    ∀ d ∈ dims, d = 1 ∨ d = 2 := by
  induction dims with
  | nil => simp
  | cons d ds ih =>
    have hpos_d : 0 < d := hpos d (by simp)
    have hpos_ds : ∀ x ∈ ds, 0 < x := fun x hx => hpos x (by simp [hx])
    have hle := sum_sq_ge_counts ds
    simp only [List.foldr_cons, List.mem_cons]
    by_cases h1 : d = 1
    · subst h1
      have hcount1 : (1 :: ds).count 1 = ds.count 1 + 1 := by simp
      have hcount2 : (1 :: ds).count 2 = ds.count 2 := by simp
      rw [hcount1, hcount2]
      have hiff : ds.count 1 + 1 + 4 * ds.count 2 = 1 * 1 + ds.foldr (fun d acc => d * d + acc) 0 ↔
          ds.count 1 + 4 * ds.count 2 = ds.foldr (fun d acc => d * d + acc) 0 := by omega
      rw [hiff, ih hpos_ds]
      simp
    · by_cases h2 : d = 2
      · subst h2
        have hcount1 : (2 :: ds).count 1 = ds.count 1 := by simp
        have hcount2 : (2 :: ds).count 2 = ds.count 2 + 1 := by simp
        rw [hcount1, hcount2]
        have hiff : ds.count 1 + 4 * (ds.count 2 + 1) = 2 * 2 + ds.foldr (fun d acc => d * d + acc) 0 ↔
            ds.count 1 + 4 * ds.count 2 = ds.foldr (fun d acc => d * d + acc) 0 := by omega
        rw [hiff, ih hpos_ds]
        simp
      · have hcount1 : (d :: ds).count 1 = ds.count 1 := by
          rw [List.count_cons_of_ne h1]
        have hcount2 : (d :: ds).count 2 = ds.count 2 := by
          rw [List.count_cons_of_ne h2]
        rw [hcount1, hcount2]
        constructor
        · intro heq
          have hge3 : 3 ≤ d := by omega
          have hsq : 9 ≤ d * d := by nlinarith
          omega
        · intro hall
          exact absurd (hall d (by simp)) (by simp [h1, h2])

theorem OMA.solution : type_of% @OMA.S_mo_110145.main := by
  intro G_ord ab_ord c2 dims hpos hsum hc1 hc2
  subst hsum hc1 hc2
  refine ⟨sum_sq_ge_counts dims, ?_, ?_, ?_⟩
  · exact sum_sq_eq_iff dims hpos
  · intro q a T hq hT
    simp only [zetaNum1]
    field_simp
    ring
  · intro α β q a hsum hprod
    have hsq : α ^ 2 + β ^ 2 = a ^ 2 - 2 * q := by
      rw [← hsum, ← hprod]
      ring
    rw [hsq]
