import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R1_H1_R1

-- Step wp-erdos-mollin-walsh-conjecture.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction wp-erdos-mollin-walsh-conjecture.R1.H1.R1.H1.R1

private lemma dvd_y_pow {d : ℤ} (a : Pell.Solution₁ d) : ∀ n : ℕ, a.y ∣ (a ^ n).y
  | 0 => by simp [Pell.Solution₁.y_one]
  | n + 1 => by
    rw [pow_succ, Pell.Solution₁.y_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_y_pow a n) _)

private lemma dvd_y_zpow {d : ℤ} (a : Pell.Solution₁ d) : ∀ n : ℤ, a.y ∣ (a ^ n).y
  | (n : ℕ) => by
    rw [zpow_natCast]
    exact dvd_y_pow a n
  | Int.negSucc n => by
    rw [zpow_negSucc, Pell.Solution₁.y_inv]
    exact dvd_neg.mpr (dvd_y_pow a (n + 1))

private lemma not_dvd_of_sol {d : ℕ} {a : Pell.Solution₁ (d : ℤ)} (hf : Pell.IsFundamental a)
    (x y : ℤ) (hxy : x ^ 2 - (d : ℤ) * y ^ 2 = 1) (hnd : ¬ (d : ℤ) ∣ y)
    (hdy : (d : ℤ) ∣ a.y) : False := by
  obtain ⟨n, hn | hn⟩ := hf.eq_zpow_or_neg_zpow (Pell.Solution₁.mk x y hxy)
  · have : (d : ℤ) ∣ (Pell.Solution₁.mk x y hxy).y := by
      rw [hn]
      exact hdy.trans (dvd_y_zpow a n)
    exact hnd this
  · have : (d : ℤ) ∣ (Pell.Solution₁.mk x y hxy).y := by
      rw [hn, Pell.Solution₁.y_neg]
      exact dvd_neg.mpr (hdy.trans (dvd_y_zpow a n))
    exact hnd this

private lemma not_sq_dvd {d k : ℕ} (hsf : Squarefree d) (hk : 1 < k) (hd : k * k ∣ d) : False := by
  have hu : IsUnit k := hsf k hd
  rw [Nat.isUnit_iff] at hu
  omega

private lemma mem_valid_ds : ∀ k ∈ List.range 37,
    let d := 8 * k + 7
    (d ∈ ([7, 15, 23, 31, 39, 47, 55, 71, 79, 87, 95, 103, 111, 119, 127, 143,
           151, 159, 167, 183, 191, 199, 215, 223, 231, 239, 247, 255, 263, 271,
           287, 295] : List ℕ)) ∨
    3 * 3 ∣ d ∨ 5 * 5 ∣ d ∨ 7 * 7 ∣ d ∨ 11 * 11 ∣ d ∨ 13 * 13 ∣ d ∨ 17 * 17 ∣ d := by
  decide

theorem OMA.solution : OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R1_H1_R1.H1 := by
  intro d hle hsf hmod a hf hdy _ _ _ _ _ _ _ _
  have hd_eq : d = 8 * (d / 8) + 7 := by omega
  have hcases := mem_valid_ds (d / 8) (List.mem_range.mpr (by omega))
  dsimp only at hcases
  rw [← hd_eq] at hcases
  rcases hcases with hmem | h3 | h5 | h7 | h11 | h13 | h17
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (not_dvd_of_sol hf 8 3 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 4 1 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 24 5 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 1520 273 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 25 4 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 48 7 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 89 12 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 3480 413 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 80 9 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 28 3 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 39 4 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 227528 22419 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 295 28 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 120 11 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 4730624 419775 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 12 1 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 1728148040 140634693 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 1324 105 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 168 13 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 487 36 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 8994000 650783 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 16266196520 1153080099 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 44 3 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 224 15 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 76 5 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 6195120 400729 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 85292 5427 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 16 1 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 139128 8579 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 115974983600 7044978537 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 288 17 (by norm_num) (by norm_num) hdy).elim
    · exact (not_dvd_of_sol hf 2024999 117900 (by norm_num) (by norm_num) hdy).elim
  · exact (not_sq_dvd hsf (by omega) h3).elim
  · exact (not_sq_dvd hsf (by omega) h5).elim
  · exact (not_sq_dvd hsf (by omega) h7).elim
  · exact (not_sq_dvd hsf (by omega) h11).elim
  · exact (not_sq_dvd hsf (by omega) h13).elim
  · exact (not_sq_dvd hsf (by omega) h17).elim
