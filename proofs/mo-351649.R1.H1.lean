import OMAReductions.R_mo_351649_R1

open OMA.S_mo_351649

private lemma primeCounting_two_mul_le : ∀ n : ℕ, 1 ≤ n → (2 * n).primeCounting ≤ n
  | 0, h => by omega
  | 1, _ => by decide
  | n + 2, _ => by
    have ih := primeCounting_two_mul_le (n + 1) (by omega)
    have hnot : ¬ (2 * n + 4).Prime := by
      intro hp
      have h2 := (Nat.Prime.dvd_iff_eq hp (by norm_num : (2 : ℕ) ≠ 1)).mp ⟨n + 2, by ring⟩
      omega
    have hrew : (2 * (n + 2)).primeCounting =
        (2 * (n + 1)).primeCounting + (if (2 * n + 3).Prime then 1 else 0) +
          (if (2 * n + 4).Prime then 1 else 0) := by
      have h1 : 2 * (n + 2) + 1 = (2 * (n + 1) + 1) + 2 := by omega
      simp only [Nat.primeCounting, Nat.primeCounting']
      rw [h1, Nat.count_succ, Nat.count_succ]
      have ha : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
      have hb : 2 * (n + 1) + 1 + 1 = 2 * n + 4 := by omega
      rw [ha, hb]
    rw [hrew, if_neg hnot]
    split_ifs <;> omega

theorem OMA.solution : OMA.R_mo_351649_R1.H1 := by
  intro n hn2 hrad hle1
  have hmem : IsPrimePairRadius n (radius n) := Nat.sInf_mem hrad
  have hr1 : radius n = 1 := by
    have hpos : 0 < radius n := hmem.1
    omega
  have hn1_prime : (n + 1).Prime := by simpa [hr1] using hmem.2.2
  have hloc_cnt : 1 ≤ (n + 1).primeCounting - (n - 1).primeCounting := by
    simp only [Nat.primeCounting, Nat.primeCounting']
    have hmono : Nat.count Nat.Prime ((n - 1) + 1) ≤ Nat.count Nat.Prime (n + 1) :=
      Nat.count_monotone Nat.Prime (by omega)
    rw [Nat.count_succ, if_pos hn1_prime]
    omega
  have hloc_ge : (1 / 2 : ℝ) ≤ localDensity n := by
    unfold localDensity
    simp only [hr1]
    have hcast : (1 : ℝ) ≤ (((n + 1).primeCounting - (n - 1).primeCounting : ℕ) : ℝ) := by
      exact_mod_cast hloc_cnt
    linarith
  have hpi_pos : 1 ≤ (2 * n).primeCounting := by
    have h2 : (2 : ℕ).primeCounting = 1 := by decide
    rw [← h2]
    exact Nat.monotone_primeCounting (by omega)
  have hpi_le : (2 * n).primeCounting ≤ n := primeCounting_two_mul_le n (by omega)
  have hglob_pos : 0 < globalDensity n := by
    unfold globalDensity
    have h1 : (1 : ℝ) ≤ ((2 * n).primeCounting : ℝ) := by exact_mod_cast hpi_pos
    have h2 : (0 : ℝ) < 2 * (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    exact div_pos (by linarith) h2
  have hglob_le : globalDensity n ≤ 1 / 2 := by
    unfold globalDensity
    have h1 : ((2 * n).primeCounting : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpi_le
    have h2 : (0 : ℝ) < 2 * (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    rw [div_le_iff₀ h2]
    linarith
  have hlog_glob_neg : Real.log (globalDensity n) < 0 :=
    Real.log_neg hglob_pos (by linarith)
  have hsq_lt : (globalDensity n) ^ 2 < localDensity n := by
    have hsq : (globalDensity n) ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  have hlog_lt : 2 * Real.log (globalDensity n) < Real.log (localDensity n) := by
    have hpow : Real.log ((globalDensity n) ^ 2) < Real.log (localDensity n) :=
      Real.log_lt_log (sq_pos_of_pos hglob_pos) hsq_lt
    have h2log : Real.log ((globalDensity n) ^ 2) = 2 * Real.log (globalDensity n) := by
      rw [Real.log_pow]; norm_num
    linarith
  unfold densityExponent
  have hne : Real.log (globalDensity n) ≠ 0 := ne_of_lt hlog_glob_neg
  have hprod : 0 < (2 - Real.log (localDensity n) / Real.log (globalDensity n)) *
      (-Real.log (globalDensity n)) := by
    have hrew : (2 - Real.log (localDensity n) / Real.log (globalDensity n)) *
        (-Real.log (globalDensity n)) =
        Real.log (localDensity n) - 2 * Real.log (globalDensity n) := by
      field_simp [hne]; ring
    linarith
  nlinarith
