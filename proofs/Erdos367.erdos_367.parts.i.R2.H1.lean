import OMAReductions.R_Erdos367_erdos_367_parts_i_R2

-- Credit: @Oceanswave
/-! `B 2 m ∣ m` divisibility, complete resolution of `k = 1, 2`, and explicit `o(1)`-exponent
synthesis bridge (`Erdos367.erdos_367.parts.i.R1.H1`). -/

open Asymptotics Filter

private lemma B_pos (r m : ℕ) : 0 < Erdos367.B r m := by
  unfold Erdos367.B
  refine Finset.prod_pos fun p hp => ?_
  rw [Finset.mem_filter] at hp
  have hp_pos : 0 < p :=
    (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp.1)).pos
  exact pow_pos hp_pos _

private lemma B_dvd_self {r m : ℕ} (hm : m ≠ 0) : Erdos367.B r m ∣ m := by
  unfold Erdos367.B
  have h1 : ∏ i ∈ m.factorization.support with r ≤ m.factorization i, i ^ m.factorization i ∣
      ∏ i ∈ m.factorization.support, i ^ m.factorization i :=
    Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => i ^ m.factorization i)
      (Finset.filter_subset (fun i => r ≤ m.factorization i) m.factorization.support)
  have hprod : ∏ i ∈ m.factorization.support, i ^ m.factorization i = m :=
    Nat.prod_factorization_pow_eq_self hm
  exact h1.trans (dvd_of_eq hprod)

private lemma B_le_self {r m : ℕ} (hm : 1 ≤ m) : Erdos367.B r m ≤ m :=
  Nat.le_of_dvd (by omega) (B_dvd_self (by omega))

theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R2.H1 := by
  intro h2 k hk1
  have hfrom_pow :
      (∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m) ^ r ≤ n ^ (2 * r + 1)) →
      ∃ e : ℕ → ℝ, e =o[atTop] (1 : ℕ → ℝ) ∧
        ∀ᶠ n in atTop,
          ((∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n) := by
    intro hpow
    let P : ℕ → ℕ := fun n => ∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m
    let e : ℕ → ℝ := fun n => max 0 (Real.log (P n : ℝ) / Real.log (n : ℝ) - 2)
    have hP_pos : ∀ n : ℕ, 0 < P n := fun n => Finset.prod_pos fun m _ => B_pos 2 m
    refine ⟨e, ?_, ?_⟩
    · rw [Asymptotics.isLittleO_iff]
      intro ε hε
      set r : ℕ := max 1 ⌈1 / ε⌉₊
      have hr1 : 1 ≤ r := le_max_left _ _
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hr_inv : 1 / (r : ℝ) ≤ ε := by
        have h3 : 1 / ε ≤ (r : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈1 / ε⌉₊))
        rw [div_le_iff₀ hε] at h3
        rw [div_le_iff₀ hr_pos]
        linarith
      obtain ⟨N, hN⟩ := hpow r hr1
      filter_upwards [eventually_ge_atTop (max N 2)] with n hn
      have hnN : N ≤ n := (le_max_left _ _).trans hn
      have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hPr : ((P n : ℝ) ^ r) ≤ (n : ℝ) ^ (2 * r + 1) := by
        exact_mod_cast hN n hnN
      have hlog_le : (r : ℝ) * Real.log (P n : ℝ) ≤
          ((2 * r + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
        have hp := Real.log_le_log (pow_pos (by exact_mod_cast hP_pos n) r) hPr
        simpa [Real.log_pow] using hp
      have hdiv_le : Real.log (P n : ℝ) / Real.log (n : ℝ) - 2 ≤ 1 / (r : ℝ) := by
        have h2r1 : ((2 * r + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + 1 := by push_cast; ring
        rw [h2r1] at hlog_le
        have hdiv1 : Real.log (P n : ℝ) / Real.log (n : ℝ) ≤
            (2 * (r : ℝ) + 1) / (r : ℝ) := by
          rw [div_le_div_iff₀ hlogn_pos hr_pos]
          linarith
        have hsplit : (2 * (r : ℝ) + 1) / (r : ℝ) = 2 + 1 / (r : ℝ) := by field_simp
        linarith
      have he_nn : 0 ≤ e n := le_max_left _ _
      have he_le : e n ≤ ε := max_le hε.le (hdiv_le.trans hr_inv)
      rw [Real.norm_of_nonneg he_nn]
      simpa using he_le
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hP_rpos : (0 : ℝ) < (P n : ℝ) := by exact_mod_cast hP_pos n
      have h2' : Real.log (P n : ℝ) / Real.log (n : ℝ) ≤ 2 + e n := by
        linarith [le_max_right 0 (Real.log (P n : ℝ) / Real.log (n : ℝ) - 2)]
      have h3 : Real.log (P n : ℝ) ≤ (2 + e n) * Real.log (n : ℝ) :=
        (div_le_iff₀ hlogn_pos).mp h2'
      rw [Real.rpow_def_of_pos hn_pos]
      change (P n : ℝ) ≤ _
      rw [← Real.exp_log hP_rpos]
      exact Real.exp_le_exp.mpr (by nlinarith [h3])
  refine hfrom_pow ?_
  by_cases hk3 : 3 ≤ k
  · exact h2 k hk3
  · intro r hr1
    interval_cases k
    · refine ⟨1, fun n hn1 => ?_⟩
      have hIco : Finset.Ico n (n + 1) = {n} := by
        ext m
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hIco, Finset.prod_singleton]
      exact (Nat.pow_le_pow_left (B_le_self hn1) r).trans
        (Nat.pow_le_pow_right hn1 (by omega))
    · refine ⟨max 2 (2 ^ r), fun n hn => ?_⟩
      have hn2r : 2 ^ r ≤ n := (le_max_right _ _).trans hn
      have hIco : Finset.Ico n (n + 2) = {n, n + 1} := by
        ext m
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hIco, Finset.prod_pair (by omega : n ≠ n + 1)]
      have hprod_le : Erdos367.B 2 n * Erdos367.B 2 (n + 1) ≤ 2 * (n * n) := by
        exact (Nat.mul_le_mul (B_le_self (by omega)) (B_le_self (by omega))).trans (by nlinarith)
      calc (Erdos367.B 2 n * Erdos367.B 2 (n + 1)) ^ r
          ≤ (2 * (n * n)) ^ r := Nat.pow_le_pow_left hprod_le r
        _ = 2 ^ r * (n * n) ^ r := mul_pow 2 (n * n) r
        _ ≤ n * (n * n) ^ r := Nat.mul_le_mul_right _ hn2r
        _ = n ^ (2 * r + 1) := by
              rw [show n * n = n ^ 2 by ring, ← pow_mul, pow_succ']
