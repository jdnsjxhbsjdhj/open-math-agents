import OMAReductions.R_mo_291908_R1

/-!
# Proof of `mo-291908.R1.H2`

Elementary real-analytic inversion showing that `s ≤ (1 + δ) * (6 / π²) * k` and
`n ≤ exp ((1 + δ) * s * log s)` imply `(1 - ε) * (π² / 6) * (log n / log (log n)) ≤ k`
for sufficiently small `δ > 0` and `k ≥ 200`.
-/

-- Credit: @GusEllerm

namespace OMA.P_mo_291908_R1_H2

private lemma exp_one_lt_log_sixteen : Real.exp 1 < Real.log (16 : ℝ) := by
  have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [h16, Real.log_pow]
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  push_cast
  linarith

private lemma log_div_log_log_mono {x y : ℝ} (hx : 16 ≤ x) (hxy : x ≤ y) :
    Real.log x / Real.log (Real.log x) ≤ Real.log y / Real.log (Real.log y) := by
  have hu_gt : Real.exp 1 < Real.log x :=
    lt_of_lt_of_le exp_one_lt_log_sixteen (Real.log_le_log (by norm_num) hx)
  have hu_pos : 0 < Real.log x := lt_trans (Real.exp_pos 1) hu_gt
  have huv : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  have hv_pos : 0 < Real.log y := lt_of_lt_of_le hu_pos huv
  have hlu_gt1 : 1 < Real.log (Real.log x) := by
    have := Real.log_lt_log (Real.exp_pos 1) hu_gt
    rwa [Real.log_exp] at this
  have hlu_pos : 0 < Real.log (Real.log x) := by linarith
  have hlv_pos : 0 < Real.log (Real.log y) :=
    lt_of_lt_of_le hlu_pos (Real.log_le_log hu_pos huv)
  rw [div_le_div_iff₀ hlu_pos hlv_pos]
  have hsub : Real.log (Real.log y) - Real.log (Real.log x) ≤
      (Real.log y - Real.log x) / Real.log x := by
    rw [← Real.log_div (ne_of_gt hv_pos) (ne_of_gt hu_pos)]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    have h2 : Real.log y / Real.log x - 1 = (Real.log y - Real.log x) / Real.log x := by
      field_simp
    linarith
  have hmul : Real.log x * (Real.log (Real.log y) - Real.log (Real.log x)) ≤
      Real.log y - Real.log x := by
    have := mul_le_mul_of_nonneg_left hsub (le_of_lt hu_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hu_pos)] at this
  have hdiff_nn : 0 ≤ Real.log y - Real.log x := sub_nonneg.mpr huv
  have hscale : Real.log y - Real.log x ≤ (Real.log y - Real.log x) * Real.log (Real.log x) := by
    nlinarith
  nlinarith

end OMA.P_mo_291908_R1_H2

theorem OMA.solution : OMA.R_mo_291908_R1.H2 := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, zero_lt_one, 0, fun k _ n _ _ hn16 _ _ => ?_⟩
    have hn_gt : Real.exp 1 < Real.log (n : ℝ) :=
      lt_of_lt_of_le OMA.P_mo_291908_R1_H2.exp_one_lt_log_sixteen
        (Real.log_le_log (by norm_num) (by exact_mod_cast hn16))
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_trans (Real.exp_pos 1) hn_gt
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by
      have := Real.log_lt_log (Real.exp_pos 1) hn_gt
      rw [Real.log_exp] at this
      linarith
    have hratio_pos : 0 < Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
      div_pos hlog_pos hll_pos
    have hpi_pos : 0 < Real.pi ^ 2 / 6 := by positivity
    have h1e : 1 - ε ≤ 0 := by linarith
    have hlhs_le : (1 - ε) * (Real.pi ^ 2 / 6) *
        (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1e hpi_pos.le) hratio_pos.le
    exact hlhs_le.trans (Nat.cast_nonneg k)
  · push Not at hε1
    refine ⟨ε / 4, by linarith, 200, fun k s n hk hs2 hn16 hs_le hn_le => ?_⟩
    set δ : ℝ := ε / 4
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi2_pos : 0 < Real.pi ^ 2 := by positivity
    set y : ℝ := (1 + δ) * (6 / Real.pi ^ 2) * (k : ℝ)
    have hk_R : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpi2_lt : Real.pi ^ 2 < 16 := by nlinarith
    have h6_pi2 : (6 : ℝ) / 16 < 6 / Real.pi ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) hpi2_pos hpi2_lt
    have hy_ge : (75 : ℝ) ≤ y := by
      dsimp [y]
      have h1 : (6 : ℝ) / 16 * 200 ≤ (6 / Real.pi ^ 2) * (k : ℝ) := by nlinarith
      nlinarith
    have hy_gt_e : Real.exp 1 < y := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hy_ge
    have hy_pos : 0 < y := lt_trans (Real.exp_pos 1) hy_gt_e
    have hlogy_gt1 : 1 < Real.log y := by
      have := Real.log_lt_log (Real.exp_pos 1) hy_gt_e
      rwa [Real.log_exp] at this
    have hlogy_pos : 0 < Real.log y := by linarith
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
    have hlogs_nn : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg hs_ge1
    have hlogs_le : Real.log (s : ℝ) ≤ Real.log y := Real.log_le_log hs_pos hs_le
    have hslogs_le : (s : ℝ) * Real.log (s : ℝ) ≤ y * Real.log y :=
      mul_le_mul hs_le hlogs_le hlogs_nn hy_pos.le
    set M : ℝ := Real.exp ((1 + δ) * y * Real.log y)
    have hn_le_M : (n : ℝ) ≤ M := by
      refine hn_le.trans (Real.exp_le_exp.mpr ?_)
      have : (1 + δ) * (s : ℝ) * Real.log (s : ℝ) = (1 + δ) * ((s : ℝ) * Real.log (s : ℝ)) := by ring
      have : (1 + δ) * y * Real.log y = (1 + δ) * (y * Real.log y) := by ring
      nlinarith
    have hmono : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤
        Real.log M / Real.log (Real.log M) :=
      OMA.P_mo_291908_R1_H2.log_div_log_log_mono (by exact_mod_cast hn16) hn_le_M
    have hlogM : Real.log M = (1 + δ) * y * Real.log y := Real.log_exp _
    have hM_ge_y : y ≤ (1 + δ) * y * Real.log y := by
      have h1 : y ≤ (1 + δ) * y := by nlinarith
      nlinarith
    have hllM_ge : Real.log y ≤ Real.log ((1 + δ) * y * Real.log y) :=
      Real.log_le_log hy_pos hM_ge_y
    have hratio_le : Real.log M / Real.log (Real.log M) ≤ (1 + δ) * y := by
      rw [hlogM]
      have hden_pos : 0 < Real.log ((1 + δ) * y * Real.log y) := lt_of_lt_of_le hlogy_pos hllM_ge
      rw [div_le_iff₀ hden_pos]
      have : (1 + δ) * y * Real.log y ≤ (1 + δ) * y * Real.log ((1 + δ) * y * Real.log y) :=
        mul_le_mul_of_nonneg_left hllM_ge (by positivity)
      linarith
    have hcomb : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ (1 + δ) * y :=
      hmono.trans hratio_le
    have hcoeff_nn : 0 ≤ (1 - ε) * (Real.pi ^ 2 / 6) := by
      have : 0 ≤ 1 - ε := by linarith
      positivity
    have hstep := mul_le_mul_of_nonneg_left hcomb hcoeff_nn
    have hsimp : (1 - ε) * (Real.pi ^ 2 / 6) * ((1 + δ) * y) =
        (1 - ε) * (1 + δ) ^ 2 * (k : ℝ) := by
      dsimp [y]
      field_simp [hpi2_pos.ne']
    rw [hsimp] at hstep
    have hfac : (1 - ε) * (1 + δ) ^ 2 ≤ 1 := by
      dsimp [δ]
      nlinarith [sq_nonneg ε]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact hstep.trans (by nlinarith)
