import OMAStatements.S_mo_358768
import Mathlib

open OMA.S_mo_358768

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹ ^ 2) ≤ 2 - (if N = 0 then (2 : ℝ) else (N : ℝ)⁻¹) := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; norm_num
    · have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hpos1 : 0 < (n + 1 : ℝ) := by linarith
      have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc])]
      simp only [hn, Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
      push_cast
      have htele : ((n + 1 : ℝ)⁻¹) ^ 2 ≤ (n : ℝ)⁻¹ - (n + 1 : ℝ)⁻¹ := by
        have : (n : ℝ)⁻¹ - (n + 1 : ℝ)⁻¹ = ((n : ℝ) * (n + 1 : ℝ))⁻¹ := by
          field_simp [hpos.ne', hpos1.ne']; ring
        rw [this, sq]
        have h1 : (n + 1 : ℝ)⁻¹ * (n + 1 : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ * (n + 1 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hpos (by linarith)) (inv_nonneg.mpr hpos1.le)
        rw [mul_inv (n : ℝ) (n + 1 : ℝ)]
        exact h1
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_358768.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Compatibility of Wodzicki residue and Dixmier volume formula
    intro n Ωn Res TrP vol hn hΩ hTr hvol
    have hpi : 0 < Real.pi := Real.pi_pos
    have hC : (n : ℝ) * (2 * Real.pi) ^ n ≠ 0 := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    rw [hTr] at hvol
    rw [hvol]
    field_simp [hΩ.ne', hC]
  · -- (2) Positivity, linearity, and harmonic integral normalization
    intro N hN
    have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    refine ⟨?_, ?_, ?_⟩
    · intro f hf
      unfold logCutoff
      exact mul_nonneg (inv_nonneg.mpr hlog_pos.le) (Finset.sum_nonneg fun k _ => hf k)
    · intro a b f g
      unfold logCutoff
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hint : ∫ x in (1 : ℝ)..(N : ℝ), x⁻¹ = Real.log (N : ℝ) - Real.log 1 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log) ?_ ?_
        · intro x hx
          rw [Set.uIcc_of_le hN1] at hx
          exact Real.hasDerivAt_log (by linarith [hx.1])
        · refine (ContinuousOn.inv₀ continuousOn_id fun x hx => ?_).intervalIntegrable_of_Icc hN1
          dsimp only [id_eq]; linarith [hx.1]
      rw [hint, Real.log_one, sub_zero, inv_mul_cancel₀ hlog_pos.ne']
  · -- (3) Trace-class bound on 1/k^2
    intro N hN
    have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hN0 : N ≠ 0 := by omega
    have hsum_le : ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹ ^ 2) ≤ 2 := by
      have h := sum_inv_sq_le_two N
      simp only [hN0, ↓reduceIte] at h
      have hinv : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
      linarith
    refine ⟨?_, ?_⟩
    · unfold logCutoff
      exact mul_nonneg (inv_nonneg.mpr hlog_pos.le) (Finset.sum_nonneg fun k _ => sq_nonneg _)
    · unfold logCutoff
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hlog_pos.le)
  · -- (4) Tendsto 0 for 1/k^2
    have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hupper : Filter.Tendsto (fun N : ℕ => 2 / Real.log (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      unfold logCutoff
      exact mul_nonneg (inv_nonneg.mpr hlog_pos.le) (Finset.sum_nonneg fun k _ => sq_nonneg _)
    · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hN0 : N ≠ 0 := by omega
      have hsum_le : ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹ ^ 2) ≤ 2 := by
        have h := sum_inv_sq_le_two N
        simp only [hN0, ↓reduceIte] at h
        linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N)]
      unfold logCutoff
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hlog_pos.le)
  · -- (5) Integral vanishing for alpha > 1
    intro α hα
    have heq_fn : ∀ N : ℕ, 2 ≤ N →
        (Real.log N)⁻¹ * (∫ x in (1 : ℝ)..(N : ℝ), x ^ (-α)) =
          (1 - (N : ℝ) ^ (1 - α)) / ((α - 1) * Real.log N) := fun N hN => by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hα1 : 1 - α ≠ 0 := by linarith
      have hint : ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-α) =
          (N : ℝ) ^ (1 - α) / (1 - α) - (1 : ℝ) ^ (1 - α) / (1 - α) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x ^ (1 - α) / (1 - α)) ?_ ?_
        · intro x hx
          rw [Set.uIcc_of_le hN1] at hx
          have hxpos : 0 < x := by linarith [hx.1]
          have hd := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hxpos.ne')).div_const (1 - α)
          have hsimp : (1 - α) * x ^ (1 - α - 1) / (1 - α) = x ^ (-α) := by
            rw [mul_div_cancel_left₀ _ hα1]
            congr 1; ring
          rwa [hsimp] at hd
        · refine (ContinuousOn.rpow_const continuousOn_id fun x hx =>
            Or.inl (by linarith [hx.1] : x ≠ 0)).intervalIntegrable_of_Icc hN1
      rw [hint, Real.one_rpow]
      have hlog_ne : Real.log (N : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
      have hα_ne : α - 1 ≠ 0 := by linarith
      field_simp [hlog_ne, hα_ne, hα1]; ring
    refine ⟨heq_fn, ?_⟩
    have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hdenom_top : Filter.Tendsto (fun N : ℕ => (α - 1) * Real.log (N : ℝ))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith : 0 < α - 1) hlog_top
    have hupper : Filter.Tendsto (fun N : ℕ => 1 / ((α - 1) * Real.log (N : ℝ)))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hdenom_top
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      rw [heq_fn N hN]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hpow_le : (N : ℝ) ^ (1 - α) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
      exact div_nonneg (by linarith) (mul_nonneg (by linarith) hlog_pos.le)
    · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      rw [heq_fn N hN]
      have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hpow_nn : 0 ≤ (N : ℝ) ^ (1 - α) := Real.rpow_nonneg (Nat.cast_nonneg N) _
      exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hlog_pos.le)
  · -- (6) Dimension constants for n = 2 and n = 4 (note: 4 * (2 pi)^4 / (2 pi^2) = 32 pi^2!)
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    constructor <;> field_simp [hpi] <;> ring
