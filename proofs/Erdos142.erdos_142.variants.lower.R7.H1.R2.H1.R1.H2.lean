import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1
import Mathlib
open Filter
open Real

/-!
# Summability of j exp(-c (log(j + 1))^a) for a > 1

the series Σ_j j exp(-c (log(j + 1))^a) converges. Elementary.

Proof. (log(j + 1))^(a-1) tends to infinity, so eventually c (log(j + 1))^a ≥ 3 log(j + 1), that
is exp(-c (log(j + 1))^a) ≤ (j + 1)^(-3); then the term is at most (j + 1)^(-2), which is
summable.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1.H2 := by
  intro c a hc ha
  have hlog : Filter.Tendsto (fun j : ℕ => log ((j : ℝ) + 1)) atTop atTop :=
    tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hpow : Filter.Tendsto (fun j : ℕ => log ((j : ℝ) + 1) ^ (a - 1))
      atTop atTop := (tendsto_rpow_atTop (by linarith)).comp hlog
  have hs : Summable (fun j : ℕ => ((((j : ℝ)) + 1) ^ 2)⁻¹) := by
    have h := (summable_nat_add_iff 1).2
      (summable_nat_pow_inv.2 (by norm_num : 1 < 2))
    exact h.congr (fun j => by push_cast; rfl)
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [hpow.eventually (eventually_ge_atTop (3 / c)),
    hlog.eventually (eventually_gt_atTop 0)] with j hj hL
  obtain ⟨L, hLdef⟩ : ∃ L, L = log ((j : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hLdef] at hj hL ⊢
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have e4 : log (((j : ℝ) + 1) ^ 3) = 3 * L := by
    rw [log_pow, hLdef]
    norm_num
  have e3 : ((((j : ℝ)) + 1) ^ 3)⁻¹ = exp (-(3 * L)) := by
    rw [← e4, exp_neg, exp_log (by positivity)]
  have h2 : 3 ≤ c * L ^ (a - 1) := by
    have h := mul_le_mul_of_nonneg_left hj hc.le
    have e5 : c * (3 / c) = 3 := by field_simp
    linarith
  have e : L ^ a = L ^ (a - 1) * L := by
    have h := rpow_add_one hL.ne' (a - 1)
    rwa [sub_add_cancel] at h
  have hexp : exp (-c * L ^ a) ≤ ((((j : ℝ)) + 1) ^ 3)⁻¹ := by
    rw [e3]
    apply exp_le_exp.2
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right h2 hL.le]
  rw [norm_of_nonneg (mul_nonneg (Nat.cast_nonneg j) (exp_pos _).le)]
  calc (j : ℝ) * exp (-c * L ^ a)
      ≤ ((j : ℝ) + 1) * ((((j : ℝ)) + 1) ^ 3)⁻¹ :=
        mul_le_mul (by linarith) hexp (exp_pos _).le (by positivity)
    _ = ((((j : ℝ)) + 1) ^ 2)⁻¹ := by field_simp
