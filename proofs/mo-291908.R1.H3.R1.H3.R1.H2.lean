import OMAReductions.R_mo_291908_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_291908_R1_H3_R1_H3_R1_H2

private lemma nth_prime_ge_succ (m : ℕ) : m + 1 ≤ Nat.nth Nat.Prime m := by
  induction m with
  | zero =>
    have hp : (Nat.nth Nat.Prime 0).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOf_prime 0
    have h2 : 2 ≤ Nat.nth Nat.Prime 0 := hp.two_le
    omega
  | succ m ih =>
    have hlt : Nat.nth Nat.Prime m < Nat.nth Nat.Prime (m + 1) :=
      Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self m)
    omega

private lemma factorial_eq_prod_range_succ (s : ℕ) :
    Nat.factorial s = ∏ i ∈ Finset.range s, (i + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.factorial_succ, Finset.prod_range_succ, ih, mul_comm]

private lemma factorial_sq_le_prod_nth_prime_sq (w s : ℕ) :
    (Nat.factorial s) ^ 2 ≤
      ∏ i ∈ Finset.range s, (Nat.nth Nat.Prime (Nat.primeCounting w + i)) ^ 2 := by
  rw [factorial_eq_prod_range_succ, ← Finset.prod_pow]
  refine Finset.prod_le_prod' fun i _ => ?_
  have hle : i + 1 ≤ Nat.nth Nat.Prime (Nat.primeCounting w + i) := by
    have h1 := nth_prime_ge_succ (Nat.primeCounting w + i)
    omega
  exact Nat.pow_le_pow_left hle 2

private lemma factorial_rpow_ge {s : ℕ} (hs : 2 ≤ s) {β : ℝ} (hβ : 0 < β) :
    Real.exp (β * ((s : ℝ) * Real.log (s : ℝ) - (s : ℝ))) ≤ (Nat.factorial s : ℝ) ^ β := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hfact_pos : (0 : ℝ) < (Nat.factorial s : ℝ) := by
    exact_mod_cast Nat.factorial_pos s
  have hpow : (s : ℝ) ^ s / (Nat.factorial s : ℝ) ≤ Real.exp (s : ℝ) :=
    Real.pow_div_factorial_le_exp (s : ℝ) (le_of_lt hs_pos) s
  have hdiv : (s : ℝ) ^ s / Real.exp (s : ℝ) ≤ (Nat.factorial s : ℝ) := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hfact_pos] at hpow
    linarith
  have hlog : (s : ℝ) * Real.log (s : ℝ) - (s : ℝ) ≤ Real.log (Nat.factorial s : ℝ) := by
    have h1 := Real.log_le_log (div_pos (pow_pos hs_pos s) (Real.exp_pos _)) hdiv
    rw [Real.log_div (ne_of_gt (pow_pos hs_pos s)) (ne_of_gt (Real.exp_pos _)),
      Real.log_pow, Real.log_exp] at h1
    exact h1
  have hmul : β * ((s : ℝ) * Real.log (s : ℝ) - (s : ℝ)) ≤ β * Real.log (Nat.factorial s : ℝ) :=
    mul_le_mul_of_nonneg_left hlog (le_of_lt hβ)
  have hrpow : (Nat.factorial s : ℝ) ^ β = Real.exp (Real.log (Nat.factorial s : ℝ) * β) :=
    Real.rpow_def_of_pos hfact_pos β
  rw [hrpow, mul_comm (Real.log (Nat.factorial s : ℝ)) β]
  exact Real.exp_le_exp.mpr hmul

private lemma main_bound (α : ℝ) (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2) (w : ℕ) :
    ∃ S₀ : ℕ, 2 ≤ S₀ ∧ ∀ s : ℕ, S₀ ≤ s →
      Real.exp ((1 + α / 2) * (s : ℝ) * Real.log (s : ℝ)) ≤
        (((∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2) *
          ∏ i ∈ Finset.range s, (Nat.nth Nat.Prime (Nat.primeCounting w + i)) ^ 2 : ℕ) : ℝ) /
        ((Nat.factorial s : ℝ) ^ (1 - α)) := by
  let S₀ : ℕ := max 2 (Nat.ceil (Real.exp (2 * (1 + α) / α)))
  refine ⟨S₀, le_max_left _ _, fun s hs => ?_⟩
  have hs2 : 2 ≤ s := le_trans (le_max_left _ _) hs
  have hs_ceil : Nat.ceil (Real.exp (2 * (1 + α) / α)) ≤ s := le_trans (le_max_right _ _) hs
  have hs_exp : Real.exp (2 * (1 + α) / α) ≤ (s : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hs_ceil)
  have hlog_ge : 2 * (1 + α) / α ≤ Real.log (s : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hs_exp
    rwa [Real.log_exp] at h
  have halpha_log : 1 + α ≤ (α / 2) * Real.log (s : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlog_ge (by linarith : (0 : ℝ) ≤ α / 2)
    have hsimp : (α / 2) * (2 * (1 + α) / α) = 1 + α := by
      field_simp [ne_of_gt hα_pos]
    linarith
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hscale : (1 + α) * (s : ℝ) ≤ (α / 2) * Real.log (s : ℝ) * (s : ℝ) :=
    mul_le_mul_of_nonneg_right halpha_log hs_nn
  have hexp_arg : (1 + α / 2) * (s : ℝ) * Real.log (s : ℝ) ≤
      (1 + α) * ((s : ℝ) * Real.log (s : ℝ) - (s : ℝ)) := by
    nlinarith
  have hstep1 : Real.exp ((1 + α / 2) * (s : ℝ) * Real.log (s : ℝ)) ≤
      (Nat.factorial s : ℝ) ^ (1 + α) :=
    le_trans (Real.exp_le_exp.mpr hexp_arg) (factorial_rpow_ge hs2 (by linarith))
  have hQ_pos : 1 ≤ ∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2 := by
    refine Nat.one_le_iff_ne_zero.mpr (ne_of_gt ?_)
    refine Finset.prod_pos fun p hp => ?_
    exact pow_pos (Finset.mem_filter.mp hp).2.pos 2
  have hnat_le : (Nat.factorial s) ^ 2 ≤
      (∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2) *
        ∏ i ∈ Finset.range s, (Nat.nth Nat.Prime (Nat.primeCounting w + i)) ^ 2 := by
    calc (Nat.factorial s) ^ 2
        = 1 * (Nat.factorial s) ^ 2 := (one_mul _).symm
      _ ≤ (∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2) *
          ∏ i ∈ Finset.range s, (Nat.nth Nat.Prime (Nat.primeCounting w + i)) ^ 2 :=
        Nat.mul_le_mul hQ_pos (factorial_sq_le_prod_nth_prime_sq w s)
  have hreal_le : ((Nat.factorial s : ℝ) ^ (2 : ℕ)) ≤
      (((∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2) *
        ∏ i ∈ Finset.range s, (Nat.nth Nat.Prime (Nat.primeCounting w + i)) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat_le
  have hfact_pos : (0 : ℝ) < (Nat.factorial s : ℝ) := by
    exact_mod_cast Nat.factorial_pos s
  have hdenom_pos : (0 : ℝ) < (Nat.factorial s : ℝ) ^ (1 - α) :=
    Real.rpow_pos_of_pos hfact_pos (1 - α)
  have hstep2 : (Nat.factorial s : ℝ) ^ (1 + α) ≤
      (((∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2) *
        ∏ i ∈ Finset.range s, (Nat.nth Nat.Prime (Nat.primeCounting w + i)) ^ 2 : ℕ) : ℝ) /
      ((Nat.factorial s : ℝ) ^ (1 - α)) := by
    rw [le_div_iff₀ hdenom_pos]
    have hmul_eq : (Nat.factorial s : ℝ) ^ (1 + α) * (Nat.factorial s : ℝ) ^ (1 - α) =
        (Nat.factorial s : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_add hfact_pos]
      have h2 : (1 + α) + (1 - α) = (2 : ℝ) := by ring
      rw [h2, Real.rpow_two]
    rw [hmul_eq]
    exact hreal_le
  exact le_trans hstep1 hstep2

end OMA.P_mo_291908_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_291908_R1_H3_R1_H3_R1.H2 := by
  intro α hα_pos hα_le w _
  exact OMA.P_mo_291908_R1_H3_R1_H3_R1_H2.main_bound α hα_pos hα_le w
