import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1
import Mathlib

/-! A logarithmic lower bound excludes the low phases. -/

-- Credit: @bigdegenenergy

open Arxiv.«2607.05739» Set

private theorem log_le_arctan {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.log (1+x) ≤ Real.arctan x := by
  let f (y : ℝ) := Real.arctan y - Real.log (1+y)
  have deriv_f (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      HasDerivAt f (1/(1+y^2)-(1+y)⁻¹) y := by
    have hlog := (Real.hasDerivAt_log (show 1+y ≠ 0 by linarith only [hy.1])).comp y
      ((hasDerivAt_id y).const_add 1)
    have hlog' : HasDerivAt (fun z : ℝ => Real.log (1+z)) ((1+y)⁻¹) y := by
      simpa only [Function.comp_def, id_eq, mul_one] using hlog
    exact (Real.hasDerivAt_arctan y).sub hlog'
  have mono : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun y hy => (deriv_f y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (deriv_f y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' := interior_subset hy
      rw [(deriv_f y hy').deriv, sub_nonneg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by
        nlinarith only [mul_nonneg hy'.1 (sub_nonneg.mpr hy'.2)])
  have h := mono (by norm_num : (0:ℝ) ∈ Icc 0 1) ⟨hx,hx1⟩ hx
  simpa [f] using h

private theorem log_bound (n : ℕ) : Real.log ((n:ℝ)+1) ≤ angleSum n := by
  induction n with
  | zero => simp [angleSum]
  | succ n ih =>
    have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
    have hrec : (1:ℝ)/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hc := log_le_arctan (x:=1/((n:ℝ)+1)) (by positivity) hrec
    unfold angleSum at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1), Nat.cast_succ]
    calc
      Real.log ((n:ℝ)+1+1) =
          Real.log ((n:ℝ)+1) + Real.log (1+1/((n:ℝ)+1)) := by
        rw [← Real.log_mul hn.ne' (by positivity)]
        congr 1
        field_simp
      _ ≤ _ := add_le_add ih hc

theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1.H1 := by
  intro n k hn hk
  have hn' : (2:ℝ)^96 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := Real.log_le_log (show (0:ℝ)<2^96 by positivity) (show (2:ℝ)^96 ≤ (n:ℝ)+1 by linarith)
  rw [Real.log_pow] at h
  have hk' : (k:ℝ) ≤ 21 := by exact_mod_cast hk
  have hphase := mul_le_mul_of_nonneg_right hk' Real.pi_pos.le
  have hlo : (1/2:ℝ) < angleSum n - (k:ℝ)*Real.pi := by
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h, log_bound n, hphase, Real.log_two_gt_d9, Real.pi_lt_d4]
  exact hlo.trans_le (le_abs_self _)
