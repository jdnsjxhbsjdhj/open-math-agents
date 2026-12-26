import OMAStatements.S_mo_335709
import Mathlib.Tactic.NormNum

open Filter MeasureTheory Real
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_335709.main := by
  intro Ω _ P _ Z f B a T L M ν ε hL hZ hLip hB hn hν hε hi u r
  have bound (n : ℕ) (x t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      |u n x t - f (x-a*t)| ≤ r n := by
    let d := sqrt (2*ν n*t)
    let D := sqrt (2*ν n*T)
    let y := x-a*t
    let g := fun ω => f (y + d * Z ω)
    have hd : d ≤ D := sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht.2
      (mul_nonneg (by norm_num) (hn n)))
    have hh : |(∫ ω, g ω ∂P) - f y| ≤ L * D * ∫ ω, |Z ω| ∂P := by
      have eq : (∫ _ : Ω, f y ∂P) = f y := by simp
      have ig : Integrable g P := hi n t ht x
      rw [← integral_const_mul]
      calc
        _ = ‖∫ ω, g ω - f y ∂P‖ := by
          rw [integral_sub ig (integrable_const _), eq, Real.norm_eq_abs]
        _ ≤ _ := (norm_integral_le_integral_norm _).trans (by
          apply integral_mono (ig.sub (integrable_const (f y))).norm (hZ.abs.const_mul _)
          intro ω
          change ‖f (y + d * Z ω) - f y‖ ≤ L * D * |Z ω|
          rw [Real.norm_eq_abs]
          apply (hLip _ _).trans
          rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (show 0 ≤ d from sqrt_nonneg _),
            ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hL) (abs_nonneg _))
    change |(∫ ω, g ω ∂P) + ε n * B t - f y| ≤ L * D * (∫ ω, |Z ω| ∂P) + |ε n| * M
    rw [add_sub_right_comm]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add hh (mul_le_mul_of_nonneg_left (hB t ht) (abs_nonneg _))
  refine ⟨bound, ?_⟩
  have hr : Tendsto r atTop (𝓝 0) := by
    have hs := (((hν.const_mul 2).mul_const T).sqrt.const_mul L).mul_const (∫ ω, |Z ω| ∂P)
    simpa [r] using hs.add (hε.abs.mul_const M)
  intro δ hδ
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with n en x t ht
  exact (bound n x t ht).trans_lt en
