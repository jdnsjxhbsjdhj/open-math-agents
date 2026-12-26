import OMAReductions.R_oeis_a354803_R2_H1_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open Filter Real
open scoped Topology

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a354803_R2_H1_R1.H2 := by
  have hsmall : ∀ᶠ n : ℕ in atTop, Real.log ((n : ℝ) + 1) ≤ (n : ℝ) / 4 := by
    have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (show Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop from
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have he := (tendsto_order.1 ht).2 (1/4 : ℝ) (by norm_num)
    filter_upwards [he, eventually_ge_atTop 1] with n hn hn1
    simp only [Function.comp_apply, pow_one, one_mul] at hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have : Real.log ((n : ℝ) + 1) / (n : ℝ) < 1/4 := by
      simpa using hn
    have := (div_lt_iff₀ hp).1 this
    linarith
  have hu := (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num))
  have hu' : ∀ᶠ n : ℕ in atTop, ( (2*n).primeCounting : ℝ) ≤
      (Real.log 4 + 1) * (2*n : ℕ) / Real.log (2*n : ℕ) := by
    have ht : Tendsto (fun n : ℕ => (2 : ℝ) * n) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually hu] with n hn
    simpa only [show (2:ℝ) * n = ((2*n : ℕ) : ℝ) by norm_cast,
      Nat.floor_natCast] using hn
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hsmall.and (hu'.and (eventually_ge_atTop 2)))
  refine ⟨32, by decide, L, ?_⟩
  intro n hn
  obtain ⟨hs,huN,hn2⟩ := hL n hn
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos hnR
  have hl2 : Real.log (n : ℝ) ≤ Real.log ((2*n : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show n ≤ 2*n by omega))
  have hlow := Chebyshev.pi_ge n
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4:ℝ)=2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith
  have hlo : (n : ℝ) / 4 ≤ (n.primeCounting : ℝ) * Real.log n := by
    have := (div_le_iff₀ hl).1 hlow
    have : (n : ℝ) * Real.log 2 ≥ (n : ℝ) / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hlog2 (show (0:ℝ) ≤ n by positivity)]
    linarith
  have hhi : (((2*n).primeCounting : ℕ) : ℝ) * Real.log (n : ℝ) ≤ 6*n := by
    have hl' : 0 < Real.log (((2*n : ℕ)) : ℝ) := hl.trans_le hl2
    have hh := (le_div_iff₀ hl').1 huN
    push_cast at hh
    have := mul_le_mul_of_nonneg_left hl2
      (show (0:ℝ) ≤ (2*n).primeCounting by positivity)
    have hmul := mul_le_mul_of_nonneg_right (show Real.log 4 + 1 ≤ 3 by linarith) (show (0:ℝ) ≤ 2*n by positivity)
    push_cast at this
    linarith
  have hresult : ((2*n).primeCounting : ℝ) ≤ 32 * n.primeCounting := by
    by_contra! hh
    have hm := mul_lt_mul_of_pos_right hh hl
    nlinarith
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  exact_mod_cast hresult

