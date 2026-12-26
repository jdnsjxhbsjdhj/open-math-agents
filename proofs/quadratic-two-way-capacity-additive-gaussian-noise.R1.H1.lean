import OMAReductions.R_quadratic_two_way_capacity_additive_gaussian_noise_R1
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Credit: @manolosake
Choose the first strictly smaller dyadic margin. The factor four in the
denominator of the block yield and the factor four from rounding are both
charged. All divisions are in the reals before embedding the rate.
-/

theorem OMA.solution : OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R1.H1 := by
  intro Q C N hC mono grid δ hδ hδ1 hsmall
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hN : 0 < r ^ N := pow_pos hr N
  obtain ⟨m, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hδ hN) ((div_le_one hN).2 hsmall) hr hr1
  have lo := (lt_div_iff₀ hN).1 hlo
  have hi := (div_le_iff₀ hN).1 hhi
  let k := m + 1 + N
  have hk : N ≤ k := Nat.le_add_left N (m + 1)
  have hl : r ^ k < δ := by
    dsimp [k]
    rw [pow_add]
    exact lo
  have hu : δ ≤ 2 * r ^ k := by
    dsimp [k]
    rw [pow_add, pow_succ]
    calc
      δ ≤ r ^ m * r ^ N := hi
      _ = 2 * (r ^ m * r * r ^ N) := by dsimp [r]; ring
  obtain ⟨n, hn, cost, yieldRate⟩ := grid k hk
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have sq : δ ^ 2 ≤ 4 * (r ^ k) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ 2 * r ^ k + δ by linarith only [hu, hδ])]
  have rate : 1 / (16 * C) * δ ^ 2 ≤ 1 / (4 * (n : ℝ)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos (by norm_num) hC)
      (mul_pos (by norm_num) hn')]
    change (n : ℝ) * (r ^ k) ^ 2 ≤ C at cost
    linarith only [mul_le_mul_of_nonneg_left sq hn'.le, cost]
  exact (ENNReal.ofReal_le_ofReal rate).trans
    (yieldRate.trans (mono _ δ (pow_pos hr k) hl.le hδ1))
