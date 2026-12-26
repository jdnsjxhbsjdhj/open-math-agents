import OMAReductions.R_oeis_a258024_R1_H1_R1

open OMA.S_oeis_a258024
open Real

-- Locate the period and bound the distance to its pole, in millionths.
-- On the positive side of tan we need a sharper bound to exclude fixed points.
private def periodIndex (x : ℕ) := x * 1000000 / 3141593

private theorem certificate :
    ∀ i : Fin 299, let x := i.val + 2
                   let k := periodIndex x
                   k * 3141593 ≤ x * 1000000 ∧ x * 1000000 < (k + 1) * 3141592 ∧
                   (2000000 * x * (x - 1) + 2000000 < (2 * k + 1) * 3141592 * (x - 1) ∨
                    (2 * k + 1) * 3141593 * 300 + 2000000 < 2000000 * x * 300) := by
  decide +kernel

-- Use tan x = 1 / tan z with z the signed distance from x to the pole
-- in its period. As in the parent reduction, |tan z| ≥ |z|.
private theorem tan_bounds_nat (x : ℕ) (hx : 2 ≤ x) (hb : x ≤ 300) :
    -300 < tan (x : ℝ) ∧ tan (x : ℝ) < x - 1 := by
  have hc := certificate ⟨x - 2, by omega⟩
  dsimp only at hc
  rw [Nat.sub_add_cancel hx] at hc
  let k := periodIndex x
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hl : (k : ℝ) * 3141593 ≤ x * 1000000 := by exact_mod_cast hc.1
  have hr : (x : ℝ) * 1000000 < (k + 1 : ℝ) * 3141592 := by exact_mod_cast hc.2.1
  have hkl := mul_le_mul_of_nonneg_left pi_gt_d6.le (Nat.cast_nonneg (α := ℝ) k)
  have hku := mul_le_mul_of_nonneg_left pi_lt_d6.le (Nat.cast_nonneg (α := ℝ) k)
  let z : ℝ := π / 2 - (x - k * π)
  have zl : -(π / 2) < z := by dsimp [z]; linarith only [hr, hkl, pi_gt_d6]
  have zr : z < π / 2 := by
    dsimp [z]
    by_cases hz : k = 0
    · simp [hz]; linarith
    · have h := mul_lt_mul_of_pos_left pi_lt_d6 (show (0 : ℝ) < k by positivity)
      linarith only [hl, h]
  have ht : tan (x : ℝ) = (tan z)⁻¹ := by
    have he : (x : ℝ) - (k : ℤ) * π = π / 2 - z := by dsimp [z]; push_cast; ring
    rw [← Real.tan_sub_int_mul_pi (x : ℝ) (k : ℤ), he, tan_pi_div_two_sub]
  rw [ht]
  rcases hc.2.2 with h | h
  · have h' : (2000000 : ℝ) * x * (x - 1) + 2000000 <
        (2 * k + 1 : ℝ) * 3141592 * (x - 1) := by
      have hR := Nat.cast_lt (α := ℝ) |>.mpr h
      push_cast [Nat.cast_sub (show 1 ≤ x by omega)] at hR
      exact hR
    have hxp : 0 < (x : ℝ) - 1 := by linarith
    have hprod : 1 < z * (x - 1) := by
      dsimp [z]
      linarith only [h', mul_le_mul_of_nonneg_right hkl hxp.le,
        mul_le_mul_of_nonneg_right pi_gt_d6.le hxp.le]
    have hz : 0 < z := pos_of_mul_pos_left (by linarith : 0 < z * (x - 1)) hxp.le
    have hp := tan_pos_of_pos_of_lt_pi_div_two hz zr
    refine ⟨by linarith [inv_pos.mpr hp], ?_⟩
    rw [← one_div, div_lt_iff₀ hp, mul_comm ((x : ℝ) - 1)]
    exact hprod.trans_le (mul_le_mul_of_nonneg_right (le_tan hz.le zr) hxp.le)
  · have h' : (2 * k + 1 : ℝ) * 3141593 * 300 + 2000000 < 2000000 * (x : ℝ) * 300 := by
      exact_mod_cast h
    have hz : 1 < 300 * (-z) := by dsimp [z]; linarith only [h', hku, pi_lt_d6]
    have hp := tan_pos_of_pos_of_lt_pi_div_two (by linarith : 0 < -z) (by linarith)
    have hb' : (tan (-z))⁻¹ < 300 := by
      rw [← one_div, div_lt_iff₀ hp]
      linarith only [hz, le_tan (by linarith : 0 ≤ -z) (by linarith)]
    have hpos := inv_pos.mpr hp
    rw [tan_neg, inv_neg] at hb' hpos
    constructor <;> linarith

private theorem tan_bounds (x : ℤ) (hx : 2 ≤ x) (hb : x ≤ 300) :
    -300 < tan (x : ℝ) ∧ tan (x : ℝ) < x - 1 := by
  lift x to ℕ using (by omega)
  simpa using tan_bounds_nat x (by omega) (by omega)

-- The strict upper bound at x ≥ 2 rules out both x and -x after flooring.
private theorem step (x : ℤ) (hx : -300 ≤ x ∧ x ≤ 300) :
    (-300 ≤ g x ∧ g x ≤ 300) ∧ (g x = x → x = 0 ∨ x = 1) := by
  have h1 : 1 < tan 1 ∧ tan 1 < 2 := by
    refine ⟨lt_tan (by norm_num) (by linarith [pi_gt_three]), ?_⟩
    have hc := one_sub_sq_div_two_lt_cos (show (1 : ℝ) ≠ 0 by norm_num)
    rw [tan_eq_sin_div_cos, div_lt_iff₀ (by linarith : 0 < cos 1)]
    linarith [sin_lt (show (0 : ℝ) < 1 by norm_num)]
  have lo : (g x : ℝ) ≤ tan (x : ℝ) := Int.floor_le _
  have hi : tan (x : ℝ) < (g x : ℝ) + 1 := Int.lt_floor_add_one _
  rcases le_or_gt 2 x with hp | hp
  · obtain ⟨a, b⟩ := tan_bounds x hp hx.2
    have hlow : (-300 : ℤ) - 1 < g x := by
      exact_mod_cast (by linarith : (-300 : ℝ) - 1 < g x)
    have hs : g x < x := by exact_mod_cast (by linarith : (g x : ℝ) < x)
    omega
  by_cases hn : x ≤ -2
  · obtain ⟨a, b⟩ := tan_bounds (-x) (by omega) (by omega)
    rw [Int.cast_neg, tan_neg] at a b
    have hhigh : g x < 300 := by exact_mod_cast (by linarith : (g x : ℝ) < 300)
    have hs : x < g x := by exact_mod_cast (by linarith : (x : ℝ) < g x)
    omega
  have h : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases h with rfl | rfl | rfl
  · have h : g (-1) = -2 := by
      apply Int.floor_eq_iff.mpr
      norm_num [tan_neg]
      constructor <;> linarith
    rw [h]; omega
  · norm_num [g]
  · have h : g 1 = 1 := by
      apply Int.floor_eq_iff.mpr
      norm_num
      constructor <;> linarith
    rw [h]; omega

theorem OMA.solution : OMA.R_oeis_a258024_R1_H1_R1.H1 := by
  intro n i hn hfix
  have trap : ∀ j : ℕ, -300 ≤ g^[j] (n : ℤ) ∧ g^[j] (n : ℤ) ≤ 300 := by
    intro j
    induction j with
    | zero => simp; omega
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (step _ ih).1
  exact (step _ (trap i)).2 hfix
