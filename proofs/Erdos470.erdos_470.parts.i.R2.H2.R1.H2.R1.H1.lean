import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1_H2_R1.H1 := by
  intro m p q E s hm hdef hep hpq hbal
  let D := 2 * m - s
  have hsD : s + D = 2 * m := by omega
  have hDpos : 0 < D := by omega
  have hs_pos : 1 ≤ s := by
    have := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr hm.ne')
    omega
  have hDpq : D * (p * q) + E = s * (p + q + 1) := by
    rw [← hsD] at hbal
    nlinarith [hbal]
  have hDp_gt_s : s < D * p := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_right q hle
    have hsp := Nat.le_mul_of_pos_left p hs_pos
    nlinarith [hDpq]
  have hDq_gt_Dp : D * p < D * q := Nat.mul_lt_mul_of_pos_left hpq hDpos
  let x := D * p - s
  let y := D * q - s
  have hsx : s + x = D * p := by omega
  have hsy : s + y = D * q := by omega
  refine ⟨D, x, y, hsD, hDpos, by omega, by omega, ?_, ⟨p, hsx⟩, ⟨q, hsy⟩, ?_, ?_⟩
  · have hxy_z : (x : ℤ) * y + (D : ℤ) * E = (s : ℤ) * (s + D) := by
      have hx_add : (x : ℤ) + s = (D : ℤ) * p := by exact_mod_cast (show x + s = D * p by omega)
      have hy_add : (y : ℤ) + s = (D : ℤ) * q := by exact_mod_cast (show y + s = D * q by omega)
      have hx_z : (x : ℤ) = (D : ℤ) * p - s := by linarith
      have hy_z : (y : ℤ) = (D : ℤ) * q - s := by linarith
      have hDpq_z : (D : ℤ) * ((p : ℤ) * q) + E = (s : ℤ) * (p + q + 1) := by exact_mod_cast hDpq
      rw [hx_z, hy_z]
      linear_combination (D : ℤ) * hDpq_z
    exact_mod_cast hxy_z
  · rw [hsx, Nat.mul_div_cancel_left p hDpos]
  · rw [hsy, Nat.mul_div_cancel_left q hDpos]
