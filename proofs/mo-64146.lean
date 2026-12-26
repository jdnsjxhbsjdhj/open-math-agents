import OMAStatements.S_mo_64146

open OMA.S_mo_64146
open PowerSeries

namespace OMA.P64146

theorem hP : oddGen * (1 - X ^ 2) = (X ^ 3 : PowerSeries ℚ) := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_X_pow, oddGen, coeff_mk, coeff_mk]
  split_ifs <;> (try norm_num) <;> omega

theorem hfac : (1 - X ^ 2 - X ^ 3 : PowerSeries ℚ) = (1 - oddGen) * (1 - X ^ 2) := by
  linear_combination hP

theorem c1 : constantCoeff (1 - oddGen) ≠ 0 := by
  rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, oddGen, coeff_mk]
  norm_num

theorem c2 : constantCoeff (1 - X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  simp

noncomputable def Zs : PowerSeries ℚ := (1 - oddGen)⁻¹ * (1 - X ^ 2)⁻¹

theorem hZ : Zs * (1 - X ^ 2 - X ^ 3) = 1 := by
  rw [hfac, Zs]
  calc (1 - oddGen)⁻¹ * (1 - X ^ 2)⁻¹ * ((1 - oddGen) * (1 - X ^ 2))
      = ((1 - oddGen)⁻¹ * (1 - oddGen)) * ((1 - X ^ 2)⁻¹ * (1 - X ^ 2)) := by ring
    _ = 1 := by rw [PowerSeries.inv_mul_cancel _ c1, PowerSeries.inv_mul_cancel _ c2, one_mul]

theorem hinv : (1 - oddGen)⁻¹ * (1 - X ^ 2)⁻¹ = (1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹ := by
  have hc : constantCoeff (1 - X ^ 2 - X ^ 3 : PowerSeries ℚ) ≠ 0 := by simp
  have h := hZ
  rw [Zs] at h
  calc (1 - oddGen)⁻¹ * (1 - X ^ 2)⁻¹
      = (1 - oddGen)⁻¹ * (1 - X ^ 2)⁻¹ * ((1 - X ^ 2 - X ^ 3) * (1 - X ^ 2 - X ^ 3)⁻¹) := by
        rw [PowerSeries.mul_inv_cancel _ hc, mul_one]
    _ = ((1 - oddGen)⁻¹ * (1 - X ^ 2)⁻¹ * (1 - X ^ 2 - X ^ 3)) * (1 - X ^ 2 - X ^ 3)⁻¹ := by ring
    _ = (1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹ := by rw [h, one_mul]

theorem hc (m : ℕ) :
    coeff m Zs - (if 2 ≤ m then coeff (m - 2) Zs else 0) - (if 3 ≤ m then coeff (m - 3) Zs else 0) =
      if m = 0 then 1 else 0 := by
  have h := congrArg (coeff m) hZ
  rwa [mul_sub, mul_sub, mul_one, map_sub, map_sub, coeff_mul_X_pow', coeff_mul_X_pow', coeff_one] at h

theorem coeffZ : ∀ n : ℕ, coeff n Zs = (zag n : ℚ)
  | 0 => by
    have h := hc 0
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl] at h
    simp only [zag, Nat.cast_one]
    linarith
  | 1 => by
    have h := hc 1
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h
    simp only [zag, Nat.cast_zero]
    linarith
  | 2 => by
    have h := hc 2
    have h0 := coeffZ 0
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), show (2 : ℕ) - 2 = 0 from rfl,
      sub_zero] at h
    simp only [zag, Nat.cast_one] at h0 ⊢
    linarith
  | n + 3 => by
    have h := hc (n + 3)
    have ha := coeffZ (n + 1)
    have hb := coeffZ n
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)] at h
    rw [show n + 3 - 2 = n + 1 by omega, show n + 3 - 3 = n by omega] at h
    simp only [zag, Nat.cast_add]
    linarith

end OMA.P64146

open OMA.P64146

theorem OMA.solution : type_of% @OMA.S_mo_64146.main :=
  ⟨hP, hinv, coeffZ⟩
