import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of `OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1.H2`:
`∀ x : ℝ, 250000000 ≤ x → x ≤ 10 ^ 19 → |Chebyshev.theta x - x| ≤ (195 / 100 : ℝ) * Real.sqrt x`.

Using Mathlib's Costa-Pereira inequality
`Chebyshev.psi x - Chebyshev.theta x ≤ Chebyshev.psi (x ^ (2 : ℝ)⁻¹) + Chebyshev.psi (x ^ (3 : ℝ)⁻¹) + Chebyshev.psi (x ^ (5 : ℝ)⁻¹)`
together with `Chebyshev.theta_le_psi`, we reduce the target bound on `theta` to three clean bounds on `psi`:
- `H1`: Finite upper bound `Chebyshev.psi t ≤ (102 / 100 : ℝ) * t + 5` for `0 ≤ t ≤ 2200000`.
- `H2`: Intermediate Buthe bound `|Chebyshev.psi x - x| ≤ (88 / 100 : ℝ) * Real.sqrt x` for `1780000 ≤ x ≤ 3200000000000`.
- `H3`: Upper Buthe bound `|Chebyshev.psi x - x| ≤ (94 / 100 : ℝ) * Real.sqrt x` for `3200000000000 ≤ x ≤ 10 ^ 19`.
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1

open Real Chebyshev

private lemma rpow_inv_le_of_le_pow {x b : ℝ} {n : ℕ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hn : 0 < n)
    (h : x ≤ b ^ n) : x ^ (n : ℝ)⁻¹ ≤ b := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 := Real.rpow_le_rpow hx h (inv_nonneg.mpr hnR.le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb, mul_inv_cancel₀ hnR.ne', Real.rpow_one] at h1
  exact h1

private lemma le_rpow_inv_of_pow_le {x a : ℝ} {n : ℕ} (ha : 0 ≤ a) (hn : 0 < n)
    (h : a ^ n ≤ x) : a ≤ x ^ (n : ℝ)⁻¹ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 := Real.rpow_le_rpow (pow_nonneg ha n) h (inv_nonneg.mpr hnR.le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_inv_cancel₀ hnR.ne', Real.rpow_one] at h1
  exact h1

private lemma rpow_third_le_div_sqrt {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : c ^ 6 ≤ x) :
    x ^ (3 : ℝ)⁻¹ ≤ sqrt x / c := by
  have hinv : c ≤ x ^ (6 : ℝ)⁻¹ := le_rpow_inv_of_pow_le hc.le (by decide) h
  have hmul : x ^ (3 : ℝ)⁻¹ * x ^ (6 : ℝ)⁻¹ = sqrt x := by
    rw [← Real.rpow_add hx, sqrt_eq_rpow]
    congr 1
    norm_num
  rw [le_div_iff₀ hc]
  calc
    x ^ (3 : ℝ)⁻¹ * c ≤ x ^ (3 : ℝ)⁻¹ * x ^ (6 : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hx.le _)
    _ = sqrt x := hmul

private lemma rpow_fifth_le_div_sqrt {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : c ^ 10 ≤ x ^ 3) :
    x ^ (5 : ℝ)⁻¹ ≤ sqrt x / c := by
  have hc10 : c ≤ x ^ ((3 : ℝ) / 10) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg hc.le 10) h (by norm_num : (0 : ℝ) ≤ (10 : ℝ)⁻¹)
    rw [← Real.rpow_natCast c 10, ← Real.rpow_mul hc.le] at h1
    rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx.le] at h1
    norm_num at h1
    exact h1
  have hmul : x ^ (5 : ℝ)⁻¹ * x ^ ((3 : ℝ) / 10) = sqrt x := by
    rw [← Real.rpow_add hx, sqrt_eq_rpow]
    congr 1
    norm_num
  rw [le_div_iff₀ hc]
  calc
    x ^ (5 : ℝ)⁻¹ * c ≤ x ^ (5 : ℝ)⁻¹ * x ^ ((3 : ℝ) / 10) :=
      mul_le_mul_of_nonneg_left hc10 (Real.rpow_nonneg hx.le _)
    _ = sqrt x := hmul

private lemma sqrt_sqrt_le_div_sqrt {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : c ^ 4 ≤ x) :
    sqrt (sqrt x) ≤ sqrt x / c := by
  have h4 : c ≤ sqrt (sqrt x) := by
    have h2 : c ^ 2 ≤ sqrt x := Real.le_sqrt_of_sq_le (by nlinarith [h])
    exact Real.le_sqrt_of_sq_le h2
  rw [le_div_iff₀ hc]
  calc
    sqrt (sqrt x) * c ≤ sqrt (sqrt x) * sqrt (sqrt x) :=
      mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)
    _ = sqrt x := Real.mul_self_sqrt (Real.sqrt_nonneg x)

private lemma rpow_two_inv_eq_sqrt {x : ℝ} : x ^ (2 : ℝ)⁻¹ = sqrt x := by
  rw [sqrt_eq_rpow, one_div]

-- Finite small-range upper bound on Chebyshev.psi covering x^(1/3), x^(1/5), and lower x^(1/2).
def H1 : Prop := ∀ t : ℝ, 0 ≤ t → t ≤ 2200000 →
  psi t ≤ (102 / 100 : ℝ) * t + 5

-- Intermediate Buthe bound (Math. Comp. 87, 2018) on [1780000, 3.2 * 10^12].
def H2 : Prop := ∀ x : ℝ, 1780000 ≤ x → x ≤ 3200000000000 →
  |psi x - x| ≤ (88 / 100 : ℝ) * sqrt x

-- Upper Buthe bound (Math. Comp. 87, 2018, Theorem 2(a)) on [3.2 * 10^12, 10^19].
def H3 : Prop := ∀ x : ℝ, 3200000000000 ≤ x → x ≤ 10 ^ 19 →
  |psi x - x| ≤ (94 / 100 : ℝ) * sqrt x

theorem main : H1 → H2 → H3 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 x hlo hhi
  have hxpos : 0 < x := by linarith
  have hxnn : 0 ≤ x := hxpos.le
  have hsq_pos : 0 < sqrt x := Real.sqrt_pos.mpr hxpos
  have hcp := psi_sub_theta_le_psi_add_psi_add_psi x
  rw [rpow_two_inv_eq_sqrt] at hcp
  have hx3_nn : 0 ≤ x ^ (3 : ℝ)⁻¹ := Real.rpow_nonneg hxnn _
  have hx5_nn : 0 ≤ x ^ (5 : ℝ)⁻¹ := Real.rpow_nonneg hxnn _
  have hx3_le : x ^ (3 : ℝ)⁻¹ ≤ 2200000 :=
    rpow_inv_le_of_le_pow hxnn (by norm_num) (by decide) (hhi.trans (by norm_num))
  have hx5_le : x ^ (5 : ℝ)⁻¹ ≤ 2200000 :=
    rpow_inv_le_of_le_pow hxnn (by norm_num) (by decide) (hhi.trans (by norm_num))
  have hpsi3 : psi (x ^ (3 : ℝ)⁻¹) ≤ (102 / 100 : ℝ) * x ^ (3 : ℝ)⁻¹ + 5 :=
    h1 (x ^ (3 : ℝ)⁻¹) hx3_nn hx3_le
  have hpsi5 : psi (x ^ (5 : ℝ)⁻¹) ≤ (102 / 100 : ℝ) * x ^ (5 : ℝ)⁻¹ + 5 :=
    h1 (x ^ (5 : ℝ)⁻¹) hx5_nn hx5_le
  by_cases hmid : x ≤ 3200000000000
  · have hpsi_x := abs_le.mp (h2 x (by linarith) hmid)
    have hupper : theta x - x ≤ (195 / 100 : ℝ) * sqrt x := by
      have ht := theta_le_psi x
      linarith [hpsi_x.2, hsq_pos]
    have hsq_le : sqrt x ≤ 2200000 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, hmid.trans (by norm_num)⟩
    have hpsi2 : psi (sqrt x) ≤ (102 / 100 : ℝ) * sqrt x + 5 :=
      h1 (sqrt x) hsq_pos.le hsq_le
    have hsq_ge : (15811 : ℝ) ≤ sqrt x := Real.le_sqrt_of_sq_le (by linarith)
    have hx3_bd : x ^ (3 : ℝ)⁻¹ ≤ sqrt x / 25 :=
      rpow_third_le_div_sqrt hxpos (by norm_num) (by linarith)
    have hx5_bd : x ^ (5 : ℝ)⁻¹ ≤ sqrt x / 320 :=
      rpow_fifth_le_div_sqrt hxpos (by norm_num)
        (calc (320 : ℝ) ^ 10 ≤ (250000000 : ℝ) ^ 3 := by norm_num
          _ ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hlo 3)
    have hlower : -((195 / 100 : ℝ) * sqrt x) ≤ theta x - x := by
      linarith [hpsi_x.1, hcp, hpsi2, hpsi3, hpsi5, hx3_bd, hx5_bd, hsq_ge]
    exact abs_le.mpr ⟨hlower, hupper⟩
  · have hge : (3200000000000 : ℝ) ≤ x := le_of_not_ge hmid
    have hpsi_x := abs_le.mp (h3 x hge hhi)
    have hupper : theta x - x ≤ (195 / 100 : ℝ) * sqrt x := by
      have ht := theta_le_psi x
      linarith [hpsi_x.2, hsq_pos]
    have hsq_ge1 : (1780000 : ℝ) ≤ sqrt x := Real.le_sqrt_of_sq_le (by linarith)
    have hsq_le1 : sqrt x ≤ 3200000000000 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, hhi.trans (by norm_num)⟩
    have hpsi2_abs := abs_le.mp (h2 (sqrt x) hsq_ge1 hsq_le1)
    have hpsi2 : psi (sqrt x) ≤ sqrt x + (88 / 100 : ℝ) * sqrt (sqrt x) := by
      linarith [hpsi2_abs.2]
    have hsq_ge2 : (1788854 : ℝ) ≤ sqrt x := Real.le_sqrt_of_sq_le (by linarith)
    have hsq4_bd : sqrt (sqrt x) ≤ sqrt x / 1337 :=
      sqrt_sqrt_le_div_sqrt hxpos (by norm_num) (by linarith)
    have hx3_bd : x ^ (3 : ℝ)⁻¹ ≤ sqrt x / 121 :=
      rpow_third_le_div_sqrt hxpos (by norm_num) (by linarith)
    have hx5_bd : x ^ (5 : ℝ)⁻¹ ≤ sqrt x / 5500 :=
      rpow_fifth_le_div_sqrt hxpos (by norm_num)
        (calc (5500 : ℝ) ^ 10 ≤ (3200000000000 : ℝ) ^ 3 := by norm_num
          _ ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3)
    have hlower : -((195 / 100 : ℝ) * sqrt x) ≤ theta x - x := by
      linarith [hpsi_x.1, hcp, hpsi2, hpsi3, hpsi5, hsq4_bd, hx3_bd, hx5_bd, hsq_ge2]
    exact abs_le.mpr ⟨hlower, hupper⟩

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1
