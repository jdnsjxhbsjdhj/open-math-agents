import OMAStatements.S_mo_346158
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open scoped BigOperators Topology Nat
open Complex Real Filter Topology Set

namespace MO346158Proof

open OMA.S_mo_346158

/-! ### Section 1: Elementary product, Gamma, and Zeta bounds -/

private lemma zeta_eq_tsum_nat_succ {w : ℂ} (hw : 1 < w.re) :
    riemannZeta w = ∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ w := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
  refine tsum_congr fun n => ?_
  push_cast
  rfl

private lemma prod_ratio_le_pow (M k : ℕ) :
    (∏ j ∈ Finset.range k, ((M + j + 1 : ℝ) / (j + 1 : ℝ))) ≤ ((k + 1 : ℝ)) ^ M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hstep : ((k + 1 : ℝ) ^ M) * ((M + k + 1 : ℝ) / (k + 1 : ℝ)) ≤ ((k + 2 : ℝ)) ^ M := by
      cases M with
      | zero =>
        simp only [Nat.cast_zero, zero_add, pow_zero, one_mul]
        rw [div_self hk1.ne']
      | succ m =>
        have hpos_div : (0 : ℝ) ≤ 1 / (k + 1 : ℝ) := by positivity
        have hbern :
            1 + ((m + 1 : ℕ) : ℝ) * (1 / (k + 1 : ℝ)) ≤
              (1 + 1 / (k + 1 : ℝ)) ^ (m + 1) :=
          one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / (k + 1 : ℝ)) (m + 1)
        have hmul := mul_le_mul_of_nonneg_left hbern (pow_nonneg hk1.le (m + 1))
        have h1 :
            ((k + 1 : ℝ) ^ (m + 1)) * (1 + 1 / (k + 1 : ℝ)) ^ (m + 1) =
              ((k + 2 : ℝ)) ^ (m + 1) := by
          rw [← mul_pow]
          congr 1
          field_simp [hk1.ne']
          ring
        have h2 :
            ((k + 1 : ℝ) ^ (m + 1)) * (1 + ((m + 1 : ℕ) : ℝ) * (1 / (k + 1 : ℝ))) =
              ((k + 1 : ℝ) ^ (m + 1)) * (((m + 1 : ℕ) + k + 1 : ℝ) / (k + 1 : ℝ)) := by
          field_simp [hk1.ne']
          push_cast
          ring
        rw [h1, h2] at hmul
        simpa [Nat.cast_add, Nat.cast_one] using hmul
    have hnonneg : (0 : ℝ) ≤ ((M + k + 1 : ℝ) / (k + 1 : ℝ)) := by positivity
    calc
      (∏ j ∈ Finset.range k, ((M + j + 1 : ℝ) / (j + 1 : ℝ))) *
          ((M + k + 1 : ℝ) / (k + 1 : ℝ))
          ≤ ((k + 1 : ℝ) ^ M) * ((M + k + 1 : ℝ) / (k + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_right ih hnonneg
      _ ≤ ((k + 2 : ℝ)) ^ M := hstep
      _ = (((k + 1 : ℕ) : ℝ) + 1) ^ M := by push_cast; ring

private lemma factorial_eq_prod_range (k : ℕ) :
    (k.factorial : ℝ) = ∏ j ∈ Finset.range k, ((j : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, ih]
    push_cast
    ring

private lemma Gamma_add_nat (w : ℂ) (hw : 0 < w.re) (k : ℕ) :
    Complex.Gamma (w + (k : ℂ)) =
      (∏ j ∈ Finset.range k, (w + (j : ℂ))) * Complex.Gamma w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : w + (k : ℂ) ≠ 0 := by
      intro h
      have hre : (w + (k : ℂ)).re = 0 := by rw [h]; simp
      simp only [add_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [show w + ((k + 1 : ℕ) : ℂ) = (w + (k : ℂ)) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ hne, ih, Finset.prod_range_succ]
    ring

private lemma norm_Gamma_add_nat_div_factorial_le (w : ℂ) (hw : 0 < w.re) (M : ℕ)
    (hM : ‖w‖ ≤ (M : ℝ) + 1) (k : ℕ) :
    ‖Complex.Gamma (w + (k : ℂ))‖ / (k.factorial : ℝ) ≤
      ‖Complex.Gamma w‖ * ((k + 1 : ℝ)) ^ M := by
  rw [Gamma_add_nat w hw k, norm_mul, factorial_eq_prod_range k, mul_div_right_comm,
    norm_prod, ← Finset.prod_div_distrib]
  have hle :
      (∏ j ∈ Finset.range k, ‖w + (j : ℂ)‖ / ((j : ℝ) + 1)) ≤
        (∏ j ∈ Finset.range k, ((M + j + 1 : ℝ) / ((j : ℝ) + 1))) := by
    refine Finset.prod_le_prod (fun j _ => by positivity) fun j _ => ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc
      ‖w + (j : ℂ)‖ ≤ ‖w‖ + ‖(j : ℂ)‖ := norm_add_le w (j : ℂ)
      _ = ‖w‖ + (j : ℝ) := by simp
      _ ≤ (M : ℝ) + 1 + (j : ℝ) := by linarith
      _ = (M + j + 1 : ℝ) := by ring
  calc
    (∏ j ∈ Finset.range k, ‖w + (j : ℂ)‖ / ((j : ℝ) + 1)) * ‖Complex.Gamma w‖
        ≤ (∏ j ∈ Finset.range k, ((M + j + 1 : ℝ) / ((j : ℝ) + 1))) * ‖Complex.Gamma w‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ ≤ ((k + 1 : ℝ) ^ M) * ‖Complex.Gamma w‖ :=
          mul_le_mul_of_nonneg_right (prod_ratio_le_pow M k) (norm_nonneg _)
    _ = ‖Complex.Gamma w‖ * ((k + 1 : ℝ)) ^ M := mul_comm _ _

private lemma norm_cos_le_exp_abs_im (w : ℂ) :
    ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    simp only [mul_re, I_re, mul_zero, I_im, mul_one, zero_sub]
    exact Real.exp_le_exp.mpr (neg_le_abs w.im)
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    simp only [neg_mul, neg_re, mul_re, I_re, mul_zero, I_im, mul_one, zero_sub, neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self w.im)
  calc
    ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖
        = ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / 2 := by
          rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖) / 2 :=
          div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by linarith
    _ = Real.exp |w.im| := by ring

private lemma summable_pow_add_one_mul_half (M : ℕ) :
    Summable (fun k : ℕ => ((k + 1 : ℝ) ^ M) * ((1 / 2 : ℝ) ^ k)) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one M (r := (1 / 2 : ℝ)) (by norm_num)
  have hshift : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ M) * ((1 / 2 : ℝ) ^ (k + 1))) :=
    (summable_nat_add_iff 1).mpr h
  have h2 := hshift.mul_left (2 : ℝ)
  refine h2.congr fun k => ?_
  push_cast
  rw [pow_succ]
  ring

private lemma summable_inv_nat_add_one_sq :
    Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  exact (summable_nat_add_iff 1).mpr h

private lemma summable_inv_nat_add_two_sq :
    Summable (fun c : ℕ => (((c + 2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  exact (summable_nat_add_iff 2).mpr h

private lemma norm_one_div_nat_cpow (m : ℕ) (hm : 0 < m) (w : ℂ) :
    ‖(1 : ℂ) / (m : ℂ) ^ w‖ = ((m : ℝ) ^ w.re)⁻¹ := by
  rw [one_div, norm_inv, Complex.norm_natCast_cpow_of_pos hm]

private lemma norm_riemannZeta_le_of_two_le_re {w : ℂ} (hw : 2 ≤ w.re) :
    ‖riemannZeta w‖ ≤ ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
  rw [zeta_eq_tsum_nat_succ (by linarith : 1 < w.re)]
  have hle : ∀ n : ℕ, ‖(1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ w‖ ≤ (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
    intro n
    rw [norm_one_div_nat_cpow (n + 1) (Nat.succ_pos n) w, ← Real.rpow_natCast]
    have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow_of_exponent_le h1 hw)
  have hs : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ w‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle summable_inv_nat_add_one_sq
  calc
    ‖∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ w‖
        ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ w‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ :=
          hs.tsum_le_tsum hle summable_inv_nat_add_one_sq

private lemma riemannZeta_sub_one_eq_tsum {w : ℂ} (hw : 1 < w.re) :
    riemannZeta w - 1 = ∑' c : ℕ, (1 : ℂ) / ((c + 2 : ℕ) : ℂ) ^ w := by
  rw [zeta_eq_tsum_nat_succ hw]
  have hs : Summable (fun n : ℕ => (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ w) :=
    (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hw)
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.zero_add, Nat.cast_one, one_cpow, div_one, add_sub_cancel_left]

private lemma norm_riemannZeta_sub_one_le_of_one_lt_re {s : ℂ} (hs : 1 < s.re) (k : ℕ) :
    ‖riemannZeta (s + (k : ℂ)) - 1‖ ≤
      (∑' c : ℕ, (((c + 2 : ℕ) : ℝ) ^ s.re)⁻¹) * ((1 / 2 : ℝ) ^ k) := by
  have hre : 1 < (s + (k : ℂ)).re := by
    simp only [add_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [riemannZeta_sub_one_eq_tsum hre]
  have hsum_s : Summable (fun c : ℕ => (((c + 2 : ℕ) : ℝ) ^ s.re)⁻¹) :=
    (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow_inv.mpr hs)
  have hle : ∀ c : ℕ,
      ‖(1 : ℂ) / ((c + 2 : ℕ) : ℂ) ^ (s + (k : ℂ))‖ ≤
        (((c + 2 : ℕ) : ℝ) ^ s.re)⁻¹ * ((1 / 2 : ℝ) ^ k) := by
    intro c
    rw [norm_one_div_nat_cpow (c + 2) (by omega), add_re, natCast_re,
      Real.rpow_add (by positivity : (0 : ℝ) < (c + 2 : ℕ)), Real.rpow_natCast, mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ c + 2)) k)
  have hsn : Summable (fun c : ℕ => ‖(1 : ℂ) / ((c + 2 : ℕ) : ℂ) ^ (s + (k : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (hsum_s.mul_right _)
  calc
    ‖∑' c : ℕ, (1 : ℂ) / ((c + 2 : ℕ) : ℂ) ^ (s + (k : ℂ))‖
        ≤ ∑' c : ℕ, ‖(1 : ℂ) / ((c + 2 : ℕ) : ℂ) ^ (s + (k : ℂ))‖ :=
          norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' c : ℕ, (((c + 2 : ℕ) : ℝ) ^ s.re)⁻¹ * ((1 / 2 : ℝ) ^ k) :=
          hsn.tsum_le_tsum hle (hsum_s.mul_right _)
    _ = (∑' c : ℕ, (((c + 2 : ℕ) : ℝ) ^ s.re)⁻¹) * ((1 / 2 : ℝ) ^ k) := tsum_mul_right

private lemma norm_riemannZeta_sub_one_le_of_two_le_re {s : ℂ} {K k : ℕ}
    (hK : 2 ≤ s.re + (K : ℝ)) (hk : K ≤ k) :
    ‖riemannZeta (s + (k : ℂ)) - 1‖ ≤
      ((2 : ℝ) ^ K * ∑' c : ℕ, (((c + 2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) * ((1 / 2 : ℝ) ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hre : 1 < (s + ((K + m : ℕ) : ℂ)).re := by
    simp only [add_re, natCast_re, Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [riemannZeta_sub_one_eq_tsum hre]
  have hle : ∀ c : ℕ,
      ‖(1 : ℂ) / ((c + 2 : ℕ) : ℂ) ^ (s + ((K + m : ℕ) : ℂ))‖ ≤
        (((c + 2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ * ((1 / 2 : ℝ) ^ m) := by
    intro c
    rw [norm_one_div_nat_cpow (c + 2) (by omega), add_re, natCast_re]
    have hc2 : (2 : ℝ) ≤ ((c + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ c + 2)
    have h1 : (1 : ℝ) ≤ ((c + 2 : ℕ) : ℝ) := by linarith
    have hexp : (2 : ℝ) + (m : ℝ) ≤ s.re + ((K + m : ℕ) : ℝ) := by
      push_cast; linarith
    have hpow : ((c + 2 : ℕ) : ℝ) ^ ((2 : ℝ) + (m : ℝ)) ≤
        ((c + 2 : ℕ) : ℝ) ^ (s.re + ((K + m : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h1 hexp
    have h1' : (((c + 2 : ℕ) : ℝ) ^ (s.re + ((K + m : ℕ) : ℝ)))⁻¹ ≤
        (((c + 2 : ℕ) : ℝ) ^ ((2 : ℝ) + (m : ℝ)))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hpow
    have h2' : (((c + 2 : ℕ) : ℝ) ^ ((2 : ℝ) + (m : ℝ)))⁻¹ =
        (((c + 2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ * (((c + 2 : ℕ) : ℝ) ^ m)⁻¹ := by
      rw [Real.rpow_add (by positivity : (0 : ℝ) < ((c + 2 : ℕ) : ℝ)),
        Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_inv]
    have h3' : (((c + 2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ * (((c + 2 : ℕ) : ℝ) ^ m)⁻¹ ≤
        (((c + 2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ * ((1 / 2 : ℝ) ^ m) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hc2 m)
    exact h1'.trans (h2' ▸ h3')
  have hsn : Summable (fun c : ℕ => ‖(1 : ℂ) / ((c + 2 : ℕ) : ℂ) ^ (s + ((K + m : ℕ) : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (summable_inv_nat_add_two_sq.mul_right _)
  calc
    ‖∑' c : ℕ, (1 : ℂ) / ((c + 2 : ℕ) : ℂ) ^ (s + ((K + m : ℕ) : ℂ))‖
        ≤ ∑' c : ℕ, ‖(1 : ℂ) / ((c + 2 : ℕ) : ℂ) ^ (s + ((K + m : ℕ) : ℂ))‖ :=
          norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' c : ℕ, (((c + 2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ * ((1 / 2 : ℝ) ^ m) :=
          hsn.tsum_le_tsum hle (summable_inv_nat_add_two_sq.mul_right _)
    _ = (∑' c : ℕ, (((c + 2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) * ((1 / 2 : ℝ) ^ m) := tsum_mul_right
    _ = ((2 : ℝ) ^ K * ∑' c : ℕ, (((c + 2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) * ((1 / 2 : ℝ) ^ (K + m)) := by
          rw [pow_add]
          have hcancel : (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ K = 1 := by
            rw [← mul_pow]; norm_num
          calc
            (∑' c : ℕ, (((c + 2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) * ((1 / 2 : ℝ) ^ m)
                = ((2 : ℝ) ^ K * (1 / 2 : ℝ) ^ K) *
                    ((∑' c : ℕ, (((c + 2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) * ((1 / 2 : ℝ) ^ m)) := by
                  rw [hcancel, one_mul]
            _ = ((2 : ℝ) ^ K * ∑' c : ℕ, (((c + 2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) *
                  ((1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ m) := by ring

/-- Master uniform bound on `(ζ(z - k) / k!) * (2πi)^k` over any bounded ball in `ℂ`. -/
private lemma exists_uniform_coeff_bound (z₀ : ℂ) (r : ℝ) (hr : 0 < r) :
    ∃ (K M : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ k : ℕ, K ≤ k →
        ‖(riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) * (2 * Real.pi * Complex.I) ^ k‖ ≤
          C * ((k + 1 : ℝ) ^ M) := by
  let K : ℕ := Nat.ceil (z₀.re + r + 2)
  let M : ℕ := Nat.ceil (1 + (K : ℝ) + ‖z₀‖ + r)
  have hK_re : ∀ z ∈ Metric.closedBall z₀ r, 2 ≤ (1 + (K : ℂ) - z).re := by
    intro z hz
    have hdist : ‖z - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzre : z.re ≤ z₀.re + r := by
      have := (Complex.abs_re_le_norm (z - z₀)).trans hdist
      have h1 : z.re - z₀.re ≤ |z.re - z₀.re| := le_abs_self _
      simp only [sub_re] at this
      linarith
    have hKge : z₀.re + r + 2 ≤ (K : ℝ) := Nat.le_ceil _
    simp only [sub_re, add_re, one_re, natCast_re]
    linarith
  have hcont_Gamma : ContinuousOn (fun z : ℂ => ‖Complex.Gamma (1 + (K : ℂ) - z)‖)
      (Metric.closedBall z₀ r) := by
    refine ContinuousOn.norm ?_
    intro z hz
    have hre := hK_re z hz
    have hdiff : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (1 + (K : ℂ) - w)) z := by
      refine (Complex.differentiableAt_Gamma (1 + (K : ℂ) - z) fun m h => ?_).comp z
        (differentiableAt_const _ |>.sub differentiableAt_id)
      have h' : (1 + (K : ℂ) - z).re = (-(m : ℂ)).re := congrArg Complex.re h
      simp only [neg_re, natCast_re] at h'
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact hdiff.continuousAt.continuousWithinAt
  have hne_cb : (Metric.closedBall z₀ r).Nonempty := ⟨z₀, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨z_max, _, hz_max⟩ := (isCompact_closedBall z₀ r).exists_isMaxOn hne_cb hcont_Gamma
  let C_Γ : ℝ := ‖Complex.Gamma (1 + (K : ℂ) - z_max)‖
  let C_ζ : ℝ := ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹
  let C : ℝ := 2 * ((2 * Real.pi : ℝ) ^ (z₀.re + r)) *
    Real.exp (Real.pi * (‖z₀‖ + r) / 2) * C_ζ * C_Γ
  refine ⟨K, M, C, by positivity, ?_⟩
  intro z hz k hk
  have hz_cb : z ∈ Metric.closedBall z₀ r := Metric.ball_subset_closedBall hz
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hre_k : 2 ≤ (1 + ((K + m : ℕ) : ℂ) - z).re := by
    have h0 := hK_re z hz_cb
    simp only [sub_re, add_re, one_re, natCast_re, Nat.cast_add] at h0 ⊢
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs_ne_neg : ∀ n : ℕ, 1 + ((K + m : ℕ) : ℂ) - z ≠ -(n : ℂ) := by
    intro n h
    have h' : (1 + ((K + m : ℕ) : ℂ) - z).re = (-(n : ℂ)).re := congrArg Complex.re h
    simp only [neg_re, natCast_re] at h'
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs_ne_one : 1 + ((K + m : ℕ) : ℂ) - z ≠ 1 := by
    intro h
    have h' : (1 + ((K + m : ℕ) : ℂ) - z).re = (1 : ℂ).re := congrArg Complex.re h
    simp only [one_re] at h'
    linarith
  have hfe := riemannZeta_one_sub hs_ne_neg hs_ne_one
  rw [show 1 - (1 + ((K + m : ℕ) : ℂ) - z) = z - ((K + m : ℕ) : ℂ) by ring] at hfe
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hcpow_mul :
      (2 * Real.pi : ℂ) ^ (-(1 + ((K + m : ℕ) : ℂ) - z)) * (2 * Real.pi : ℂ) ^ (K + m) =
        (2 * Real.pi : ℂ) ^ (z - 1) := by
    rw [← Complex.cpow_natCast (2 * Real.pi : ℂ) (K + m), ← Complex.cpow_add _ _ h2pi_ne]
    congr 1; ring
  have hprod_eq :
      (riemannZeta (z - ((K + m : ℕ) : ℂ)) / ((K + m).factorial : ℂ)) *
        (2 * Real.pi * Complex.I) ^ (K + m) =
      2 * (2 * Real.pi : ℂ) ^ (z - 1) * Complex.I ^ (K + m) *
        Complex.cos (Real.pi * (1 + ((K + m : ℕ) : ℂ) - z) / 2) *
        riemannZeta (1 + ((K + m : ℕ) : ℂ) - z) *
        (Complex.Gamma (1 + ((K + m : ℕ) : ℂ) - z) / ((K + m).factorial : ℂ)) := by
    rw [hfe, mul_pow]
    calc
      (2 * (2 * Real.pi : ℂ) ^ (-(1 + ((K + m : ℕ) : ℂ) - z)) *
          Complex.Gamma (1 + ((K + m : ℕ) : ℂ) - z) *
          Complex.cos (Real.pi * (1 + ((K + m : ℕ) : ℂ) - z) / 2) *
          riemannZeta (1 + ((K + m : ℕ) : ℂ) - z) / ((K + m).factorial : ℂ)) *
        ((2 * Real.pi : ℂ) ^ (K + m) * Complex.I ^ (K + m))
          = 2 * ((2 * Real.pi : ℂ) ^ (-(1 + ((K + m : ℕ) : ℂ) - z)) *
              (2 * Real.pi : ℂ) ^ (K + m)) * Complex.I ^ (K + m) *
              Complex.cos (Real.pi * (1 + ((K + m : ℕ) : ℂ) - z) / 2) *
              riemannZeta (1 + ((K + m : ℕ) : ℂ) - z) *
              (Complex.Gamma (1 + ((K + m : ℕ) : ℂ) - z) / ((K + m).factorial : ℂ)) := by ring
      _ = _ := by rw [hcpow_mul]
  rw [hprod_eq]
  simp only [norm_mul, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_I, one_pow,
    mul_one, Complex.norm_natCast]
  have h2pi_gt1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hnorm_2pi : ‖(2 * Real.pi : ℂ) ^ (z - 1)‖ ≤ (2 * Real.pi : ℝ) ^ (z₀.re + r) := by
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos]
    refine Real.rpow_le_rpow_of_exponent_le h2pi_gt1 ?_
    have hdist : ‖z - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_cb
    have hzre : z.re ≤ z₀.re + r := by
      have := (Complex.abs_re_le_norm (z - z₀)).trans hdist
      have h1 : z.re - z₀.re ≤ |z.re - z₀.re| := le_abs_self _
      simp only [sub_re] at this
      linarith
    simp only [sub_re, one_re]
    linarith
  have hnorm_cos :
      ‖Complex.cos (Real.pi * (1 + ((K + m : ℕ) : ℂ) - z) / 2)‖ ≤
        Real.exp (Real.pi * (‖z₀‖ + r) / 2) := by
    refine (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
    have him : (Real.pi * (1 + ((K + m : ℕ) : ℂ) - z) / 2).im = -(Real.pi * z.im / 2) := by
      simp only [div_ofNat_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_im,
        add_im, one_im, natCast_im, zero_sub]
      ring
    rw [him, abs_neg, abs_div, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + r := by
      have hdist : ‖z - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_cb
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ r + ‖z₀‖ := by linarith
        _ = ‖z₀‖ + r := add_comm _ _
    have hzim : |z.im| ≤ ‖z₀‖ + r := (Complex.abs_im_le_norm z).trans hz_norm
    nlinarith [Real.pi_pos]
  have hnorm_zeta : ‖riemannZeta (1 + ((K + m : ℕ) : ℂ) - z)‖ ≤ C_ζ :=
    norm_riemannZeta_le_of_two_le_re hre_k
  have hnorm_w : ‖1 + (K : ℂ) - z‖ ≤ (M : ℝ) + 1 := by
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + r := by
      have hdist : ‖z - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_cb
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ r + ‖z₀‖ := by linarith
        _ = ‖z₀‖ + r := add_comm _ _
    have hMge : 1 + (K : ℝ) + ‖z₀‖ + r ≤ (M : ℝ) := Nat.le_ceil _
    calc
      ‖1 + (K : ℂ) - z‖ ≤ ‖1 + (K : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖(K : ℂ)‖) + (‖z₀‖ + r) := by linarith [norm_add_le (1 : ℂ) (K : ℂ)]
      _ = 1 + (K : ℝ) + ‖z₀‖ + r := by simp; ring
      _ ≤ (M : ℝ) + 1 := by linarith
  have hnorm_Gamma :
      ‖Complex.Gamma (1 + ((K + m : ℕ) : ℂ) - z)‖ / ((K + m).factorial : ℝ) ≤
        C_Γ * (((K + m : ℕ) : ℝ) + 1) ^ M := by
    have hshift : 1 + ((K + m : ℕ) : ℂ) - z = (1 + (K : ℂ) - z) + (m : ℂ) := by
      push_cast; ring
    have hfac_le : (m.factorial : ℝ) ≤ ((K + m).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_left m K)
    have hpos_m : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hGamma_le : ‖Complex.Gamma (1 + (K : ℂ) - z)‖ ≤ C_Γ := hz_max hz_cb
    rw [hshift]
    calc
      ‖Complex.Gamma ((1 + (K : ℂ) - z) + (m : ℂ))‖ / ((K + m).factorial : ℝ)
          ≤ ‖Complex.Gamma ((1 + (K : ℂ) - z) + (m : ℂ))‖ / (m.factorial : ℝ) :=
            div_le_div_of_nonneg_left (norm_nonneg _) hpos_m hfac_le
      _ ≤ ‖Complex.Gamma (1 + (K : ℂ) - z)‖ * ((m + 1 : ℝ)) ^ M :=
            norm_Gamma_add_nat_div_factorial_le _ (by linarith [hK_re z hz_cb]) M hnorm_w m
      _ ≤ C_Γ * (((K + m : ℕ) : ℝ) + 1) ^ M := by
            refine mul_le_mul hGamma_le ?_ (by positivity) (by positivity)
            exact pow_le_pow_left₀ (by positivity)
              (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) K]) M
  have h12 : 2 * ‖(2 * Real.pi : ℂ) ^ (z - 1)‖ *
      ‖Complex.cos (Real.pi * (1 + ((K + m : ℕ) : ℂ) - z) / 2)‖ ≤
      2 * ((2 * Real.pi : ℝ) ^ (z₀.re + r)) * Real.exp (Real.pi * (‖z₀‖ + r) / 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hnorm_2pi (by norm_num))
      hnorm_cos (norm_nonneg _) (by positivity)
  have h123 : 2 * ‖(2 * Real.pi : ℂ) ^ (z - 1)‖ *
      ‖Complex.cos (Real.pi * (1 + ((K + m : ℕ) : ℂ) - z) / 2)‖ *
      ‖riemannZeta (1 + ((K + m : ℕ) : ℂ) - z)‖ ≤
      2 * ((2 * Real.pi : ℝ) ^ (z₀.re + r)) * Real.exp (Real.pi * (‖z₀‖ + r) / 2) * C_ζ :=
    mul_le_mul h12 hnorm_zeta (norm_nonneg _) (by positivity)
  have h1234 := mul_le_mul h123 hnorm_Gamma (by positivity) (by positivity)
  simpa [C, mul_assoc] using h1234

/-! ### Section 2: Lindelöf's formula for `expZeta` -/

private lemma descPochhammer_smeval_neg (w : ℂ) (k : ℕ) :
    (descPochhammer ℤ k).smeval (-w) =
      (-1 : ℂ) ^ k * ∏ j ∈ Finset.range k, (w + (j : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
      Finset.prod_range_succ, pow_succ]
    ring

private lemma choose_neg_mul_Gamma (w : ℂ) (hw : 0 < w.re) (k : ℕ) :
    (k.factorial : ℂ) * Ring.choose (-w) k * Complex.Gamma w =
      (-1 : ℂ) ^ k * Complex.Gamma (w + (k : ℂ)) := by
  have h1 : (k.factorial : ℂ) * Ring.choose (-w) k = (descPochhammer ℤ k).smeval (-w) := by
    rw [Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
  rw [h1, descPochhammer_smeval_neg, Gamma_add_nat w hw k]
  ring

private lemma exp_add_neg_pow_mul_exp (w : ℂ) (k : ℕ) :
    (-1 : ℂ) ^ k *
        (Complex.exp (Real.pi * Complex.I * w / 2) +
          (-1 : ℂ) ^ k * Complex.exp (-Real.pi * Complex.I * w / 2)) =
      Complex.I ^ k * (2 * Complex.cos (Real.pi * (w + (k : ℂ)) / 2)) := by
  rw [Complex.cos]
  have hpos :
      Complex.exp (Real.pi * (w + (k : ℂ)) / 2 * Complex.I) =
        Complex.exp (Real.pi * Complex.I * w / 2) * Complex.I ^ k := by
    rw [show Real.pi * (w + (k : ℂ)) / 2 * Complex.I =
        Real.pi * Complex.I * w / 2 + (k : ℂ) * (Real.pi / 2 * Complex.I) by ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  have hneg :
      Complex.exp (-(Real.pi * (w + (k : ℂ)) / 2) * Complex.I) =
        Complex.exp (-Real.pi * Complex.I * w / 2) * (-Complex.I) ^ k := by
    rw [show -(Real.pi * (w + (k : ℂ)) / 2) * Complex.I =
        -Real.pi * Complex.I * w / 2 + (k : ℂ) * (-(Real.pi / 2 * Complex.I)) by ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
      Complex.inv_I]
  rw [hpos, hneg]
  have hII : Complex.I ^ k * Complex.I ^ k = (-1 : ℂ) ^ k := by
    rw [← mul_pow, Complex.I_mul_I]
  have hInI : Complex.I ^ k * (-Complex.I) ^ k = (1 : ℂ) := by
    rw [← mul_pow]
    simp [Complex.I_mul_I]
  have hneg1_sq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  calc
    (-1 : ℂ) ^ k *
        (Complex.exp (Real.pi * Complex.I * w / 2) +
          (-1 : ℂ) ^ k * Complex.exp (-Real.pi * Complex.I * w / 2))
        = (-1 : ℂ) ^ k * Complex.exp (Real.pi * Complex.I * w / 2) +
            ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * Complex.exp (-Real.pi * Complex.I * w / 2) := by ring
    _ = (Complex.I ^ k * Complex.I ^ k) * Complex.exp (Real.pi * Complex.I * w / 2) +
          (Complex.I ^ k * (-Complex.I) ^ k) * Complex.exp (-Real.pi * Complex.I * w / 2) := by
          rw [hII, hneg1_sq, hInI]
    _ = Complex.I ^ k *
          (2 * ((Complex.exp (Real.pi * Complex.I * w / 2) * Complex.I ^ k +
            Complex.exp (-Real.pi * Complex.I * w / 2) * (-Complex.I) ^ k) / 2)) := by ring

private lemma mem_eball_zero_one_of_norm_lt_one {x : ℂ} (hx : ‖x‖ < 1) :
    x ∈ Metric.eball (0 : ℂ) 1 := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hx

private lemma summable_norm_choose_half (w : ℂ) :
    Summable (fun k : ℕ => ‖Ring.choose (-w) k‖ * ((1 / 2 : ℝ) ^ k)) := by
  have hrad : (1 : ENNReal) ≤ (binomialSeries ℂ (-w)).radius := binomialSeries_radius_ge_one
  have hx1 : ((1 / 2 : ℂ)) ∈ Metric.eball (0 : ℂ) 1 :=
    mem_eball_zero_one_of_norm_lt_one (by norm_num)
  have hx : ((1 / 2 : ℂ)) ∈ Metric.eball (0 : ℂ) (binomialSeries ℂ (-w)).radius :=
    Metric.eball_subset_eball hrad hx1
  have hs := (binomialSeries ℂ (-w)).summable_norm_apply hx
  refine hs.congr fun k => ?_
  simp only [binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, norm_mul, norm_pow]
  norm_num

private lemma hasSum_one_div_add_cpow {M : ℝ} (hM : 1 ≤ M) {t : ℝ} (ht : |t| ≤ 1 / 2) (w : ℂ) :
    HasSum
      (fun k : ℕ => Ring.choose (-w) k * ((t : ℂ) ^ k) / (M : ℂ) ^ (w + (k : ℂ)))
      ((1 : ℂ) / ((M + t : ℝ) : ℂ) ^ w) := by
  have hMpos : 0 < M := by linarith
  have hMtpos : 0 < M + t := by linarith [neg_abs_le t]
  have hx_lt : ‖((t / M : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hMpos, div_lt_one hMpos]
    linarith
  have hx_mem : ((t / M : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) 1 :=
    mem_eball_zero_one_of_norm_lt_one hx_lt
  have hbin := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -w) |>.hasSum hx_mem
  simp only [zero_add] at hbin
  have hbin' :
      HasSum (fun k : ℕ => Ring.choose (-w) k * (((t / M : ℝ) : ℂ) ^ k))
        ((1 + ((t / M : ℝ) : ℂ)) ^ (-w)) := by
    refine hbin.congr_fun fun k => ?_
    simp only [binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hmul := hbin'.mul_left ((M : ℂ) ^ (-w))
  have hval :
      (M : ℂ) ^ (-w) * (1 + ((t / M : ℝ) : ℂ)) ^ (-w) =
        (1 : ℂ) / ((M + t : ℝ) : ℂ) ^ w := by
    have h1t : (0 : ℝ) ≤ 1 + t / M := by
      have : 1 + t / M = (M + t) / M := by field_simp [hMpos.ne']
      rw [this]; positivity
    have h1 : (1 + ((t / M : ℝ) : ℂ)) = (((1 + t / M : ℝ) : ℂ)) := by push_cast; rfl
    rw [h1, ← Complex.mul_cpow_ofReal_nonneg hMpos.le h1t, ← Complex.ofReal_mul]
    have hprod : M * (1 + t / M) = M + t := by field_simp [hMpos.ne']
    rw [hprod, Complex.cpow_neg, one_div]
  rw [hval] at hmul
  refine hmul.congr_fun fun k => ?_
  have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  rw [Complex.ofReal_div, div_pow, Complex.cpow_add _ _ hMne, Complex.cpow_natCast,
    Complex.cpow_neg]
  ring

private lemma unitAddCircle_neg_eq_one_sub (a : ℝ) :
    -((a : ℝ) : UnitAddCircle) = ((1 - a : ℝ) : UnitAddCircle) := by
  change (QuotientAddGroup.mk (-a) : UnitAddCircle) = QuotientAddGroup.mk (1 - a)
  rw [QuotientAddGroup.eq]
  have : -(-a) + (1 - a) = (1 : ℝ) := by ring
  rw [this]
  exact ⟨1, by simp⟩

private lemma binomial_double_sum {w : ℂ} (hw_re : 1 < w.re) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    (∑' m : ℕ, (1 : ℂ) / (((m + 1 : ℕ) + t : ℝ) : ℂ) ^ w) =
      ∑' k : ℕ, Ring.choose (-w) k * ((t : ℂ) ^ k) * riemannZeta (w + (k : ℂ)) := by
  let F : ℕ → ℕ → ℂ :=
    fun m k => Ring.choose (-w) k * ((t : ℂ) ^ k) / ((m + 1 : ℕ) : ℂ) ^ (w + (k : ℂ))
  have hinner : ∀ m : ℕ,
      (1 : ℂ) / (((m + 1 : ℕ) + t : ℝ) : ℂ) ^ w = ∑' k : ℕ, F m k := fun m =>
    (hasSum_one_div_add_cpow (by exact_mod_cast Nat.succ_pos m) ht w).tsum_eq.symm
  have hsum_m : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ w.re)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hw_re)
  have hsum_prod_bound :
      Summable (fun p : ℕ × ℕ =>
        (((p.1 + 1 : ℕ) : ℝ) ^ w.re)⁻¹ *
          (‖Ring.choose (-w) p.2‖ * ((1 / 2 : ℝ) ^ p.2))) :=
    hsum_m.mul_of_nonneg (summable_norm_choose_half w)
      (fun _ => by positivity) (fun _ => by positivity)
  have hle_F : ∀ p : ℕ × ℕ,
      ‖F p.1 p.2‖ ≤
        (((p.1 + 1 : ℕ) : ℝ) ^ w.re)⁻¹ *
          (‖Ring.choose (-w) p.2‖ * ((1 / 2 : ℝ) ^ p.2)) := by
    intro ⟨m, k⟩
    dsimp only [F]
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      norm_inv, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos m), add_re, natCast_re,
      Real.rpow_add (by positivity : (0 : ℝ) < (m + 1 : ℕ)), Real.rpow_natCast, mul_inv]
    have h1 : (((m + 1 : ℕ) : ℝ) ^ k)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast Nat.succ_pos m))
    have h2 : |t| ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg t) ht k
    calc
      ‖Ring.choose (-w) k‖ * |t| ^ k *
          ((((m + 1 : ℕ) : ℝ) ^ w.re)⁻¹ * (((m + 1 : ℕ) : ℝ) ^ k)⁻¹)
          = (((m + 1 : ℕ) : ℝ) ^ w.re)⁻¹ *
              (‖Ring.choose (-w) k‖ * |t| ^ k) * (((m + 1 : ℕ) : ℝ) ^ k)⁻¹ := by ring
      _ ≤ (((m + 1 : ℕ) : ℝ) ^ w.re)⁻¹ * (‖Ring.choose (-w) k‖ * |t| ^ k) * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (((m + 1 : ℕ) : ℝ) ^ w.re)⁻¹ * (‖Ring.choose (-w) k‖ * |t| ^ k) := mul_one _
      _ ≤ (((m + 1 : ℕ) : ℝ) ^ w.re)⁻¹ *
            (‖Ring.choose (-w) k‖ * ((1 / 2 : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity)
  have hsum_F : Summable (Function.uncurry F) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_F hsum_prod_bound).of_norm
  have hrow : ∀ m : ℕ, Summable (F m) := fun m =>
    (hasSum_one_div_add_cpow (by exact_mod_cast Nat.succ_pos m) ht w).summable
  have hcol : ∀ k : ℕ, Summable (fun m : ℕ => F m k) := fun k => by
    have hwk : 1 < (w + (k : ℂ)).re := by
      simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 := ((summable_nat_add_iff 1).mpr
      (Complex.summable_one_div_nat_cpow.mpr hwk)).mul_left (Ring.choose (-w) k * (t : ℂ) ^ k)
    refine h1.congr fun m => ?_
    dsimp only [F]; ring
  calc
    ∑' m : ℕ, (1 : ℂ) / (((m + 1 : ℕ) + t : ℝ) : ℂ) ^ w
        = ∑' m : ℕ, ∑' k : ℕ, F m k := tsum_congr hinner
    _ = ∑' k : ℕ, ∑' m : ℕ, F m k := (hsum_F.tsum_comm' hrow hcol).symm
    _ = ∑' k : ℕ, Ring.choose (-w) k * ((t : ℂ) ^ k) * riemannZeta (w + (k : ℂ)) := by
        refine tsum_congr fun k => ?_
        have hwk : 1 < (w + (k : ℂ)).re := by
          simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
        rw [zeta_eq_tsum_nat_succ hwk, ← tsum_mul_left]
        refine tsum_congr fun m => ?_
        dsimp only [F]; ring

private lemma summable_binomial_zeta {w : ℂ} (hw_re : 1 < w.re) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    Summable (fun k : ℕ => Ring.choose (-w) k * ((t : ℂ) ^ k) * riemannZeta (w + (k : ℂ))) := by
  have hsum_m : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ w.re)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hw_re)
  let Cz : ℝ := ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ w.re)⁻¹
  have hzb : ∀ k : ℕ, ‖riemannZeta (w + (k : ℂ))‖ ≤ Cz := by
    intro k
    have hwk : 1 < (w + (k : ℂ)).re := by
      simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [zeta_eq_tsum_nat_succ hwk]
    have hle : ∀ m : ℕ,
        ‖(1 : ℂ) / ((m + 1 : ℕ) : ℂ) ^ (w + (k : ℂ))‖ ≤ (((m + 1 : ℕ) : ℝ) ^ w.re)⁻¹ := by
      intro m
      rw [norm_one_div_nat_cpow (m + 1) (Nat.succ_pos m), add_re, natCast_re]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos m)
          (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum_m
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hsum_m)
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_norm_choose_half w).mul_right Cz))
  intro k
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have h2 : |t| ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg t) ht k
  exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    (hzb k) (norm_nonneg _) (by positivity)

private lemma lindelof_term_match {a : ℝ} {z : ℂ} (hz : z.re < 0) (k : ℕ) :
    let w : ℂ := 1 - z
    (2 * Real.pi : ℂ) ^ (-w) * Complex.Gamma w *
      (Complex.exp (Real.pi * Complex.I * w / 2) *
          (Ring.choose (-w) k * (a : ℂ) ^ k * riemannZeta (w + (k : ℂ))) +
        Complex.exp (-Real.pi * Complex.I * w / 2) *
          (Ring.choose (-w) k * ((-a : ℝ) : ℂ) ^ k * riemannZeta (w + (k : ℂ)))) =
    (riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) * (2 * Real.pi * Complex.I * (a : ℂ)) ^ k := by
  intro w
  have hw_re : 1 < w.re := by simp [w]; linarith
  have hw_pos : 0 < w.re := by linarith
  have hwk_ne_neg : ∀ n : ℕ, w + (k : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have h' : (w + (k : ℂ)).re = (-(n : ℂ)).re := congrArg Complex.re h
    simp only [add_re, natCast_re, neg_re] at h'
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
  have hwk_ne_one : w + (k : ℂ) ≠ 1 := by
    intro h
    have h' : (w + (k : ℂ)).re = (1 : ℂ).re := congrArg Complex.re h
    simp only [add_re, natCast_re, one_re] at h'
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hfe_k := riemannZeta_one_sub hwk_ne_neg hwk_ne_one
  rw [show 1 - (w + (k : ℂ)) = z - (k : ℂ) by simp [w]; ring] at hfe_k
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hcpow_k :
      (2 * Real.pi : ℂ) ^ (-(w + (k : ℂ))) * (2 * Real.pi : ℂ) ^ k = (2 * Real.pi : ℂ) ^ (-w) := by
    rw [← Complex.cpow_natCast (2 * Real.pi : ℂ) k, ← Complex.cpow_add _ _ h2pi_ne]
    congr 1; ring
  have hchoose_G := choose_neg_mul_Gamma w hw_pos k
  have hcos_eq := exp_add_neg_pow_mul_exp w k
  have hneg_a : ((-a : ℝ) : ℂ) ^ k = (-1 : ℂ) ^ k * (a : ℂ) ^ k := by
    rw [Complex.ofReal_neg, neg_eq_neg_one_mul, mul_pow]
  have h2piIa : (2 * Real.pi * Complex.I * (a : ℂ)) ^ k =
      (2 * Real.pi : ℂ) ^ k * Complex.I ^ k * (a : ℂ) ^ k := by
    rw [mul_pow, mul_pow]
  rw [hneg_a, hfe_k, h2piIa]
  apply mul_left_cancel₀ hfac_ne
  calc
    (k.factorial : ℂ) *
        ((2 * Real.pi : ℂ) ^ (-w) * Complex.Gamma w *
          (Complex.exp (Real.pi * Complex.I * w / 2) *
              (Ring.choose (-w) k * (a : ℂ) ^ k * riemannZeta (w + (k : ℂ))) +
            Complex.exp (-Real.pi * Complex.I * w / 2) *
              (Ring.choose (-w) k * ((-1 : ℂ) ^ k * (a : ℂ) ^ k) * riemannZeta (w + (k : ℂ)))))
        = (2 * Real.pi : ℂ) ^ (-w) *
            ((k.factorial : ℂ) * Ring.choose (-w) k * Complex.Gamma w) *
            (Complex.exp (Real.pi * Complex.I * w / 2) +
              (-1 : ℂ) ^ k * Complex.exp (-Real.pi * Complex.I * w / 2)) *
            ((a : ℂ) ^ k * riemannZeta (w + (k : ℂ))) := by ring
    _ = (2 * Real.pi : ℂ) ^ (-w) * Complex.Gamma (w + (k : ℂ)) *
          ((-1 : ℂ) ^ k *
            (Complex.exp (Real.pi * Complex.I * w / 2) +
              (-1 : ℂ) ^ k * Complex.exp (-Real.pi * Complex.I * w / 2))) *
          ((a : ℂ) ^ k * riemannZeta (w + (k : ℂ))) := by rw [hchoose_G]; ring
    _ = (2 * Real.pi : ℂ) ^ (-w) * Complex.Gamma (w + (k : ℂ)) *
          (Complex.I ^ k * (2 * Complex.cos (Real.pi * (w + (k : ℂ)) / 2))) *
          ((a : ℂ) ^ k * riemannZeta (w + (k : ℂ))) := by rw [hcos_eq]
    _ = ((2 * Real.pi : ℂ) ^ (-(w + (k : ℂ))) * (2 * Real.pi : ℂ) ^ k) *
          Complex.Gamma (w + (k : ℂ)) *
          (Complex.I ^ k * (2 * Complex.cos (Real.pi * (w + (k : ℂ)) / 2))) *
          ((a : ℂ) ^ k * riemannZeta (w + (k : ℂ))) := by rw [hcpow_k]
    _ = (k.factorial : ℂ) *
          (2 * (2 * Real.pi : ℂ) ^ (-(w + (k : ℂ))) * Complex.Gamma (w + (k : ℂ)) *
            Complex.cos (Real.pi * (w + (k : ℂ)) / 2) * riemannZeta (w + (k : ℂ)) /
            (k.factorial : ℂ) * ((2 * Real.pi : ℂ) ^ k * Complex.I ^ k * (a : ℂ) ^ k)) := by
          field_simp [hfac_ne]

private lemma lindelof_of_re_lt_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    {z : ℂ} (hz : z.re < 0) :
    HurwitzZeta.expZeta (a : UnitAddCircle) z =
      Complex.Gamma (1 - z) * ((2 * Real.pi * a : ℝ) : ℂ) ^ (z - 1) *
        Complex.exp (Complex.I * Real.pi * (1 - z) / 2) +
      ∑' k : ℕ, (riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) *
        (2 * Real.pi * Complex.I * (a : ℂ)) ^ k := by
  set w : ℂ := 1 - z with hw_def
  have hw_re : 1 < w.re := by simp [w]; linarith
  have hw_fe_cond : ∀ n : ℕ, w ≠ 1 - (n : ℂ) := by
    intro n h
    have h' : w.re = (1 - (n : ℂ)).re := congrArg Complex.re h
    simp only [sub_re, one_re, natCast_re] at h'
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfe := HurwitzZeta.expZeta_one_sub (a : UnitAddCircle) hw_fe_cond
  rw [show 1 - w = z by simp [w], unitAddCircle_neg_eq_one_sub a] at hfe
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.le, by linarith⟩
  have h1a_mem : 1 - a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hhz_pos := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha_mem hw_re
  have hhz_neg := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re h1a_mem hw_re
  have hhz_a_split :
      HurwitzZeta.hurwitzZeta (a : UnitAddCircle) w =
        (1 : ℂ) / (a : ℂ) ^ w +
          ∑' m : ℕ, (1 : ℂ) / (((m + 1 : ℕ) + a : ℝ) : ℂ) ^ w := by
    rw [← hhz_pos.tsum_eq, hhz_pos.summable.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add]
    congr 1
    refine tsum_congr fun m => ?_
    push_cast; rfl
  have hhz_neg_eq :
      HurwitzZeta.hurwitzZeta ((1 - a : ℝ) : UnitAddCircle) w =
        ∑' m : ℕ, (1 : ℂ) / (((m + 1 : ℕ) + (-a) : ℝ) : ℂ) ^ w := by
    rw [← hhz_neg.tsum_eq]
    refine tsum_congr fun m => ?_
    congr 2; push_cast; ring
  have ha_abs : |a| ≤ 1 / 2 := by rw [abs_of_pos ha0]; exact ha1
  have hna_abs : |-a| ≤ 1 / 2 := by rw [abs_neg, abs_of_pos ha0]; exact ha1
  have hsum_pos := binomial_double_sum hw_re ha_abs
  have hsum_neg := binomial_double_sum hw_re hna_abs
  have hs_pos := summable_binomial_zeta hw_re ha_abs
  have hs_neg := summable_binomial_zeta hw_re hna_abs
  rw [hhz_a_split, hhz_neg_eq, hsum_pos, hsum_neg] at hfe
  have hmain_term :
      (2 * Real.pi : ℂ) ^ (-w) * Complex.Gamma w *
          (Complex.exp (Real.pi * Complex.I * w / 2) * ((1 : ℂ) / (a : ℂ) ^ w)) =
        Complex.Gamma (1 - z) * ((2 * Real.pi * a : ℝ) : ℂ) ^ (z - 1) *
          Complex.exp (Complex.I * Real.pi * (1 - z) / 2) := by
    have h2pi_pos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hcp : ((2 * Real.pi * a : ℝ) : ℂ) ^ (z - 1) =
        (2 * Real.pi : ℂ) ^ (-w) * ((1 : ℂ) / (a : ℂ) ^ w) := by
      rw [show z - 1 = -w by simp [w], Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg h2pi_pos ha0.le, Complex.cpow_neg (a : ℂ) w, one_div]
      push_cast; rfl
    rw [hcp]
    simp only [w]
    ring_nf
  have hrearr :
      (2 * Real.pi : ℂ) ^ (-w) * Complex.Gamma w *
        (Complex.exp (Real.pi * Complex.I * w / 2) *
            ((1 : ℂ) / (a : ℂ) ^ w +
              ∑' k : ℕ, Ring.choose (-w) k * (a : ℂ) ^ k * riemannZeta (w + (k : ℂ))) +
          Complex.exp (-Real.pi * Complex.I * w / 2) *
            ∑' k : ℕ, Ring.choose (-w) k * ((-a : ℝ) : ℂ) ^ k * riemannZeta (w + (k : ℂ))) =
      (2 * Real.pi : ℂ) ^ (-w) * Complex.Gamma w *
          (Complex.exp (Real.pi * Complex.I * w / 2) * ((1 : ℂ) / (a : ℂ) ^ w)) +
      (2 * Real.pi : ℂ) ^ (-w) * Complex.Gamma w *
        (Complex.exp (Real.pi * Complex.I * w / 2) *
            (∑' k : ℕ, Ring.choose (-w) k * (a : ℂ) ^ k * riemannZeta (w + (k : ℂ))) +
          Complex.exp (-Real.pi * Complex.I * w / 2) *
            (∑' k : ℕ, Ring.choose (-w) k * ((-a : ℝ) : ℂ) ^ k * riemannZeta (w + (k : ℂ)))) := by
    ring
  rw [hfe, hrearr, hmain_term]
  congr 1
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← (hs_pos.mul_left _).tsum_add (hs_neg.mul_left _), ← tsum_mul_left]
  refine tsum_congr fun k => lindelof_term_match hz k

/-! ### Section 3: Topology of the domains and analytic continuation of Lindelöf -/

private def posIntCompl : Set ℂ :=
  {z : ℂ | ∀ m : ℕ, z ≠ ((m + 1 : ℕ) : ℂ)}

private lemma isOpen_posIntCompl : IsOpen posIntCompl := by
  rw [Metric.isOpen_iff]
  intro z hz
  by_cases him : z.im = 0
  · let m₀ : ℕ := Nat.floor z.re
    have hne1 : z ≠ ((m₀ + 1 : ℕ) : ℂ) := hz m₀
    let d1 : ℝ := |z.re - ((m₀ + 1 : ℕ) : ℝ)|
    have hd1 : 0 < d1 := by
      refine abs_pos.mpr fun h => hne1 ?_
      apply Complex.ext
      · simp only [natCast_re]; linarith
      · simp [him]
    by_cases hm0 : m₀ = 0
    · refine ⟨min (1 / 2) d1, lt_min (by norm_num) hd1, fun w hw m hwm => ?_⟩
      subst hwm
      have hdist : ‖((m + 1 : ℕ) : ℂ) - z‖ < min (1 / 2) d1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hre_dist : |((m + 1 : ℕ) : ℝ) - z.re| < d1 := by
        have hlt := lt_of_lt_of_le hdist (min_le_right _ _)
        have habs := Complex.abs_re_le_norm (((m + 1 : ℕ) : ℂ) - z)
        simp only [sub_re, natCast_re] at habs
        exact lt_of_le_of_lt habs hlt
      have hz_lt1 : z.re < 1 := by
        have hlt : z.re < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one z.re
        rw [hm0] at hlt; simpa using hlt
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hd1_eq : d1 = 1 - z.re := by
        dsimp only [d1]; rw [hm0]; simp; rw [abs_of_neg (by linarith)]; ring
      rw [hd1_eq, abs_of_pos (by linarith)] at hre_dist
      linarith
    · have hne0 : z ≠ ((m₀ : ℕ) : ℂ) := by
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        rw [hm']
        exact hz m'
      let d0 : ℝ := |z.re - (m₀ : ℝ)|
      have hd0 : 0 < d0 := by
        refine abs_pos.mpr fun h => hne0 ?_
        apply Complex.ext
        · simp only [natCast_re]; linarith
        · simp [him]
      refine ⟨min d0 d1, lt_min hd0 hd1, fun w hw m hwm => ?_⟩
      subst hwm
      have hdist : ‖((m + 1 : ℕ) : ℂ) - z‖ < min d0 d1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hre_dist : |((m + 1 : ℕ) : ℝ) - z.re| < min d0 d1 := by
        have habs := Complex.abs_re_le_norm (((m + 1 : ℕ) : ℂ) - z)
        simp only [sub_re, natCast_re] at habs
        exact lt_of_le_of_lt habs hdist
      have hfloor_le : (m₀ : ℝ) ≤ z.re :=
        Nat.floor_le (by
          by_contra hneg
          push Not at hneg
          exact hm0 (Nat.floor_eq_zero.mpr (by linarith)))
      have hfloor_lt : z.re < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one z.re
      have hd0_eq : d0 = z.re - (m₀ : ℝ) := by
        dsimp only [d0]; rw [abs_of_nonneg (by linarith)]
      have hd1_eq : d1 = (m₀ : ℝ) + 1 - z.re := by
        dsimp only [d1]; push_cast; rw [abs_of_neg (by linarith)]; ring
      rcases le_or_gt (m + 1) m₀ with hle | hgt
      · have hle' : ((m + 1 : ℕ) : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hle
        have hlt := lt_of_lt_of_le hre_dist (min_le_left _ _)
        rw [hd0_eq, abs_of_nonpos (by linarith)] at hlt
        linarith
      · have hge' : (m₀ : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hgt
        have hlt := lt_of_lt_of_le hre_dist (min_le_right _ _)
        rw [hd1_eq, abs_of_nonneg (by linarith)] at hlt
        linarith
  · refine ⟨|z.im|, abs_pos.mpr him, fun w hw m hwm => ?_⟩
    subst hwm
    have hdist : ‖((m + 1 : ℕ) : ℂ) - z‖ < |z.im| := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    have habs := Complex.abs_im_le_norm (((m + 1 : ℕ) : ℂ) - z)
    simp only [sub_im, natCast_im, zero_sub, abs_neg] at habs
    linarith

private lemma isOpen_z_domain (s : ℂ) : IsOpen (z_domain s) := by
  have heq : z_domain s = posIntCompl ∩ {z : ℂ | z ≠ 2 - s} := by
    ext z
    simp only [z_domain, posIntCompl, Set.mem_inter_iff, Set.mem_ofPred_eq, ne_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 (by rw [h]; ring)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 (by linear_combination h)⟩
  rw [heq]
  exact isOpen_posIntCompl.inter isOpen_ne

private lemma isOpen_D_half_domain : IsOpen D_half_domain := by
  have heq : D_half_domain =
      {s : ℂ | s ≠ (3 / 2 : ℂ)} ∩ ((fun s : ℂ => 2 - s) ⁻¹' posIntCompl) := by
    ext s
    simp only [D_half_domain, posIntCompl, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_ofPred_eq, ne_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun m hm => h2 m ?_⟩
      push_cast at hm
      linear_combination -hm
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun k hk => h2 k ?_⟩
      push_cast
      linear_combination -hk
  rw [heq]
  exact isOpen_ne.inter (isOpen_posIntCompl.preimage (continuous_const.sub continuous_id))

private lemma rank_real_complex_gt_one : (1 : Cardinal) < Module.rank ℝ ℂ := by
  rw [← Module.finrank_eq_rank ℝ ℂ, Complex.finrank_real_complex]
  norm_num

private lemma isPreconnected_of_countable_compl {U : Set ℂ} (hU : Uᶜ.Countable) :
    IsPreconnected U := by
  have h := hU.isConnected_compl_of_one_lt_rank rank_real_complex_gt_one
  simpa only [compl_compl] using h.isPreconnected

private lemma isPreconnected_posIntCompl : IsPreconnected posIntCompl := by
  refine isPreconnected_of_countable_compl ?_
  have hsub : posIntComplᶜ ⊆ Set.range (fun m : ℕ => ((m + 1 : ℕ) : ℂ)) := by
    intro z hz
    simp only [Set.mem_compl_iff, posIntCompl, Set.mem_ofPred_eq, not_forall, not_not] at hz
    exact hz.imp fun m hm => hm.symm
  exact (Set.countable_range _).mono hsub

private lemma isPreconnected_z_domain (s : ℂ) : IsPreconnected (z_domain s) := by
  refine isPreconnected_of_countable_compl ?_
  have hsub : (z_domain s)ᶜ ⊆
      Set.range (fun m : ℕ => ((m + 1 : ℕ) : ℂ)) ∪ {2 - s} := by
    intro z hz
    simp only [Set.mem_compl_iff, z_domain, Set.mem_ofPred_eq, not_and, not_not] at hz
    by_cases h1 : ∀ m : ℕ, z ≠ ((m + 1 : ℕ) : ℂ)
    · right
      simp only [Set.mem_singleton_iff]
      have h2 : s + z = 2 := hz h1
      linear_combination h2
    · left
      push Not at h1
      exact h1.imp fun m hm => hm.symm
  exact ((Set.countable_range _).union (Set.countable_singleton _)).mono hsub

private lemma isPreconnected_D_half_domain : IsPreconnected D_half_domain := by
  refine isPreconnected_of_countable_compl ?_
  have hsub : D_half_domainᶜ ⊆
      {3 / 2} ∪ Set.range (fun k : ℕ => 1 - (k : ℂ)) := by
    intro s hs
    simp only [Set.mem_compl_iff, D_half_domain, Set.mem_ofPred_eq, not_and, not_forall,
      not_not] at hs
    by_cases h1 : s = 3 / 2
    · left; exact h1
    · right
      have h2 := hs h1
      exact h2.imp fun k hk => hk.symm
  exact ((Set.countable_singleton _).union (Set.countable_range _)).mono hsub

private lemma lindelof_summable_norm {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) (z : ℂ) :
    Summable (fun k : ℕ =>
      ‖(riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) *
        (2 * Real.pi * Complex.I * (a : ℂ)) ^ k‖) := by
  obtain ⟨K, M, C, hC, hbound⟩ := exists_uniform_coeff_bound z 1 one_pos
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (((summable_nat_add_iff K).mpr (summable_pow_add_one_mul_half M)).mul_left C)
  intro m
  have hb := hbound z (Metric.mem_ball_self one_pos) (m + K) (Nat.le_add_left K m)
  rw [show (2 * Real.pi * Complex.I * (a : ℂ)) ^ (m + K) =
      (2 * Real.pi * Complex.I) ^ (m + K) * (a : ℂ) ^ (m + K) by rw [mul_pow],
    ← mul_assoc, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  have ha_pow : a ^ (m + K) ≤ (1 / 2 : ℝ) ^ (m + K) := pow_le_pow_left₀ ha0.le ha1 _
  calc
    ‖(riemannZeta (z - ((m + K : ℕ) : ℂ)) / ((m + K).factorial : ℂ)) *
        (2 * Real.pi * Complex.I) ^ (m + K)‖ * a ^ (m + K)
        ≤ (C * ((((m + K : ℕ) : ℝ) + 1) ^ M)) * ((1 / 2 : ℝ) ^ (m + K)) :=
          mul_le_mul hb ha_pow (by positivity) (by positivity)
    _ = C * (((((m + K : ℕ) : ℝ) + 1) ^ M) * ((1 / 2 : ℝ) ^ (m + K))) := by ring

private lemma differentiableOn_lindelof_rhs {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) :
    DifferentiableOn ℂ
      (fun z : ℂ =>
        Complex.Gamma (1 - z) * ((2 * Real.pi * a : ℝ) : ℂ) ^ (z - 1) *
          Complex.exp (Complex.I * Real.pi * (1 - z) / 2) +
        ∑' k : ℕ, (riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) *
          (2 * Real.pi * Complex.I * (a : ℂ)) ^ k)
      posIntCompl := by
  intro z₀ hz₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_posIntCompl z₀ hz₀
  obtain ⟨K, M, C, hC, hbound⟩ := exists_uniform_coeff_bound z₀ r hr
  have h1 : DifferentiableAt ℂ
      (fun z : ℂ =>
        Complex.Gamma (1 - z) * ((2 * Real.pi * a : ℝ) : ℂ) ^ (z - 1) *
          Complex.exp (Complex.I * Real.pi * (1 - z) / 2)) z₀ := by
    have hG : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (1 - z)) z₀ := by
      refine (Complex.differentiableAt_Gamma (1 - z₀) fun m hm => hz₀ m ?_).comp z₀
        (differentiableAt_const _ |>.sub differentiableAt_id)
      push_cast; linear_combination -hm
    have hP : DifferentiableAt ℂ (fun z : ℂ => ((2 * Real.pi * a : ℝ) : ℂ) ^ (z - 1)) z₀ := by
      have hpos : (0 : ℝ) < 2 * Real.pi * a := by positivity
      exact (differentiableAt_const _).cpow
        (differentiableAt_id.sub (differentiableAt_const _)) (Or.inl (by simp [hpos]))
    have hE : DifferentiableAt ℂ
        (fun z : ℂ => Complex.exp (Complex.I * Real.pi * (1 - z) / 2)) z₀ :=
      Complex.differentiableAt_exp.comp z₀
        (((differentiableAt_const _).mul
          ((differentiableAt_const _).sub differentiableAt_id)).div_const _)
    exact (hG.mul hP).mul hE
  have hsplit : ∀ z ∈ Metric.ball z₀ r,
      (∑' k : ℕ, (riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) *
        (2 * Real.pi * Complex.I * (a : ℂ)) ^ k) =
      (∑ k ∈ Finset.range K, (riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) *
        (2 * Real.pi * Complex.I * (a : ℂ)) ^ k) +
      (∑' m : ℕ, (riemannZeta (z - ((m + K : ℕ) : ℂ)) / ((m + K).factorial : ℂ)) *
        (2 * Real.pi * Complex.I * (a : ℂ)) ^ (m + K)) := fun z _ =>
    ((lindelof_summable_norm ha0 ha1 z).of_norm.sum_add_tsum_nat_add K).symm
  have hfin : DifferentiableOn ℂ
      (fun z : ℂ => ∑ k ∈ Finset.range K, (riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) *
        (2 * Real.pi * Complex.I * (a : ℂ)) ^ k)
      (Metric.ball z₀ r) := by
    refine DifferentiableOn.fun_sum fun k _ z hz => ?_
    have hz' : z ∈ posIntCompl := hball hz
    have hne1 : z - (k : ℂ) ≠ 1 := fun h => hz' k (by push_cast; linear_combination h)
    have hdz : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (w - (k : ℂ))) z :=
      (differentiableAt_riemannZeta hne1).comp z
        (differentiableAt_id.sub (differentiableAt_const _))
    exact ((hdz.div_const _).mul_const _).differentiableWithinAt
  have htail : DifferentiableOn ℂ
      (fun z : ℂ => ∑' m : ℕ,
        (riemannZeta (z - ((m + K : ℕ) : ℂ)) / ((m + K).factorial : ℂ)) *
          (2 * Real.pi * Complex.I * (a : ℂ)) ^ (m + K))
      (Metric.ball z₀ r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun m : ℕ => C * ((((m + K : ℕ) : ℝ) + 1) ^ M) * ((1 / 2 : ℝ) ^ (m + K)))
      (((summable_nat_add_iff K).mpr (summable_pow_add_one_mul_half M)).mul_left C |>.congr
        fun m => by ring)
      (fun m z hz => ?_) Metric.isOpen_ball ?_
    · have hz' : z ∈ posIntCompl := hball hz
      have hne1 : z - ((m + K : ℕ) : ℂ) ≠ 1 := fun h =>
        hz' (m + K) (by push_cast at h ⊢; linear_combination h)
      have hdz : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (w - ((m + K : ℕ) : ℂ))) z :=
        (differentiableAt_riemannZeta hne1).comp z
          (differentiableAt_id.sub (differentiableAt_const _))
      exact ((hdz.div_const _).mul_const _).differentiableWithinAt
    · intro m z hz
      have hb := hbound z hz (m + K) (Nat.le_add_left K m)
      rw [show (2 * Real.pi * Complex.I * (a : ℂ)) ^ (m + K) =
          (2 * Real.pi * Complex.I) ^ (m + K) * (a : ℂ) ^ (m + K) by rw [mul_pow],
        ← mul_assoc, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
      have ha_pow : a ^ (m + K) ≤ (1 / 2 : ℝ) ^ (m + K) := pow_le_pow_left₀ ha0.le ha1 _
      calc
        ‖(riemannZeta (z - ((m + K : ℕ) : ℂ)) / ((m + K).factorial : ℂ)) *
            (2 * Real.pi * Complex.I) ^ (m + K)‖ * a ^ (m + K)
            ≤ (C * ((((m + K : ℕ) : ℝ) + 1) ^ M)) * ((1 / 2 : ℝ) ^ (m + K)) :=
              mul_le_mul hb ha_pow (by positivity) (by positivity)
        _ = C * ((((m + K : ℕ) : ℝ) + 1) ^ M) * ((1 / 2 : ℝ) ^ (m + K)) := by ring
  have htsum_diff : DifferentiableAt ℂ
      (fun z : ℂ => ∑' k : ℕ, (riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) *
        (2 * Real.pi * Complex.I * (a : ℂ)) ^ k) z₀ :=
    ((hfin.add htail).congr hsplit).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  exact (h1.add htsum_diff).differentiableWithinAt

private lemma unitAddCircle_ne_zero_of_pos_le_half {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) :
    (a : UnitAddCircle) ≠ 0 := by
  intro h
  change (QuotientAddGroup.mk a : UnitAddCircle) = QuotientAddGroup.mk 0 at h
  rw [QuotientAddGroup.eq] at h
  simp only [add_zero] at h
  obtain ⟨n, hn⟩ := h
  have hn' : (n : ℝ) = -a := by simpa using hn
  have h1 : (-1 : ℝ) < (n : ℝ) := by linarith
  have h2 : (n : ℝ) < 0 := by linarith
  have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
  have h2' : n < (0 : ℤ) := by exact_mod_cast h2
  omega

/-- Lindelöf's formula for `expZeta (a : UnitAddCircle) z` for ALL `z ∉ ℤ≥1` and `0 < a ≤ 1/2`. -/
private lemma lindelof_formula {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    {z : ℂ} (hz : z ∈ posIntCompl) :
    HurwitzZeta.expZeta (a : UnitAddCircle) z =
      Complex.Gamma (1 - z) * ((2 * Real.pi * a : ℝ) : ℂ) ^ (z - 1) *
        Complex.exp (Complex.I * Real.pi * (1 - z) / 2) +
      ∑' k : ℕ, (riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) *
        (2 * Real.pi * Complex.I * (a : ℂ)) ^ k := by
  have ha_ne : (a : UnitAddCircle) ≠ 0 := unitAddCircle_ne_zero_of_pos_le_half ha0 ha1
  have hLHS : AnalyticOnNhd ℂ (fun w : ℂ => HurwitzZeta.expZeta (a : UnitAddCircle) w)
      posIntCompl :=
    ((HurwitzZeta.differentiable_expZeta_of_ne_zero ha_ne).differentiableOn).analyticOnNhd
      isOpen_posIntCompl
  have hRHS : AnalyticOnNhd ℂ
      (fun w : ℂ =>
        Complex.Gamma (1 - w) * ((2 * Real.pi * a : ℝ) : ℂ) ^ (w - 1) *
          Complex.exp (Complex.I * Real.pi * (1 - w) / 2) +
        ∑' k : ℕ, (riemannZeta (w - (k : ℂ)) / (k.factorial : ℂ)) *
          (2 * Real.pi * Complex.I * (a : ℂ)) ^ k)
      posIntCompl :=
    (differentiableOn_lindelof_rhs ha0 ha1).analyticOnNhd isOpen_posIntCompl
  have hm1_mem : (-1 : ℂ) ∈ posIntCompl := by
    intro m h
    have h' : (-1 : ℂ).re = (((m + 1 : ℕ) : ℂ)).re := congrArg Complex.re h
    simp only [neg_re, one_re, natCast_re] at h'
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hev :
      (fun w : ℂ => HurwitzZeta.expZeta (a : UnitAddCircle) w) =ᶠ[𝓝 (-1 : ℂ)]
      (fun w : ℂ =>
        Complex.Gamma (1 - w) * ((2 * Real.pi * a : ℝ) : ℂ) ^ (w - 1) *
          Complex.exp (Complex.I * Real.pi * (1 - w) / 2) +
        ∑' k : ℕ, (riemannZeta (w - (k : ℂ)) / (k.factorial : ℂ)) *
          (2 * Real.pi * Complex.I * (a : ℂ)) ^ k) := by
    have hopen : IsOpen {w : ℂ | w.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    filter_upwards [hopen.mem_nhds (by simp : (-1 : ℂ) ∈ {w : ℂ | w.re < 0})] with w hw
    exact lindelof_of_re_lt_zero ha0 ha1 hw
  exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS isPreconnected_posIntCompl hm1_mem hev hz

/-! ### Section 4: Proof of the 8 clauses of `main` -/

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (x : ℂ)).re = 0 := by
    rw [show (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    simp only [mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_self]
  rw [hre, Real.exp_zero]

private lemma inner_sum_eq_expZeta (c : ℕ) {z : ℂ} (hz : 1 < z.re) :
    (∑' n : ℕ, e (((n + 1 : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℂ) ^ z) =
      HurwitzZeta.expZeta ((1 / ((c + 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle) z := by
  have hs := HurwitzZeta.hasSum_expZeta_of_one_lt_re (1 / ((c + 1 : ℕ) : ℝ)) hz
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add]
  have hz_ne : z ≠ 0 := Complex.ne_zero_of_one_lt_re hz
  simp only [Nat.cast_zero, zero_cpow hz_ne, div_zero, zero_add]
  refine tsum_congr fun n => ?_
  unfold e
  congr 2
  push_cast
  ring

private lemma summable_outer_expZeta {s z : ℂ} (hs : 1 < s.re) (hz : 1 < z.re) :
    Summable (fun c : ℕ =>
      (1 / ((c + 1 : ℕ) : ℂ) ^ s) *
        HurwitzZeta.expZeta ((1 / ((c + 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle) z) := by
  have hsum_n : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ z.re)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hz)
  let Bz : ℝ := ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ z.re)⁻¹
  have hexp_bound : ∀ c : ℕ,
      ‖HurwitzZeta.expZeta ((1 / ((c + 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle) z‖ ≤ Bz := by
    intro c
    rw [← inner_sum_eq_expZeta c hz]
    have hle : ∀ n : ℕ,
        ‖e (((n + 1 : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℂ) ^ z‖ ≤
          (((n + 1 : ℕ) : ℝ) ^ z.re)⁻¹ := by
      intro n
      rw [norm_div, norm_e, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), one_div]
    have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum_n
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hsum_n)
  have hsum_cs : Summable (fun c : ℕ => (((c + 1 : ℕ) : ℝ) ^ s.re)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hs)
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (hsum_cs.mul_right Bz))
  intro c
  rw [norm_mul, norm_one_div_nat_cpow (c + 1) (Nat.succ_pos c)]
  exact mul_le_mul_of_nonneg_left (hexp_bound c) (by positivity)

private lemma c_term_lindelof (c : ℕ) (s : ℂ) {z : ℂ} (hz_dom : z ∈ posIntCompl) :
    (1 / ((c + 2 : ℕ) : ℂ) ^ s) *
      HurwitzZeta.expZeta ((1 / ((c + 2 : ℕ) : ℝ) : ℝ) : UnitAddCircle) z =
    Complex.Gamma (1 - z) * ((2 * Real.pi : ℂ) ^ (z - 1)) *
      Complex.exp (Complex.I * Real.pi * (1 - z) / 2) *
        ((1 : ℂ) / ((c + 2 : ℕ) : ℂ) ^ (s + z - 1)) +
    ∑' k : ℕ, (riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) *
      (2 * Real.pi * Complex.I) ^ k * ((1 : ℂ) / ((c + 2 : ℕ) : ℂ) ^ (s + (k : ℂ))) := by
  have ha0 : (0 : ℝ) < 1 / ((c + 2 : ℕ) : ℝ) := by positivity
  have ha1 : 1 / ((c + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ ((c + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ c + 2)
    linarith
  rw [lindelof_formula ha0 ha1 hz_dom, mul_add, ← tsum_mul_left]
  congr 1
  · have h2pi_pos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hc_pos : (0 : ℝ) < ((c + 2 : ℕ) : ℝ) := by positivity
    have hc_ne : ((c + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
    have hc_cast : (((c + 2 : ℕ) : ℝ) : ℂ) = ((c + 2 : ℕ) : ℂ) := by push_cast; rfl
    have hpow :
        ((2 * Real.pi * (1 / ((c + 2 : ℕ) : ℝ)) : ℝ) : ℂ) ^ (z - 1) =
          ((2 * Real.pi : ℂ) ^ (z - 1)) * (((c + 2 : ℕ) : ℂ) ^ (1 - z)) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg h2pi_pos ha0.le]
      congr 1
      · push_cast; rfl
      · rw [one_div, Complex.ofReal_inv, hc_cast, Complex.inv_cpow_eq_ite]
        have harg : (((c + 2 : ℕ) : ℂ)).arg ≠ Real.pi := by
          rw [← hc_cast, Complex.arg_ofReal_of_nonneg hc_pos.le]
          exact Real.pi_ne_zero.symm
        rw [if_neg harg, ← Complex.cpow_neg]
        congr 1; ring
    rw [hpow]
    have hcomb_c :
        (1 / ((c + 2 : ℕ) : ℂ) ^ s) * (((c + 2 : ℕ) : ℂ) ^ (1 - z)) =
          (1 : ℂ) / ((c + 2 : ℕ) : ℂ) ^ (s + z - 1) := by
      rw [one_div, one_div, ← Complex.cpow_neg, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hc_ne]
      congr 1; ring
    calc
      (1 / ((c + 2 : ℕ) : ℂ) ^ s) *
          (Complex.Gamma (1 - z) *
            ((2 * Real.pi : ℂ) ^ (z - 1) * ((c + 2 : ℕ) : ℂ) ^ (1 - z)) *
            Complex.exp (Complex.I * Real.pi * (1 - z) / 2))
          = Complex.Gamma (1 - z) * (2 * Real.pi : ℂ) ^ (z - 1) *
              Complex.exp (Complex.I * Real.pi * (1 - z) / 2) *
              ((1 / ((c + 2 : ℕ) : ℂ) ^ s) * ((c + 2 : ℕ) : ℂ) ^ (1 - z)) := by ring
      _ = _ := by rw [hcomb_c]
  · refine tsum_congr fun k => ?_
    have hc_pos : (0 : ℝ) < ((c + 2 : ℕ) : ℝ) := by positivity
    have hc_ne : ((c + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
    rw [show (2 * Real.pi * Complex.I * ((1 / ((c + 2 : ℕ) : ℝ) : ℝ) : ℂ)) ^ k =
        (2 * Real.pi * Complex.I) ^ k * ((1 : ℂ) / ((c + 2 : ℕ) : ℂ) ^ k) by
          rw [mul_pow, Complex.ofReal_div, Complex.ofReal_one, div_pow, one_pow]
          push_cast; rfl]
    rw [Complex.cpow_add _ _ hc_ne, Complex.cpow_natCast]
    ring

private noncomputable def coeffZ (z : ℂ) (k : ℕ) : ℂ :=
  (riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) * (2 * Real.pi * Complex.I) ^ k

private noncomputable def ckTerm (s z : ℂ) (c k : ℕ) : ℂ :=
  coeffZ z k * ((1 : ℂ) / ((c + 2 : ℕ) : ℂ) ^ (s + (k : ℂ)))

private lemma summable_norm_coeffZ_half (z : ℂ) :
    Summable (fun k : ℕ => ‖coeffZ z k‖ * ((1 / 2 : ℝ) ^ k)) := by
  obtain ⟨K, M, C, hC, hbound⟩ := exists_uniform_coeff_bound z 1 one_pos
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (((summable_nat_add_iff K).mpr (summable_pow_add_one_mul_half M)).mul_left C)
  intro m
  have hb : ‖coeffZ z (m + K)‖ ≤ C * ((((m + K : ℕ) : ℝ) + 1) ^ M) :=
    hbound z (Metric.mem_ball_self one_pos) (m + K) (Nat.le_add_left K m)
  calc
    ‖coeffZ z (m + K)‖ * ((1 / 2 : ℝ) ^ (m + K))
        ≤ (C * ((((m + K : ℕ) : ℝ) + 1) ^ M)) * ((1 / 2 : ℝ) ^ (m + K)) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
    _ = C * (((((m + K : ℕ) : ℝ) + 1) ^ M) * ((1 / 2 : ℝ) ^ (m + K))) := by ring

private lemma norm_ckTerm_le (s z : ℂ) (c k : ℕ) :
    ‖ckTerm s z c k‖ ≤ (((c + 2 : ℕ) : ℝ) ^ s.re)⁻¹ * (‖coeffZ z k‖ * ((1 / 2 : ℝ) ^ k)) := by
  unfold ckTerm
  rw [norm_mul, norm_one_div_nat_cpow (c + 2) (Nat.succ_pos (c + 1)), add_re, natCast_re,
    Real.rpow_add (by positivity : (0 : ℝ) < (c + 2 : ℕ)), Real.rpow_natCast, mul_inv]
  have hc2 : (2 : ℝ) ≤ ((c + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 c
  have h2 : (((c + 2 : ℕ) : ℝ) ^ k)⁻¹ ≤ (1 / 2 : ℝ) ^ k := by
    rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hc2 k)
  calc
    ‖coeffZ z k‖ * ((((c + 2 : ℕ) : ℝ) ^ s.re)⁻¹ * (((c + 2 : ℕ) : ℝ) ^ k)⁻¹)
        = (((c + 2 : ℕ) : ℝ) ^ s.re)⁻¹ * (‖coeffZ z k‖ * (((c + 2 : ℕ) : ℝ) ^ k)⁻¹) := by ring
    _ ≤ (((c + 2 : ℕ) : ℝ) ^ s.re)⁻¹ * (‖coeffZ z k‖ * ((1 / 2 : ℝ) ^ k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity)

private lemma summable_ckTerm_norm {s : ℂ} (hs : 1 < s.re) (z : ℂ) :
    Summable (fun p : ℕ × ℕ => ‖ckTerm s z p.1 p.2‖) := by
  have hsum_cs : Summable (fun c : ℕ => (((c + 2 : ℕ) : ℝ) ^ s.re)⁻¹) :=
    (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow_inv.mpr hs)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => norm_ckTerm_le s z p.1 p.2)
    (hsum_cs.mul_of_nonneg (summable_norm_coeffZ_half z)
      (fun _ => by positivity) (fun _ => by positivity))

private lemma summable_ckTerm_row_tsum {s : ℂ} (hs : 1 < s.re) (z : ℂ) :
    Summable (fun c : ℕ => ∑' k : ℕ, ckTerm s z c k) := by
  have hsum_cs : Summable (fun c : ℕ => (((c + 2 : ℕ) : ℝ) ^ s.re)⁻¹) :=
    (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow_inv.mpr hs)
  have hsum_k := summable_norm_coeffZ_half z
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (hsum_cs.mul_right (∑' k : ℕ, ‖coeffZ z k‖ * ((1 / 2 : ℝ) ^ k))))
  intro c
  have hrow_n : Summable (fun k : ℕ => ‖ckTerm s z c k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_ckTerm_le s z c k)
      (hsum_k.mul_left _)
  calc
    ‖∑' k : ℕ, ckTerm s z c k‖ ≤ ∑' k : ℕ, ‖ckTerm s z c k‖ := norm_tsum_le_tsum_norm hrow_n
    _ ≤ ∑' k : ℕ, (((c + 2 : ℕ) : ℝ) ^ s.re)⁻¹ * (‖coeffZ z k‖ * ((1 / 2 : ℝ) ^ k)) :=
        hrow_n.tsum_le_tsum (fun k => norm_ckTerm_le s z c k) (hsum_k.mul_left _)
    _ = (((c + 2 : ℕ) : ℝ) ^ s.re)⁻¹ * ∑' k : ℕ, ‖coeffZ z k‖ * ((1 / 2 : ℝ) ^ k) :=
        tsum_mul_left

private lemma D_series_eq_D_cont {s z : ℂ} (hs : 1 < s.re) (hz : 1 < z.re)
    (hz_dom : z ∈ posIntCompl) :
    D_cont s z = D_series s z := by
  have hser :
      D_series s z =
        ∑' c : ℕ, (1 / ((c + 1 : ℕ) : ℂ) ^ s) *
          HurwitzZeta.expZeta ((1 / ((c + 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle) z := by
    unfold D_series
    exact tsum_congr fun c => by rw [inner_sum_eq_expZeta c hz]
  rw [hser, (summable_outer_expZeta hs hz).tsum_eq_zero_add]
  have hc0 :
      (1 / ((0 + 1 : ℕ) : ℂ) ^ s) *
        HurwitzZeta.expZeta ((1 / ((0 + 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle) z =
        riemannZeta z := by
    simp only [Nat.zero_add, Nat.cast_one, one_cpow, div_one, one_mul]
    have h10 : ((1 : ℝ) : UnitAddCircle) = 0 := by
      change (QuotientAddGroup.mk (1 : ℝ) : UnitAddCircle) = QuotientAddGroup.mk 0
      rw [QuotientAddGroup.eq]
      exact ⟨-1, by simp⟩
    rw [h10, HurwitzZeta.expZeta_zero]
  rw [hc0]
  have hsz_re : 1 < (s + z - 1).re := by simp; linarith
  have hsum_gam : Summable (fun c : ℕ =>
      Complex.Gamma (1 - z) * ((2 * Real.pi : ℂ) ^ (z - 1)) *
        Complex.exp (Complex.I * Real.pi * (1 - z) / 2) *
          ((1 : ℂ) / ((c + 2 : ℕ) : ℂ) ^ (s + z - 1))) :=
    ((summable_nat_add_iff 2).mpr (Complex.summable_one_div_nat_cpow.mpr hsz_re)).mul_left _
  have hsum_prod_F : Summable (Function.uncurry (ckTerm s z)) := (summable_ckTerm_norm hs z).of_norm
  have hrow_F : ∀ c : ℕ, Summable (ckTerm s z c) := fun c =>
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_ckTerm_le s z c k)
      ((summable_norm_coeffZ_half z).mul_left _)).of_norm
  have hcol_F : ∀ k : ℕ, Summable (fun c : ℕ => ckTerm s z c k) := fun k => by
    have hsk_re : 1 < (s + (k : ℂ)).re := by
      simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ((summable_nat_add_iff 2).mpr
      (Complex.summable_one_div_nat_cpow.mpr hsk_re)).mul_left (coeffZ z k)
  have hcongr : ∀ c : ℕ,
      (1 / ((c + 2 : ℕ) : ℂ) ^ s) *
        HurwitzZeta.expZeta ((1 / ((c + 2 : ℕ) : ℝ) : ℝ) : UnitAddCircle) z =
      Complex.Gamma (1 - z) * ((2 * Real.pi : ℂ) ^ (z - 1)) *
        Complex.exp (Complex.I * Real.pi * (1 - z) / 2) *
          ((1 : ℂ) / ((c + 2 : ℕ) : ℂ) ^ (s + z - 1)) +
      ∑' k : ℕ, ckTerm s z c k := fun c => c_term_lindelof c s hz_dom
  have hshift_eq :
      (∑' c : ℕ, (1 / ((c + 1 + 1 : ℕ) : ℂ) ^ s) *
        HurwitzZeta.expZeta ((1 / ((c + 1 + 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle) z) =
      Complex.Gamma (1 - z) * ((2 * Real.pi : ℂ) ^ (z - 1)) *
        Complex.exp (Complex.I * Real.pi * (1 - z) / 2) * (riemannZeta (s + z - 1) - 1) +
      ∑' k : ℕ, (riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) *
        (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1) := by
    rw [tsum_congr hcongr, hsum_gam.tsum_add (summable_ckTerm_row_tsum hs z), tsum_mul_left,
      ← riemannZeta_sub_one_eq_tsum hsz_re, (hsum_prod_F.tsum_comm' hrow_F hcol_F).symm]
    congr 1
    refine tsum_congr fun k => ?_
    have hsk_re : 1 < (s + (k : ℂ)).re := by
      simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
    unfold ckTerm coeffZ
    rw [tsum_mul_left, ← riemannZeta_sub_one_eq_tsum hsk_re]
  rw [hshift_eq]
  unfold D_cont
  ring

private lemma summable_norm_D_cont_series {s : ℂ} (hs : 1 < s.re) (z : ℂ) :
    Summable (fun k : ℕ =>
      ‖(riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) *
        (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1)‖) := by
  obtain ⟨K, M, C, hC, hbound⟩ := exists_uniform_coeff_bound z 1 one_pos
  let Cs : ℝ := ∑' c : ℕ, (((c + 2 : ℕ) : ℝ) ^ s.re)⁻¹
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (((summable_nat_add_iff K).mpr (summable_pow_add_one_mul_half M)).mul_left (C * Cs))
  intro m
  have hb := hbound z (Metric.mem_ball_self one_pos) (m + K) (Nat.le_add_left K m)
  have hzb := norm_riemannZeta_sub_one_le_of_one_lt_re hs (m + K)
  rw [norm_mul]
  calc
    ‖(riemannZeta (z - ((m + K : ℕ) : ℂ)) / ((m + K).factorial : ℂ)) *
        (2 * Real.pi * Complex.I) ^ (m + K)‖ * ‖riemannZeta (s + ((m + K : ℕ) : ℂ)) - 1‖
        ≤ (C * ((((m + K : ℕ) : ℝ) + 1) ^ M)) * (Cs * ((1 / 2 : ℝ) ^ (m + K))) :=
          mul_le_mul hb hzb (norm_nonneg _) (by positivity)
    _ = C * Cs * (((((m + K : ℕ) : ℝ) + 1) ^ M) * ((1 / 2 : ℝ) ^ (m + K))) := by ring

private lemma differentiableOn_D_cont_z {s : ℂ} (hs : 1 < s.re) :
    DifferentiableOn ℂ (fun z => D_cont s z) (z_domain s) := by
  intro z₀ hz₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_z_domain s) z₀ hz₀
  obtain ⟨K, M, C, hC, hbound⟩ := exists_uniform_coeff_bound z₀ r hr
  let Cs : ℝ := ∑' c : ℕ, (((c + 2 : ℕ) : ℝ) ^ s.re)⁻¹
  have hz0_ne1 : z₀ ≠ 1 := by simpa using hz₀.1 0
  have h1 : DifferentiableAt ℂ riemannZeta z₀ := differentiableAt_riemannZeta hz0_ne1
  have h2 : DifferentiableAt ℂ
      (fun z : ℂ =>
        Complex.Gamma (1 - z) * ((2 * Real.pi : ℂ) ^ (z - 1)) *
          Complex.exp (Complex.I * Real.pi * (1 - z) / 2) * (riemannZeta (s + z - 1) - 1)) z₀ := by
    have hG : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (1 - z)) z₀ := by
      refine (Complex.differentiableAt_Gamma (1 - z₀) fun m hm => hz₀.1 m ?_).comp z₀
        (differentiableAt_const _ |>.sub differentiableAt_id)
      push_cast; linear_combination -hm
    have hP : DifferentiableAt ℂ (fun z : ℂ => (2 * Real.pi : ℂ) ^ (z - 1)) z₀ := by
      have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
      exact (differentiableAt_const _).cpow
        (differentiableAt_id.sub (differentiableAt_const _))
        (Or.inl (by simp [hpos]))
    have hE : DifferentiableAt ℂ
        (fun z : ℂ => Complex.exp (Complex.I * Real.pi * (1 - z) / 2)) z₀ :=
      Complex.differentiableAt_exp.comp z₀
        (((differentiableAt_const _).mul
          ((differentiableAt_const _).sub differentiableAt_id)).div_const _)
    have hZ : DifferentiableAt ℂ (fun z : ℂ => riemannZeta (s + z - 1) - 1) z₀ := by
      have hne1 : s + z₀ - 1 ≠ 1 := fun h => hz₀.2 (by linear_combination h)
      exact ((differentiableAt_riemannZeta hne1).comp z₀
        (((differentiableAt_const _).add differentiableAt_id).sub (differentiableAt_const _))).sub
        (differentiableAt_const _)
    exact ((hG.mul hP).mul hE).mul hZ
  have hsplit : ∀ z ∈ Metric.ball z₀ r,
      (∑' k : ℕ, (riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) *
        (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1)) =
      (∑ k ∈ Finset.range K, (riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) *
        (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1)) +
      (∑' m : ℕ, (riemannZeta (z - ((m + K : ℕ) : ℂ)) / ((m + K).factorial : ℂ)) *
        (2 * Real.pi * Complex.I) ^ (m + K) * (riemannZeta (s + ((m + K : ℕ) : ℂ)) - 1)) :=
    fun z _ => ((summable_norm_D_cont_series hs z).of_norm.sum_add_tsum_nat_add K).symm
  have hfin : DifferentiableOn ℂ
      (fun z : ℂ => ∑ k ∈ Finset.range K, (riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) *
        (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1))
      (Metric.ball z₀ r) := by
    refine DifferentiableOn.fun_sum fun k _ z hz => ?_
    have hz' : z ∈ z_domain s := hball hz
    have hne1 : z - (k : ℂ) ≠ 1 := fun h => hz'.1 k (by push_cast; linear_combination h)
    have hdz : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (w - (k : ℂ))) z :=
      (differentiableAt_riemannZeta hne1).comp z
        (differentiableAt_id.sub (differentiableAt_const _))
    exact (((hdz.div_const _).mul_const _).mul_const _).differentiableWithinAt
  have htail : DifferentiableOn ℂ
      (fun z : ℂ => ∑' m : ℕ,
        (riemannZeta (z - ((m + K : ℕ) : ℂ)) / ((m + K).factorial : ℂ)) *
          (2 * Real.pi * Complex.I) ^ (m + K) * (riemannZeta (s + ((m + K : ℕ) : ℂ)) - 1))
      (Metric.ball z₀ r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun m : ℕ => C * Cs * (((((m + K : ℕ) : ℝ) + 1) ^ M) * ((1 / 2 : ℝ) ^ (m + K))))
      (((summable_nat_add_iff K).mpr (summable_pow_add_one_mul_half M)).mul_left (C * Cs))
      (fun m z hz => ?_) Metric.isOpen_ball ?_
    · have hz' : z ∈ z_domain s := hball hz
      have hne1 : z - ((m + K : ℕ) : ℂ) ≠ 1 := fun h =>
        hz'.1 (m + K) (by push_cast at h ⊢; linear_combination h)
      have hdz : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (w - ((m + K : ℕ) : ℂ))) z :=
        (differentiableAt_riemannZeta hne1).comp z
          (differentiableAt_id.sub (differentiableAt_const _))
      exact (((hdz.div_const _).mul_const _).mul_const _).differentiableWithinAt
    · intro m z hz
      have hb := hbound z hz (m + K) (Nat.le_add_left K m)
      have hzb := norm_riemannZeta_sub_one_le_of_one_lt_re hs (m + K)
      rw [norm_mul]
      calc
        ‖(riemannZeta (z - ((m + K : ℕ) : ℂ)) / ((m + K).factorial : ℂ)) *
            (2 * Real.pi * Complex.I) ^ (m + K)‖ * ‖riemannZeta (s + ((m + K : ℕ) : ℂ)) - 1‖
            ≤ (C * ((((m + K : ℕ) : ℝ) + 1) ^ M)) * (Cs * ((1 / 2 : ℝ) ^ (m + K))) :=
              mul_le_mul hb hzb (norm_nonneg _) (by positivity)
        _ = C * Cs * (((((m + K : ℕ) : ℝ) + 1) ^ M) * ((1 / 2 : ℝ) ^ (m + K))) := by ring
  have h3 : DifferentiableAt ℂ
      (fun z : ℂ => ∑' k : ℕ, (riemannZeta (z - (k : ℂ)) / (k.factorial : ℂ)) *
        (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1)) z₀ :=
    ((hfin.add htail).congr hsplit).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  exact ((h1.add h2).add h3).differentiableWithinAt

private lemma half_prefactor_eq :
    Complex.Gamma (1 - (1 / 2 : ℂ)) * ((2 * Real.pi : ℂ) ^ ((1 / 2 : ℂ) - 1)) *
      Complex.exp (Complex.I * Real.pi * (1 - (1 / 2 : ℂ)) / 2) =
      (1 + Complex.I) / 2 := by
  have h12 : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
  have h12' : (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) := by norm_num
  rw [h12, h12', Complex.Gamma_one_half_eq]
  have h2pi_pow :
      (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) =
        (2 : ℂ) ^ (-(1 / 2 : ℂ)) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [show (2 * Real.pi : ℂ) = ((2 : ℝ) : ℂ) * ((Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le]
    push_cast; rfl
  have hpi_cancel : (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) = 1 := by
    have hne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [← Complex.cpow_add _ _ hne, add_neg_cancel, Complex.cpow_zero]
  have h2_pow : (2 : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [Complex.cpow_neg, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  have hexp_eq :
      Complex.exp (Complex.I * Real.pi * (1 / 2 : ℂ) / 2) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
    rw [show Complex.I * Real.pi * (1 / 2 : ℂ) / 2 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  rw [h2pi_pow, show (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
      ((2 : ℂ) ^ (-(1 / 2 : ℂ)) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ))) =
      ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ))) *
        (2 : ℂ) ^ (-(1 / 2 : ℂ)) by ring,
    hpi_cancel, one_mul, h2_pow, hexp_eq]
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  push_cast
  field_simp [hsq2]

private lemma D_cont_half_eq_D_half (s : ℂ) : D_cont s (1 / 2) = D_half s := by
  unfold D_cont D_half
  rw [half_prefactor_eq, show s + (1 / 2 : ℂ) - 1 = s - 1 / 2 by ring]

private lemma D_half_tail_differentiableOn (s₀ : ℂ) (r : ℝ) (K : ℕ)
    (hK : 2 ≤ s₀.re - r + (K : ℝ)) :
    DifferentiableOn ℂ
      (fun s : ℂ => ∑' m : ℕ,
        (riemannZeta ((1 / 2 : ℂ) - ((m + K : ℕ) : ℂ)) / ((m + K).factorial : ℂ)) *
          (2 * Real.pi * Complex.I) ^ (m + K) * (riemannZeta (s + ((m + K : ℕ) : ℂ)) - 1))
      (Metric.ball s₀ r) := by
  obtain ⟨K₀, M, C, hC, hbound⟩ := exists_uniform_coeff_bound (1 / 2 : ℂ) 1 one_pos
  let Cζ : ℝ := (2 : ℝ) ^ K * ∑' c : ℕ, (((c + 2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹
  let u : ℕ → ℝ := fun m =>
    ‖(riemannZeta ((1 / 2 : ℂ) - ((m + K : ℕ) : ℂ)) / ((m + K).factorial : ℂ)) *
      (2 * Real.pi * Complex.I) ^ (m + K)‖ * (Cζ * ((1 / 2 : ℝ) ^ (m + K)))
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff K₀]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
      (((summable_nat_add_iff (K₀ + K)).mpr (summable_pow_add_one_mul_half M)).mul_left (C * Cζ))
    intro m
    dsimp only [u]
    have hge : K₀ ≤ m + K₀ + K := by omega
    have hb := hbound (1 / 2 : ℂ) (Metric.mem_ball_self one_pos) (m + K₀ + K) hge
    calc
      ‖(riemannZeta ((1 / 2 : ℂ) - ((m + K₀ + K : ℕ) : ℂ)) / ((m + K₀ + K).factorial : ℂ)) *
          (2 * Real.pi * Complex.I) ^ (m + K₀ + K)‖ * (Cζ * ((1 / 2 : ℝ) ^ (m + K₀ + K)))
          ≤ (C * ((((m + K₀ + K : ℕ) : ℝ) + 1) ^ M)) * (Cζ * ((1 / 2 : ℝ) ^ (m + K₀ + K))) :=
            mul_le_mul_of_nonneg_right hb (by positivity)
      _ = C * Cζ * (((((m + (K₀ + K) : ℕ) : ℝ) + 1) ^ M) * ((1 / 2 : ℝ) ^ (m + (K₀ + K)))) := by
            rw [show m + K₀ + K = m + (K₀ + K) by omega]; ring
  refine Complex.differentiableOn_tsum_of_summable_norm hu_sum (fun m s hs => ?_)
    Metric.isOpen_ball ?_
  · have hdist : ‖s - s₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hsre : s₀.re - r < s.re := by
      have h2 := Complex.abs_re_le_norm (s - s₀)
      have h1 : -(s.re - s₀.re) ≤ |s.re - s₀.re| := neg_le_abs _
      simp only [sub_re] at h2
      linarith [lt_of_le_of_lt h2 hdist]
    have hne1 : s + ((m + K : ℕ) : ℂ) ≠ 1 := by
      intro h
      have h' : (s + ((m + K : ℕ) : ℂ)).re = (1 : ℂ).re := congrArg Complex.re h
      simp only [add_re, natCast_re, Nat.cast_add, one_re] at h'
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdz : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (w + ((m + K : ℕ) : ℂ)) - 1) s :=
      ((differentiableAt_riemannZeta hne1).comp s
        (differentiableAt_id.add (differentiableAt_const _))).sub (differentiableAt_const _)
    exact (hdz.const_mul _).differentiableWithinAt
  · intro m s hs
    have hdist : ‖s - s₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hsre : s₀.re - r ≤ s.re := by
      have h2 := (Complex.abs_re_le_norm (s - s₀)).trans hdist.le
      have h1 : -(s.re - s₀.re) ≤ |s.re - s₀.re| := neg_le_abs _
      simp only [sub_re] at h2
      linarith
    have hzb := norm_riemannZeta_sub_one_le_of_two_le_re (s := s) (K := K) (k := m + K)
      (by linarith) (Nat.le_add_left K m)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hzb (norm_nonneg _)

private lemma summable_norm_D_half_series (s : ℂ) :
    Summable (fun k : ℕ =>
      ‖(riemannZeta ((1 / 2 : ℂ) - (k : ℂ)) / (k.factorial : ℂ)) *
        (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1)‖) := by
  obtain ⟨K₀, M, C, hC, hbound⟩ := exists_uniform_coeff_bound (1 / 2 : ℂ) 1 one_pos
  let K : ℕ := max K₀ (Nat.ceil (2 - s.re))
  have hK_re : 2 ≤ s.re + (K : ℝ) := by
    have h1 : 2 - s.re ≤ (Nat.ceil (2 - s.re) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 - s.re) : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right K₀ _
    linarith
  let Cζ : ℝ := (2 : ℝ) ^ K * ∑' c : ℕ, (((c + 2 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (((summable_nat_add_iff K).mpr (summable_pow_add_one_mul_half M)).mul_left (C * Cζ))
  intro m
  have hb := hbound (1 / 2 : ℂ) (Metric.mem_ball_self one_pos) (m + K)
    (le_trans (le_max_left _ _) (Nat.le_add_left K m))
  have hzb := norm_riemannZeta_sub_one_le_of_two_le_re hK_re (Nat.le_add_left K m)
  rw [norm_mul]
  calc
    ‖(riemannZeta ((1 / 2 : ℂ) - ((m + K : ℕ) : ℂ)) / ((m + K).factorial : ℂ)) *
        (2 * Real.pi * Complex.I) ^ (m + K)‖ * ‖riemannZeta (s + ((m + K : ℕ) : ℂ)) - 1‖
        ≤ (C * ((((m + K : ℕ) : ℝ) + 1) ^ M)) * (Cζ * ((1 / 2 : ℝ) ^ (m + K))) :=
          mul_le_mul hb hzb (norm_nonneg _) (by positivity)
    _ = C * Cζ * (((((m + K : ℕ) : ℝ) + 1) ^ M) * ((1 / 2 : ℝ) ^ (m + K))) := by ring

private lemma differentiableAt_D_half {s₀ : ℂ} (hs₀ : s₀ ∈ D_half_domain) :
    DifferentiableAt ℂ D_half s₀ := by
  let K : ℕ := Nat.ceil (3 - s₀.re)
  have hK : 2 ≤ s₀.re - 1 + (K : ℝ) := by
    have : 3 - s₀.re ≤ (K : ℝ) := Nat.le_ceil _
    linarith
  have htail := (D_half_tail_differentiableOn s₀ 1 K hK).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
  have hfin : DifferentiableAt ℂ
      (fun s : ℂ => ∑ k ∈ Finset.range K,
        (riemannZeta ((1 / 2 : ℂ) - (k : ℂ)) / (k.factorial : ℂ)) *
          (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1)) s₀ := by
    refine DifferentiableAt.fun_sum fun k _ => ?_
    have hne1 : s₀ + (k : ℂ) ≠ 1 := fun h => hs₀.2 k (by linear_combination h)
    exact (((differentiableAt_riemannZeta hne1).comp s₀
      (differentiableAt_id.add (differentiableAt_const _))).sub
      (differentiableAt_const _)).const_mul _
  have h3 : DifferentiableAt ℂ
      (fun s : ℂ => ∑' k : ℕ,
        (riemannZeta ((1 / 2 : ℂ) - (k : ℂ)) / (k.factorial : ℂ)) *
          (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1)) s₀ := by
    have htsum_eq :
        (fun s : ℂ => ∑' k : ℕ,
          (riemannZeta ((1 / 2 : ℂ) - (k : ℂ)) / (k.factorial : ℂ)) *
            (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1)) =
        (fun s : ℂ =>
          (∑ k ∈ Finset.range K,
            (riemannZeta ((1 / 2 : ℂ) - (k : ℂ)) / (k.factorial : ℂ)) *
              (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1)) +
          (∑' m : ℕ,
            (riemannZeta ((1 / 2 : ℂ) - ((m + K : ℕ) : ℂ)) / ((m + K).factorial : ℂ)) *
              (2 * Real.pi * Complex.I) ^ (m + K) *
              (riemannZeta (s + ((m + K : ℕ) : ℂ)) - 1))) := by
      ext s
      exact ((summable_norm_D_half_series s).of_norm.sum_add_tsum_nat_add K).symm
    rw [htsum_eq]
    exact hfin.add htail
  have h2 : DifferentiableAt ℂ
      (fun s : ℂ => ((1 + Complex.I) / 2) * (riemannZeta (s - 1 / 2) - 1)) s₀ := by
    have hne1 : s₀ - 1 / 2 ≠ 1 := fun h => hs₀.1 (by linear_combination h)
    exact (((differentiableAt_riemannZeta hne1).comp s₀
      (differentiableAt_id.sub (differentiableAt_const _))).sub
      (differentiableAt_const _)).const_mul _
  exact ((differentiableAt_const _).add h2).add h3

private lemma tendsto_sub_mul_of_continuousAt {f : ℂ → ℂ} {s₀ : ℂ} (hf : ContinuousAt f s₀) :
    Tendsto (fun s : ℂ => (s - s₀) * f s) (𝓝[≠] s₀) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℂ => s - s₀) (𝓝[≠] s₀) (𝓝 (s₀ - s₀)) :=
    (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  rw [sub_self] at h1
  have h2 : Tendsto f (𝓝[≠] s₀) (𝓝 (f s₀)) := hf.tendsto.mono_left nhdsWithin_le_nhds
  simpa using h1.mul h2

private lemma D_half_residue_three_halves :
    Tendsto (fun s : ℂ => (s - 3 / 2) * D_half s) (𝓝[≠] (3 / 2)) (𝓝 ((1 + Complex.I) / 2)) := by
  let s₀ : ℂ := 3 / 2
  let K : ℕ := 2
  have hK : 2 ≤ s₀.re - 1 + (K : ℝ) := by norm_num [s₀, K]
  have htail_cont : ContinuousAt
      (fun s : ℂ => ∑' m : ℕ,
        (riemannZeta ((1 / 2 : ℂ) - ((m + K : ℕ) : ℂ)) / ((m + K).factorial : ℂ)) *
          (2 * Real.pi * Complex.I) ^ (m + K) * (riemannZeta (s + ((m + K : ℕ) : ℂ)) - 1)) s₀ :=
    ((D_half_tail_differentiableOn s₀ 1 K hK).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).continuousAt
  have hfin_cont : ContinuousAt
      (fun s : ℂ => ∑ k ∈ Finset.range K,
        (riemannZeta ((1 / 2 : ℂ) - (k : ℂ)) / (k.factorial : ℂ)) *
          (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1)) s₀ := by
    suffices DifferentiableAt ℂ _ s₀ from this.continuousAt
    refine DifferentiableAt.fun_sum fun k _ => ?_
    have hne1 : s₀ + (k : ℂ) ≠ 1 := by
      intro h
      have h' : (s₀ + (k : ℂ)).re = (1 : ℂ).re := congrArg Complex.re h
      simp only [s₀, add_re, div_ofNat_re, Complex.re_ofNat, natCast_re, one_re] at h'
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (((differentiableAt_riemannZeta hne1).comp s₀
      (differentiableAt_id.add (differentiableAt_const _))).sub
      (differentiableAt_const _)).const_mul _
  have hrest_cont : ContinuousAt
      (fun s : ℂ =>
        riemannZeta (1 / 2) - ((1 + Complex.I) / 2) +
        (∑ k ∈ Finset.range K,
          (riemannZeta ((1 / 2 : ℂ) - (k : ℂ)) / (k.factorial : ℂ)) *
            (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1)) +
        (∑' m : ℕ,
          (riemannZeta ((1 / 2 : ℂ) - ((m + K : ℕ) : ℂ)) / ((m + K).factorial : ℂ)) *
            (2 * Real.pi * Complex.I) ^ (m + K) * (riemannZeta (s + ((m + K : ℕ) : ℂ)) - 1)))
      s₀ :=
    (continuousAt_const.add hfin_cont).add htail_cont
  have hpole : Tendsto (fun s : ℂ => (s - s₀) * (((1 + Complex.I) / 2) * riemannZeta (s - 1 / 2)))
      (𝓝[≠] s₀) (𝓝 ((1 + Complex.I) / 2)) := by
    have hmap : Tendsto (fun s : ℂ => s - (1 / 2 : ℂ)) (𝓝[≠] s₀) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun s : ℂ => s - (1 / 2 : ℂ)) s₀ :=
          continuousAt_id.sub continuousAt_const
        simpa only [show s₀ - (1 / 2 : ℂ) = 1 by norm_num [s₀]] using
          hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
        intro h
        exact hs (by dsimp only [s₀]; linear_combination h)
    have hz := (riemannZeta_residue_one.comp hmap).const_mul ((1 + Complex.I) / 2)
    rw [mul_one] at hz
    refine hz.congr fun s => ?_
    dsimp only [Function.comp, s₀]
    ring
  have hsum := hpole.add (tendsto_sub_mul_of_continuousAt hrest_cont)
  rw [add_zero] at hsum
  refine hsum.congr fun s => ?_
  unfold D_half
  have hsp := ((summable_norm_D_half_series s).of_norm.sum_add_tsum_nat_add K).symm
  rw [hsp]
  dsimp only [s₀]
  ring

private lemma D_half_residue_one_sub_nat (k₀ : ℕ) :
    Tendsto (fun s : ℂ => (s - (1 - (k₀ : ℂ))) * D_half s)
      (𝓝[≠] (1 - (k₀ : ℂ)))
      (𝓝 ((riemannZeta ((1 / 2 : ℂ) - (k₀ : ℂ)) / (k₀.factorial : ℂ)) *
        (2 * Real.pi * Complex.I) ^ k₀)) := by
  let s₀ : ℂ := 1 - (k₀ : ℂ)
  let K : ℕ := k₀ + 2
  have hK : 2 ≤ s₀.re - 1 + (K : ℝ) := by
    simp only [s₀, K, sub_re, one_re, natCast_re, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have htail_cont : ContinuousAt
      (fun s : ℂ => ∑' m : ℕ,
        (riemannZeta ((1 / 2 : ℂ) - ((m + K : ℕ) : ℂ)) / ((m + K).factorial : ℂ)) *
          (2 * Real.pi * Complex.I) ^ (m + K) * (riemannZeta (s + ((m + K : ℕ) : ℂ)) - 1)) s₀ :=
    ((D_half_tail_differentiableOn s₀ 1 K hK).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).continuousAt
  have h2_cont : ContinuousAt
      (fun s : ℂ => ((1 + Complex.I) / 2) * (riemannZeta (s - 1 / 2) - 1)) s₀ := by
    have hne1 : s₀ - 1 / 2 ≠ 1 := by
      intro h
      have h' : (s₀ - 1 / 2).re = (1 : ℂ).re := congrArg Complex.re h
      simp only [s₀, sub_re, one_re, natCast_re, div_ofNat_re] at h'
      linarith [Nat.cast_nonneg (α := ℝ) k₀]
    exact ((((differentiableAt_riemannZeta hne1).comp s₀
      (differentiableAt_id.sub (differentiableAt_const _))).sub
      (differentiableAt_const _)).const_mul _).continuousAt
  have hother_cont : ContinuousAt
      (fun s : ℂ => ∑ k ∈ (Finset.range K).erase k₀,
        (riemannZeta ((1 / 2 : ℂ) - (k : ℂ)) / (k.factorial : ℂ)) *
          (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1)) s₀ := by
    suffices DifferentiableAt ℂ _ s₀ from this.continuousAt
    refine DifferentiableAt.fun_sum fun k hk => ?_
    have hk_ne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
    have hne1 : s₀ + (k : ℂ) ≠ 1 := by
      intro h
      have h' : (k : ℂ) = (k₀ : ℂ) := by dsimp only [s₀] at h; linear_combination h
      exact hk_ne (Nat.cast_injective h')
    exact (((differentiableAt_riemannZeta hne1).comp s₀
      (differentiableAt_id.add (differentiableAt_const _))).sub
      (differentiableAt_const _)).const_mul _
  let c₀ : ℂ := (riemannZeta ((1 / 2 : ℂ) - (k₀ : ℂ)) / (k₀.factorial : ℂ)) *
    (2 * Real.pi * Complex.I) ^ k₀
  have hrest_cont : ContinuousAt
      (fun s : ℂ =>
        riemannZeta (1 / 2) +
        ((1 + Complex.I) / 2) * (riemannZeta (s - 1 / 2) - 1) - c₀ +
        (∑ k ∈ (Finset.range K).erase k₀,
          (riemannZeta ((1 / 2 : ℂ) - (k : ℂ)) / (k.factorial : ℂ)) *
            (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1)) +
        (∑' m : ℕ,
          (riemannZeta ((1 / 2 : ℂ) - ((m + K : ℕ) : ℂ)) / ((m + K).factorial : ℂ)) *
            (2 * Real.pi * Complex.I) ^ (m + K) * (riemannZeta (s + ((m + K : ℕ) : ℂ)) - 1)))
      s₀ :=
    ((((continuousAt_const.add h2_cont).sub continuousAt_const).add hother_cont).add htail_cont)
  have hpole : Tendsto (fun s : ℂ => (s - s₀) * (c₀ * riemannZeta (s + (k₀ : ℂ))))
      (𝓝[≠] s₀) (𝓝 c₀) := by
    have hmap : Tendsto (fun s : ℂ => s + (k₀ : ℂ)) (𝓝[≠] s₀) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun s : ℂ => s + (k₀ : ℂ)) s₀ :=
          continuousAt_id.add continuousAt_const
        simpa only [show s₀ + (k₀ : ℂ) = 1 by dsimp only [s₀]; ring] using
          hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
        intro h
        exact hs (by dsimp only [s₀]; linear_combination h)
    have hz := (riemannZeta_residue_one.comp hmap).const_mul c₀
    rw [mul_one] at hz
    refine hz.congr fun s => ?_
    dsimp only [Function.comp, s₀]
    ring
  have hsum := hpole.add (tendsto_sub_mul_of_continuousAt hrest_cont)
  rw [add_zero] at hsum
  refine hsum.congr fun s => ?_
  unfold D_half
  have hsp := ((summable_norm_D_half_series s).of_norm.sum_add_tsum_nat_add K).symm
  rw [hsp]
  have hk0_mem : k₀ ∈ Finset.range K := Finset.mem_range.mpr (by dsimp only [K]; omega)
  rw [← Finset.add_sum_erase _ _ hk0_mem]
  dsimp only [s₀, c₀]
  ring

private lemma residue_ne_zero_of_pos (k : ℕ) (hk : 1 ≤ k) :
    (riemannZeta ((1 / 2 : ℂ) - (k : ℂ)) / (k.factorial : ℂ)) *
      (2 * Real.pi * Complex.I) ^ k ≠ 0 := by
  have hw_re : 1 < ((k : ℂ) + 1 / 2).re := by
    simp only [add_re, natCast_re, div_ofNat_re, one_re]
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hw_ne_neg : ∀ n : ℕ, (k : ℂ) + 1 / 2 ≠ -(n : ℂ) := by
    intro n h
    have h' : ((k : ℂ) + 1 / 2).re = (-(n : ℂ)).re := congrArg Complex.re h
    simp only [neg_re, natCast_re] at h'
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw_ne_one : (k : ℂ) + 1 / 2 ≠ 1 := by
    intro h
    have h' : ((k : ℂ) + 1 / 2).re = (1 : ℂ).re := congrArg Complex.re h
    simp only [one_re] at h'
    linarith
  have hfe := riemannZeta_one_sub hw_ne_neg hw_ne_one
  rw [show 1 - ((k : ℂ) + 1 / 2) = (1 / 2 : ℂ) - (k : ℂ) by ring] at hfe
  have hzeta_ne : riemannZeta ((1 / 2 : ℂ) - (k : ℂ)) ≠ 0 := by
    rw [hfe]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) ?_) ?_
    · rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0))]
      exact Complex.exp_ne_zero _
    · exact Complex.Gamma_ne_zero_of_re_pos (by linarith)
    · have hreal : Real.pi * ((k : ℂ) + 1 / 2) / 2 =
          (((2 * k + 1 : ℕ) : ℝ) * (Real.pi / 4) : ℝ) := by push_cast; ring
      rw [hreal, ← Complex.ofReal_cos, ne_eq, Complex.ofReal_eq_zero]
      intro hcos
      rw [Real.cos_eq_zero_iff] at hcos
      obtain ⟨m, hm⟩ := hcos
      have hrat : (2 * (k : ℝ) + 1) / 4 = (m : ℝ) + 1 / 2 := by
        have hpi := Real.pi_ne_zero
        have hm' : (2 * (k : ℝ) + 1) * (Real.pi / 4) = (2 * (m : ℝ) + 1) * Real.pi / 2 := by
          simpa [Nat.cast_add, Nat.cast_mul] using hm
        have : ((2 * (k : ℝ) + 1) / 4 - ((m : ℝ) + 1 / 2)) * Real.pi = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · linarith
        · exact absurd h0 hpi
      have hint : (2 * (k : ℤ) + 1 : ℤ) = 4 * m + 2 := by
        have : ((2 * (k : ℤ) + 1 : ℤ) : ℝ) = ((4 * m + 2 : ℤ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      omega
    · exact riemannZeta_ne_zero_of_one_lt_re hw_re
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h2piI_ne : (2 * Real.pi * Complex.I) ^ k ≠ 0 := by
    refine pow_ne_zero k (mul_ne_zero ?_ Complex.I_ne_zero)
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  exact mul_ne_zero (div_ne_zero hzeta_ne hfac_ne) h2piI_ne

private lemma uniqueness_of_continuation
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F D_half_domain)
    (hF_agree : ∀ s : ℂ, 3 / 2 < s.re →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (z_domain s) ∧
        (∀ z : ℂ, 1 < z.re → z ∈ z_domain s → g z = D_series s z) ∧
        g (1 / 2) = F s) :
    ∀ s : ℂ, s ∈ D_half_domain → F s = D_half s := by
  have hF_right : ∀ s : ℂ, 3 / 2 < s.re → F s = D_half s := by
    intro s hs
    obtain ⟨g, hg_diff, hg_eq, hg_half⟩ := hF_agree s hs
    have hs1 : 1 < s.re := by linarith
    have hg_an : AnalyticOnNhd ℂ g (z_domain s) :=
      hg_diff.analyticOnNhd (isOpen_z_domain s)
    have hD_an : AnalyticOnNhd ℂ (fun z => D_cont s z) (z_domain s) :=
      (differentiableOn_D_cont_z hs1).analyticOnNhd (isOpen_z_domain s)
    let z₀ : ℂ := 2 + Complex.I
    have hz0_mem : z₀ ∈ z_domain s := by
      refine ⟨fun m h => ?_, fun h => ?_⟩
      · have h' : z₀.im = (((m + 1 : ℕ) : ℂ)).im := congrArg Complex.im h
        simp [z₀] at h'
      · have h' : (s + z₀).re = (2 : ℂ).re := congrArg Complex.re h
        simp only [z₀, add_re, Complex.re_ofNat, I_re, add_zero] at h'
        linarith
    have hev : g =ᶠ[𝓝 z₀] (fun z => D_cont s z) := by
      have hopen : IsOpen ({z : ℂ | 1 < z.re} ∩ z_domain s) :=
        (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_z_domain s)
      have hmem : z₀ ∈ {z : ℂ | 1 < z.re} ∩ z_domain s := ⟨by simp [z₀], hz0_mem⟩
      filter_upwards [hopen.mem_nhds hmem] with z hz
      rw [hg_eq z hz.1 hz.2, D_series_eq_D_cont hs1 hz.1 hz.2.1]
    have hhalf_mem : (1 / 2 : ℂ) ∈ z_domain s := by
      refine ⟨fun m h => ?_, fun h => ?_⟩
      · have h' : (1 / 2 : ℂ).re = (((m + 1 : ℕ) : ℂ)).re := congrArg Complex.re h
        simp only [div_ofNat_re, one_re, natCast_re] at h'
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith
      · have h' : (s + 1 / 2).re = (2 : ℂ).re := congrArg Complex.re h
        simp only [add_re, div_ofNat_re, one_re, Complex.re_ofNat] at h'
        linarith
    have heq_half :=
      hg_an.eqOn_of_preconnected_of_eventuallyEq hD_an (isPreconnected_z_domain s) hz0_mem hev
        hhalf_mem
    dsimp only at heq_half
    rw [← hg_half, heq_half, D_cont_half_eq_D_half]
  have hF_an : AnalyticOnNhd ℂ F D_half_domain :=
    hF.analyticOnNhd isOpen_D_half_domain
  have hDh_diff : DifferentiableOn ℂ D_half D_half_domain := fun s hs =>
    (differentiableAt_D_half hs).differentiableWithinAt
  have hDh_an : AnalyticOnNhd ℂ D_half D_half_domain :=
    hDh_diff.analyticOnNhd isOpen_D_half_domain
  have hs0_mem : (2 : ℂ) ∈ D_half_domain := by
    refine ⟨by norm_num, fun k h => ?_⟩
    have h' : (2 : ℂ).re = (1 - (k : ℂ)).re := congrArg Complex.re h
    simp only [Complex.re_ofNat, sub_re, one_re, natCast_re] at h'
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hev : F =ᶠ[𝓝 (2 : ℂ)] D_half := by
    have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re})] with s hs
    exact hF_right s hs
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq hDh_an isPreconnected_D_half_domain hs0_mem hev

end MO346158Proof

theorem OMA.solution : type_of% @OMA.S_mo_346158.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s z hs hz hdom
    exact MO346158Proof.D_series_eq_D_cont hs hz hdom
  · intro s hs
    exact MO346158Proof.differentiableOn_D_cont_z hs
  · exact MO346158Proof.D_cont_half_eq_D_half
  · intro s hs
    exact ⟨MO346158Proof.summable_norm_D_half_series s,
      MO346158Proof.differentiableAt_D_half hs⟩
  · exact MO346158Proof.D_half_residue_three_halves
  · exact MO346158Proof.D_half_residue_one_sub_nat
  · exact MO346158Proof.residue_ne_zero_of_pos
  · exact MO346158Proof.uniqueness_of_continuation
