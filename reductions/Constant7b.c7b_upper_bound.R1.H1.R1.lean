import OMAReductions.R_Constant7b_c7b_upper_bound_R1
import Mathlib

-- Reduction Constant7b.c7b_upper_bound.R1.H1.R1
-- Credit: @bigdegenenergy
-- Bruiltet (2002) transfer from a simultaneous algebraic approximation measure for (pi, omega)
-- and uniform algebraic approximation of the half-lemniscate constant omega to the explicit
-- irrationality measure bound for Gamma(1/4).

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1

open Real

private lemma logHeight₁_intCast_eq {K : Type*} [Field K] [NumberField K] (a : ℤ) :
    Height.logHeight₁ (a : K) = (Module.finrank ℚ K : ℝ) * Real.posLog |(a : ℝ)| := by
  rw [NumberField.logHeight₁_eq]
  have hfin : (∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v (a : K))) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    have hv1 : v (a : K) ≤ 1 :=
      IsNonarchimedean.apply_intCast_le_one (NumberField.FinitePlace.add_le v)
    have hv0 : 0 ≤ v (a : K) := apply_nonneg v (a : K)
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg hv0]
    exact hv1
  rw [hfin, add_zero]
  have hinf :
      ∀ v : NumberField.InfinitePlace K,
        (v.mult : ℝ) * Real.posLog (v (a : K)) = (v.mult : ℝ) * Real.posLog |(a : ℝ)| := by
    intro v
    have hva : v (a : K) = |(a : ℝ)| := by
      rw [NumberField.InfinitePlace.map_intCast, Int.norm_eq_abs]
    rw [hva]
  rw [Finset.sum_congr rfl (fun v _ => hinf v), ← Finset.sum_mul]
  have hsum : (∑ v : NumberField.InfinitePlace K, (v.mult : ℝ)) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (NumberField.InfinitePlace.sum_mult_eq (K := K))
  rw [hsum]

private lemma logHeight₁_natCast_eq {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    Height.logHeight₁ (n : K) = (Module.finrank ℚ K : ℝ) * Real.posLog (n : ℝ) := by
  have h := logHeight₁_intCast_eq (K := K) (n : ℤ)
  rw [Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h
  exact h

private lemma logHeight₁_alpha_bound {K : Type*} [Field K] [NumberField K]
    (m : ℤ) (n : ℕ) (β : K) (t : ℝ)
    (ht : 100 ≤ t) (hn : (n : ℝ) = Real.exp t) (hm : |(m : ℝ)| ≤ 6 * (n : ℝ)) :
    Height.logHeight₁ (((m : K) / (n : K)) ^ 4 / (32 * β ^ 2)) / (Module.finrank ℚ K : ℝ) ≤
      13 * t + 2 * (Height.logHeight₁ β / (Module.finrank ℚ K : ℝ)) := by
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hα_eq :
      (((m : K) / (n : K)) ^ 4 / (32 * β ^ 2)) =
        ((m : K) ^ 4 * ((n : K) ^ 4)⁻¹) * (((32 : ℕ) : K)⁻¹ * (β ^ 2)⁻¹) := by
    push_cast
    ring
  have h1 :
      Height.logHeight₁ (((m : K) / (n : K)) ^ 4 / (32 * β ^ 2)) ≤
        4 * Height.logHeight₁ (m : K) + 4 * Height.logHeight₁ (n : K) +
          Height.logHeight₁ ((32 : ℕ) : K) + 2 * Height.logHeight₁ β := by
    rw [hα_eq]
    have s1 := Height.logHeight₁_mul_le ((m : K) ^ 4 * ((n : K) ^ 4)⁻¹) (((32 : ℕ) : K)⁻¹ * (β ^ 2)⁻¹)
    have s2 := Height.logHeight₁_mul_le ((m : K) ^ 4) (((n : K) ^ 4)⁻¹)
    have s3 := Height.logHeight₁_mul_le (((32 : ℕ) : K)⁻¹) ((β ^ 2)⁻¹)
    rw [Height.logHeight₁_inv, Height.logHeight₁_pow, Height.logHeight₁_pow] at s2
    rw [Height.logHeight₁_inv, Height.logHeight₁_inv, Height.logHeight₁_pow] at s3
    push_cast at s2 s3
    linarith
  have hm_log : Real.posLog |(m : ℝ)| ≤ 2 * t := by
    change max 0 (Real.log |(m : ℝ)|) ≤ 2 * t
    refine max_le (by linarith) ?_
    by_cases hm0 : |(m : ℝ)| = 0
    · rw [hm0, Real.log_zero]; linarith
    · have hpos : 0 < |(m : ℝ)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hm0)
      have h6 : (6 : ℝ) ≤ Real.exp t := by
        have := Real.add_one_le_exp t
        linarith
      have hmul : |(m : ℝ)| ≤ Real.exp (2 * t) := by
        calc |(m : ℝ)| ≤ 6 * (n : ℝ) := hm
          _ = 6 * Real.exp t := by rw [hn]
          _ ≤ Real.exp t * Real.exp t := mul_le_mul_of_nonneg_right h6 (Real.exp_pos t).le
          _ = Real.exp (2 * t) := by rw [← Real.exp_add]; ring_nf
      calc Real.log |(m : ℝ)| ≤ Real.log (Real.exp (2 * t)) := Real.log_le_log hpos hmul
        _ = 2 * t := Real.log_exp _
  have hn_log : Real.posLog (n : ℝ) = t := by
    change max 0 (Real.log (n : ℝ)) = t
    rw [hn, Real.log_exp]
    exact max_eq_right (by linarith)
  have h32_log : Real.posLog ((32 : ℕ) : ℝ) ≤ t := by
    change max 0 (Real.log ((32 : ℕ) : ℝ)) ≤ t
    refine max_le (by linarith) ?_
    have h32e : ((32 : ℕ) : ℝ) ≤ Real.exp t := by
      have := Real.add_one_le_exp t
      push_cast
      linarith
    calc Real.log ((32 : ℕ) : ℝ) ≤ Real.log (Real.exp t) := Real.log_le_log (by norm_num) h32e
      _ = t := Real.log_exp t
  have hdiv :
      Height.logHeight₁ (((m : K) / (n : K)) ^ 4 / (32 * β ^ 2)) / d ≤
        (4 * (d * Real.posLog |(m : ℝ)|) + 4 * (d * Real.posLog (n : ℝ)) +
          (d * Real.posLog ((32 : ℕ) : ℝ)) + 2 * Height.logHeight₁ β) / d := by
    apply div_le_div_of_nonneg_right _ hd.le
    rw [logHeight₁_intCast_eq, logHeight₁_natCast_eq, logHeight₁_natCast_eq] at h1
    exact h1
  have hsimp :
      (4 * (d * Real.posLog |(m : ℝ)|) + 4 * (d * Real.posLog (n : ℝ)) +
          (d * Real.posLog ((32 : ℕ) : ℝ)) + 2 * Height.logHeight₁ β) / d =
        4 * Real.posLog |(m : ℝ)| + 4 * Real.posLog (n : ℝ) +
          Real.posLog ((32 : ℕ) : ℝ) + 2 * (Height.logHeight₁ β / d) := by
    field_simp [hd.ne']
  rw [hsimp] at hdiv
  calc Height.logHeight₁ (((m : K) / (n : K)) ^ 4 / (32 * β ^ 2)) / d
      ≤ 4 * Real.posLog |(m : ℝ)| + 4 * Real.posLog (n : ℝ) +
          Real.posLog ((32 : ℕ) : ℝ) + 2 * (Height.logHeight₁ β / d) := hdiv
    _ ≤ 4 * (2 * t) + 4 * t + t + 2 * (Height.logHeight₁ β / d) := by
        rw [hn_log]; gcongr
    _ = 13 * t + 2 * (Height.logHeight₁ β / d) := by ring

private lemma gamma_bounds {ω : ℝ} (hid : Real.Gamma (1 / 4) ^ 4 = 32 * Real.pi * ω ^ 2)
    (hω1 : 1 < ω) (hω2 : ω < 2) :
    3 < Real.Gamma (1 / 4) ∧ Real.Gamma (1 / 4) < 5 := by
  have hg_pos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hω2_lo : 1 < ω ^ 2 := by nlinarith
  have hω2_hi : ω ^ 2 < 4 := by nlinarith
  have hg4_lo : 81 < Real.Gamma (1 / 4) ^ 4 := by nlinarith
  have hg4_hi : Real.Gamma (1 / 4) ^ 4 < 625 := by nlinarith
  constructor
  · by_contra h
    push Not at h
    have : Real.Gamma (1 / 4) ^ 4 ≤ 81 := by
      have hsq : Real.Gamma (1 / 4) ^ 2 ≤ 9 := by nlinarith
      nlinarith [sq_nonneg (Real.Gamma (1 / 4))]
    linarith
  · by_contra h
    push Not at h
    have : 625 ≤ Real.Gamma (1 / 4) ^ 4 := by
      have hsq : 25 ≤ Real.Gamma (1 / 4) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.Gamma (1 / 4))]
    linarith

private lemma lipschitz_pi_approx {ω γ r β : ℝ}
    (hid : γ ^ 4 = 32 * Real.pi * ω ^ 2)
    (hω1 : 1 < ω) (hω2 : ω < 2)
    (hγ0 : 0 < γ) (hγ5 : γ < 5)
    (hr0 : 0 < r) (hr6 : r < 6)
    (hβ_lo : 1 / 2 < β) (hβ_hi : β < 3) :
    |Real.pi - r ^ 4 / (32 * β ^ 2)| ≤ 25 * |γ - r| + 810 * |ω - β| := by
  have hω_pos : 0 < ω := by linarith
  have hβ_pos : 0 < β := by linarith
  have hpi_eq : Real.pi = γ ^ 4 / (32 * ω ^ 2) := by
    field_simp [hω_pos.ne']
    linarith
  have hdiff :
      Real.pi - r ^ 4 / (32 * β ^ 2) =
        (γ ^ 4 - r ^ 4) / (32 * ω ^ 2) + (r ^ 4 / 32) * ((β ^ 2 - ω ^ 2) / (ω ^ 2 * β ^ 2)) := by
    rw [hpi_eq]
    field_simp [hω_pos.ne', hβ_pos.ne']
    ring
  rw [hdiff]
  have htri := abs_add_le ((γ ^ 4 - r ^ 4) / (32 * ω ^ 2))
    ((r ^ 4 / 32) * ((β ^ 2 - ω ^ 2) / (ω ^ 2 * β ^ 2)))
  have hterm1 : |(γ ^ 4 - r ^ 4) / (32 * ω ^ 2)| ≤ 25 * |γ - r| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 32 * ω ^ 2)]
    have hfac : γ ^ 4 - r ^ 4 = (γ - r) * ((γ + r) * (γ ^ 2 + r ^ 2)) := by ring
    rw [hfac, abs_mul]
    have hpos_f : 0 ≤ (γ + r) * (γ ^ 2 + r ^ 2) := by positivity
    rw [abs_of_nonneg hpos_f]
    have hbound_f : (γ + r) * (γ ^ 2 + r ^ 2) ≤ 671 := by nlinarith
    have hden : (32 : ℝ) ≤ 32 * ω ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 32 * ω ^ 2)]
    nlinarith [abs_nonneg (γ - r)]
  have hterm2 : |(r ^ 4 / 32) * ((β ^ 2 - ω ^ 2) / (ω ^ 2 * β ^ 2))| ≤ 810 * |ω - β| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r ^ 4 / 32), abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < ω ^ 2 * β ^ 2)]
    have hfac : β ^ 2 - ω ^ 2 = -(ω - β) * (ω + β) := by ring
    rw [hfac, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < ω + β)]
    have hr4 : r ^ 4 ≤ 1296 := by
      have : r ^ 2 ≤ 36 := by nlinarith
      nlinarith
    have hsum : ω + β ≤ 5 := by linarith
    have hden : (1 / 4 : ℝ) ≤ ω ^ 2 * β ^ 2 := by
      have h1 : 1 ≤ ω ^ 2 := by nlinarith
      have h2 : (1 / 4 : ℝ) ≤ β ^ 2 := by nlinarith
      nlinarith
    have hdiv_le : |ω - β| * (ω + β) / (ω ^ 2 * β ^ 2) ≤ 20 * |ω - β| := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ω ^ 2 * β ^ 2)]
      nlinarith [abs_nonneg (ω - β)]
    calc (r ^ 4 / 32) * (|ω - β| * (ω + β) / (ω ^ 2 * β ^ 2))
        ≤ (1296 / 32) * (20 * |ω - β|) :=
          mul_le_mul (by linarith) hdiv_le (by positivity) (by norm_num)
      _ = 810 * |ω - β| := by ring
  linarith

/-- Euler-Gauss lemniscate identity and basic bounds on the half-lemniscate constant. -/
def H1 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  Real.Gamma (1 / 4) ^ 4 = 32 * Real.pi * ω ^ 2 ∧ 1 < ω ∧ ω < 2

/-- Bruiltet-Philippon simultaneous algebraic approximation measure for `(pi, omega)` in
real number fields of degree at most `10 ^ 28`. -/
def H2 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∃ h₀ : ℝ, ∀ (K : IntermediateField ℚ ℝ) [NumberField K] (α β : K) (h : ℝ),
    let d : ℕ := Module.finrank ℚ K
    d ≤ 10 ^ 28 →
    h₀ ≤ h →
    Height.logHeight₁ α / (d : ℝ) ≤ h →
    Height.logHeight₁ β / (d : ℝ) ≤ h →
    Real.exp (-((10 : ℝ) ^ 12) * (d : ℝ) ^ ((3 : ℝ) / 2) * h) ≤
      max |Real.pi - (α : ℝ)| |ω - (β : ℝ)|

/-- Uniform Wirsing-Reyssat algebraic approximation of the half-lemniscate constant at
degree `10 ^ 28`. -/
def H3 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
    ∃ (K : IntermediateField ℚ ℝ), ∃ (_ : NumberField K), ∃ β : K,
      Module.finrank ℚ K ≤ 10 ^ 28 ∧
      (10 : ℝ) ^ 28 * t ≤ Height.logHeight₁ β ∧
      Height.logHeight₁ β ≤ (10 : ℝ) ^ 112 * t ∧
      |ω - (β : ℝ)| ≤ Real.exp (-((10 : ℝ) ^ 28 / 4) * Height.logHeight₁ β)

theorem main : H1 → H2 → H3 → OMA.R_Constant7b_c7b_upper_bound_R1.H1 := by
  intro h1 h2 h3
  set ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  rcases h1 with ⟨hid, hω1, hω2⟩
  rcases h2 with ⟨h₀, hh2⟩
  rcases h3 with ⟨t₀, hh3⟩
  change Real.Gamma (1 / 4) ^ 4 = 32 * Real.pi * ω ^ 2 at hid
  change 1 < ω at hω1
  change ω < 2 at hω2
  have ⟨hγ3, hγ5⟩ := gamma_bounds hid hω1 hω2
  have hγ0 : 0 < Real.Gamma (1 / 4) := by linarith
  let T : ℝ := max (max t₀ h₀) 100
  have hT_ge_100 : 100 ≤ T := le_max_right _ _
  have hT_ge_t0 : t₀ ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT_ge_h0 : h₀ ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp T)
  refine ⟨1, zero_lt_one, max N 2, ?_⟩
  intro m n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt_expT : Real.exp T < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
  set t : ℝ := Real.log (n : ℝ)
  have ht_ge_T : T ≤ t := by
    have hlt : T < t := by
      rw [← Real.log_exp T]
      exact Real.log_lt_log (Real.exp_pos T) hn_gt_expT
    exact hlt.le
  have ht100 : 100 ≤ t := le_trans hT_ge_100 ht_ge_T
  have ht_pos : 0 < t := by linarith
  have ht_t0 : t₀ ≤ t := le_trans hT_ge_t0 ht_ge_T
  have ht_h0 : h₀ ≤ t := le_trans hT_ge_h0 ht_ge_T
  have hn_eq_exp : (n : ℝ) = Real.exp t := (Real.exp_log hn_pos).symm
  by_contra hle
  push Not at hle
  have hr_err : |Real.Gamma (1 / 4) - (m : ℝ) / (n : ℝ)| ≤ Real.exp (-((10 : ℝ) ^ 143) * t) := by
    have hpow : (1 : ℝ) / (n : ℝ) ^ ((10 : ℝ) ^ 143) = Real.exp (-((10 : ℝ) ^ 143) * t) := by
      rw [Real.rpow_def_of_pos hn_pos, one_div, ← Real.exp_neg]
      congr 1
      ring
    rw [← hpow]
    exact hle
  have hexp_small : Real.exp (-((10 : ℝ) ^ 143) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht_pos.le
  have hr_gt2 : 2 < (m : ℝ) / (n : ℝ) := by
    have h := (abs_sub_le_iff.mp (hr_err.trans hexp_small)).1
    linarith
  have hr_lt6 : (m : ℝ) / (n : ℝ) < 6 := by
    have h := (abs_sub_le_iff.mp (hr_err.trans hexp_small)).2
    linarith
  have hm_abs : |(m : ℝ)| ≤ 6 * (n : ℝ) := by
    have hm_pos : 0 < (m : ℝ) := by
      have : 2 * (n : ℝ) < (m : ℝ) := (lt_div_iff₀ hn_pos).mp hr_gt2
      linarith
    have hm_lt : (m : ℝ) < 6 * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hr_lt6
    rw [abs_of_pos hm_pos]
    exact hm_lt.le
  obtain ⟨K, hK_nf, β, hd_le, hβ_lo, hβ_hi, hβ_err⟩ := hh3 t ht_t0
  have : NumberField K := hK_nf
  set d : ℕ := Module.finrank ℚ K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hd_le_r : (d : ℝ) ≤ (10 : ℝ) ^ 28 := by exact_mod_cast hd_le
  set L : ℝ := Height.logHeight₁ β
  change |ω - (β : ℝ)| ≤ Real.exp (-((10 : ℝ) ^ 28 / 4) * L) at hβ_err
  have hL_nonneg : 0 ≤ L := le_trans (mul_nonneg (by positivity) ht_pos.le) hβ_lo
  have hL_ge_100 : (10 : ℝ) ^ 28 * 100 ≤ L := by
    exact le_trans (mul_le_mul_of_nonneg_left ht100 (by positivity)) hβ_lo
  have hβ_exp_small : Real.exp (-((10 : ℝ) ^ 28 / 4) * L) < 1 / 2 := by
    have hprod_ge : (1 : ℝ) ≤ ((10 : ℝ) ^ 28 / 4) * L := by
      calc (1 : ℝ) ≤ ((10 : ℝ) ^ 28 / 4) * ((10 : ℝ) ^ 28 * 100) := by norm_num
        _ ≤ ((10 : ℝ) ^ 28 / 4) * L := mul_le_mul_of_nonneg_left hL_ge_100 (by positivity)
    have hexp_arg : -((10 : ℝ) ^ 28 / 4) * L ≤ -1 := by linarith
    have he1 : Real.exp (-1 : ℝ) < 1 / 2 := by
      have he2 : (2 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr hexp_arg) he1
  have hβ_dist : |ω - (β : ℝ)| < 1 / 2 := lt_of_le_of_lt hβ_err hβ_exp_small
  have hβ_gt : 1 / 2 < (β : ℝ) := by linarith [(abs_sub_lt_iff.mp hβ_dist).1]
  have hβ_lt : (β : ℝ) < 3 := by linarith [(abs_sub_lt_iff.mp hβ_dist).2]
  let α : K := ((m : K) / (n : K)) ^ 4 / (32 * β ^ 2)
  have hα_coe : (α : ℝ) = ((m : ℝ) / (n : ℝ)) ^ 4 / (32 * (β : ℝ) ^ 2) := by
    dsimp [α]
    push_cast
    rfl
  have hpi_err :
      |Real.pi - (α : ℝ)| ≤
        25 * Real.exp (-((10 : ℝ) ^ 143) * t) +
          810 * Real.exp (-((10 : ℝ) ^ 28 / 4) * L) := by
    rw [hα_coe]
    have hlip := lipschitz_pi_approx hid hω1 hω2 hγ0 hγ5 (by linarith : 0 < (m : ℝ) / (n : ℝ))
      hr_lt6 hβ_gt hβ_lt
    have h1' : 25 * |Real.Gamma (1 / 4) - (m : ℝ) / (n : ℝ)| ≤
        25 * Real.exp (-((10 : ℝ) ^ 143) * t) :=
      mul_le_mul_of_nonneg_left hr_err (by norm_num)
    have h2' : 810 * |ω - (β : ℝ)| ≤ 810 * Real.exp (-((10 : ℝ) ^ 28 / 4) * L) :=
      mul_le_mul_of_nonneg_left hβ_err (by norm_num)
    linarith
  have hmax_le :
      max |Real.pi - (α : ℝ)| |ω - (β : ℝ)| ≤
        25 * Real.exp (-((10 : ℝ) ^ 143) * t) +
          810 * Real.exp (-((10 : ℝ) ^ 28 / 4) * L) := by
    refine max_le hpi_err ?_
    have hpos1 : 0 ≤ 25 * Real.exp (-((10 : ℝ) ^ 143) * t) := by positivity
    have hpos2 : 0 ≤ Real.exp (-((10 : ℝ) ^ 28 / 4) * L) := by positivity
    calc |ω - (β : ℝ)|
        ≤ Real.exp (-((10 : ℝ) ^ 28 / 4) * L) := hβ_err
      _ ≤ 810 * Real.exp (-((10 : ℝ) ^ 28 / 4) * L) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 810) hpos2
      _ ≤ 25 * Real.exp (-((10 : ℝ) ^ 143) * t) +
            810 * Real.exp (-((10 : ℝ) ^ 28 / 4) * L) := le_add_of_nonneg_left hpos1
  have hβ_div_ge_t : t ≤ L / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    have hdt : t * (d : ℝ) ≤ (10 : ℝ) ^ 28 * t := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hd_le_r ht_pos.le
    exact le_trans hdt hβ_lo
  set h : ℝ := 15 * (L / (d : ℝ))
  have hh_ge_h0 : h₀ ≤ h := by
    dsimp [h]
    linarith
  have hh_β : L / (d : ℝ) ≤ h := by
    dsimp [h]
    linarith
  have hh_α : Height.logHeight₁ α / (d : ℝ) ≤ h := by
    have hα_b := logHeight₁_alpha_bound (K := K) m n β t ht100 hn_eq_exp hm_abs
    change Height.logHeight₁ α / (d : ℝ) ≤ 13 * t + 2 * (L / (d : ℝ)) at hα_b
    dsimp [h]
    linarith
  have hlow := hh2 K α β h hd_le hh_ge_h0 hh_α hh_β
  set E : ℝ := (10 : ℝ) ^ 12 * (d : ℝ) ^ ((3 : ℝ) / 2) * h
  have hlow' : Real.exp (-E) ≤ max |Real.pi - (α : ℝ)| |ω - (β : ℝ)| := by
    change Real.exp (-((10 : ℝ) ^ 12) * (d : ℝ) ^ ((3 : ℝ) / 2) * h) ≤
      max |Real.pi - (α : ℝ)| |ω - (β : ℝ)| at hlow
    have hE_neg : -((10 : ℝ) ^ 12) * (d : ℝ) ^ ((3 : ℝ) / 2) * h = -E := by dsimp [E]; ring
    rw [hE_neg] at hlow
    exact hlow
  have hd_half : (d : ℝ) ^ ((1 : ℝ) / 2) ≤ (10 : ℝ) ^ 14 := by
    have h1 : (d : ℝ) ^ ((1 : ℝ) / 2) ≤ ((10 : ℝ) ^ 28) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow hd_pos.le hd_le_r (by norm_num)
    have h2 : ((10 : ℝ) ^ 28) ^ ((1 : ℝ) / 2) = (10 : ℝ) ^ 14 := by
      rw [← Real.rpow_natCast (10 : ℝ) 28, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    linarith
  have hE_eq : E = 15 * (10 : ℝ) ^ 12 * (d : ℝ) ^ ((1 : ℝ) / 2) * L := by
    dsimp [E, h]
    have hrpow : (d : ℝ) ^ ((3 : ℝ) / 2) = (d : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) := by
      conv_rhs => arg 2; rw [← Real.rpow_one (d : ℝ)]
      rw [← Real.rpow_add hd_pos]
      norm_num
    rw [hrpow]
    field_simp [hd_pos.ne']
  have hE_le_L : E ≤ 15 * (10 : ℝ) ^ 26 * L := by
    rw [hE_eq]
    have hmul :
        15 * (10 : ℝ) ^ 12 * (d : ℝ) ^ ((1 : ℝ) / 2) ≤ 15 * (10 : ℝ) ^ 12 * (10 : ℝ) ^ 14 :=
      mul_le_mul_of_nonneg_left hd_half (by positivity)
    have hpow10 : 15 * (10 : ℝ) ^ 12 * (10 : ℝ) ^ 14 = 15 * (10 : ℝ) ^ 26 := by norm_num
    rw [hpow10] at hmul
    exact mul_le_mul_of_nonneg_right hmul hL_nonneg
  have hterm1_lt :
      25 * Real.exp (-((10 : ℝ) ^ 143) * t) < (1 / 2) * Real.exp (-E) := by
    have hE_le_t : E ≤ 15 * (10 : ℝ) ^ 138 * t := by
      calc E ≤ 15 * (10 : ℝ) ^ 26 * L := hE_le_L
        _ ≤ 15 * (10 : ℝ) ^ 26 * ((10 : ℝ) ^ 112 * t) :=
          mul_le_mul_of_nonneg_left hβ_hi (by positivity)
        _ = 15 * (10 : ℝ) ^ 138 * t := by ring
    have hcoeff_gap : (10 : ℝ) ^ 142 ≤ (10 : ℝ) ^ 143 - 15 * (10 : ℝ) ^ 138 := by norm_num
    have hgap : (100 : ℝ) ≤ (10 : ℝ) ^ 143 * t - E := by
      have h1 : (10 : ℝ) ^ 142 * t ≤ ((10 : ℝ) ^ 143 - 15 * (10 : ℝ) ^ 138) * t :=
        mul_le_mul_of_nonneg_right hcoeff_gap ht_pos.le
      have h2 : (100 : ℝ) ≤ (10 : ℝ) ^ 142 * t := by
        calc (100 : ℝ) ≤ (10 : ℝ) ^ 142 * 100 := by norm_num
          _ ≤ (10 : ℝ) ^ 142 * t := mul_le_mul_of_nonneg_left ht100 (by positivity)
      linarith
    have h50 : (50 : ℝ) < Real.exp 100 := by
      have := Real.add_one_le_exp (100 : ℝ)
      linarith
    have h50' : (50 : ℝ) < Real.exp ((10 : ℝ) ^ 143 * t - E) :=
      lt_of_lt_of_le h50 (Real.exp_le_exp.mpr hgap)
    have hmul := mul_lt_mul_of_pos_right h50' (Real.exp_pos (-((10 : ℝ) ^ 143) * t))
    rw [← Real.exp_add] at hmul
    have hexp_simp : (10 : ℝ) ^ 143 * t - E + -((10 : ℝ) ^ 143) * t = -E := by ring
    rw [hexp_simp] at hmul
    have hhalf := mul_lt_mul_of_pos_left hmul (by norm_num : (0 : ℝ) < 1 / 2)
    simpa only [← mul_assoc, show (1 / 2 : ℝ) * 50 = 25 by norm_num] using hhalf
  have hterm2_lt :
      810 * Real.exp (-((10 : ℝ) ^ 28 / 4) * L) < (1 / 2) * Real.exp (-E) := by
    have hcoeff_gap : (10 : ℝ) ^ 27 ≤ (10 : ℝ) ^ 28 / 4 - 15 * (10 : ℝ) ^ 26 := by norm_num
    have hgap : (2000 : ℝ) ≤ ((10 : ℝ) ^ 28 / 4) * L - E := by
      have h1 : (10 : ℝ) ^ 27 * L ≤ ((10 : ℝ) ^ 28 / 4 - 15 * (10 : ℝ) ^ 26) * L :=
        mul_le_mul_of_nonneg_right hcoeff_gap hL_nonneg
      have h2 : (2000 : ℝ) ≤ (10 : ℝ) ^ 27 * L := by
        calc (2000 : ℝ) ≤ (10 : ℝ) ^ 27 * ((10 : ℝ) ^ 28 * 100) := by norm_num
          _ ≤ (10 : ℝ) ^ 27 * L := mul_le_mul_of_nonneg_left hL_ge_100 (by positivity)
      linarith only [h1, h2, hE_le_L]
    have h1620 : (1620 : ℝ) < Real.exp 2000 := by
      have := Real.add_one_le_exp (2000 : ℝ)
      linarith
    have h1620' : (1620 : ℝ) < Real.exp (((10 : ℝ) ^ 28 / 4) * L - E) :=
      lt_of_lt_of_le h1620 (Real.exp_le_exp.mpr hgap)
    have hmul := mul_lt_mul_of_pos_right h1620' (Real.exp_pos (-((10 : ℝ) ^ 28 / 4) * L))
    rw [← Real.exp_add] at hmul
    have hexp_simp : ((10 : ℝ) ^ 28 / 4) * L - E + -((10 : ℝ) ^ 28 / 4) * L = -E := by ring
    rw [hexp_simp] at hmul
    have hhalf := mul_lt_mul_of_pos_left hmul (by norm_num : (0 : ℝ) < 1 / 2)
    simpa only [← mul_assoc, show (1 / 2 : ℝ) * 1620 = 810 by norm_num] using hhalf
  linarith only [hlow', hmax_le, hterm1_lt, hterm2_lt]

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1
