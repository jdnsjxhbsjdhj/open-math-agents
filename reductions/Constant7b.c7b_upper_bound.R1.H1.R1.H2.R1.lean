import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1
import Mathlib

-- Reduction Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1
-- Credit: @bigdegenenergy
-- Reduces the Bruiltet-Philippon simultaneous algebraic approximation measure for (pi, omega)
-- to (H1) a Bombieri-Vaaler / Minkowski Siegel lemma producing a small-height bivariate integer
-- polynomial vanishing at (alpha, beta) of degree D = 2 * Nat.sqrt d + 1, and (H2) an algebraic
-- independence measure for (pi, omega) at bounded degree D <= 3 * 10 ^ 14.

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1

open Real

private lemma pow_sub_lip {x u R : ℝ} (hR : 1 ≤ R) (hx : |x| ≤ R) (hu : |u| ≤ R) :
    ∀ k : ℕ, |x ^ k - u ^ k| ≤ (k : ℝ) * R ^ k * |x - u|
  | 0 => by simp
  | k + 1 => by
    have ih := pow_sub_lip hR hx hu k
    have hR0 : 0 ≤ R := by linarith
    have hRk : R ^ k ≤ R ^ (k + 1) := by
      rw [pow_succ]
      nlinarith [pow_nonneg hR0 k]
    have hsplit : x ^ (k + 1) - u ^ (k + 1) = (x - u) * x ^ k + u * (x ^ k - u ^ k) := by ring
    rw [hsplit]
    have htri := abs_add_le ((x - u) * x ^ k) (u * (x ^ k - u ^ k))
    have h1 : |(x - u) * x ^ k| ≤ R ^ (k + 1) * |x - u| := by
      rw [abs_mul, abs_pow]
      have hxk : |x| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg x) hx k
      have hxk' : |x| ^ k ≤ R ^ (k + 1) := le_trans hxk hRk
      calc |x - u| * |x| ^ k ≤ |x - u| * R ^ (k + 1) :=
            mul_le_mul_of_nonneg_left hxk' (abs_nonneg _)
        _ = R ^ (k + 1) * |x - u| := mul_comm _ _
    have h2 : |u * (x ^ k - u ^ k)| ≤ (k : ℝ) * R ^ (k + 1) * |x - u| := by
      rw [abs_mul]
      calc |u| * |x ^ k - u ^ k| ≤ R * ((k : ℝ) * R ^ k * |x - u|) :=
            mul_le_mul hu ih (abs_nonneg _) hR0
        _ = (k : ℝ) * R ^ (k + 1) * |x - u| := by rw [pow_succ]; ring
    have hcast : ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) * |x - u| =
        R ^ (k + 1) * |x - u| + (k : ℝ) * R ^ (k + 1) * |x - u| := by
      push_cast
      ring
    linarith

private lemma monomial_lip {x y u v R : ℝ} (hR : 1 ≤ R)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) (a b : ℕ) :
    |x ^ a * y ^ b - u ^ a * v ^ b| ≤
      ((a + b : ℕ) : ℝ) * R ^ (a + b) * max |x - u| |y - v| := by
  have hR0 : 0 ≤ R := by linarith
  have hsplit : x ^ a * y ^ b - u ^ a * v ^ b =
      (x ^ a - u ^ a) * y ^ b + u ^ a * (y ^ b - v ^ b) := by ring
  rw [hsplit]
  have htri := abs_add_le ((x ^ a - u ^ a) * y ^ b) (u ^ a * (y ^ b - v ^ b))
  have ha := pow_sub_lip hR hx hu a
  have hb := pow_sub_lip hR hy hv b
  have hyb : |y ^ b| ≤ R ^ b := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg y) hy b
  have hua : |u ^ a| ≤ R ^ a := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg u) hu a
  have h1 : |(x ^ a - u ^ a) * y ^ b| ≤
      (a : ℝ) * R ^ (a + b) * max |x - u| |y - v| := by
    rw [abs_mul]
    calc |x ^ a - u ^ a| * |y ^ b|
        ≤ ((a : ℝ) * R ^ a * |x - u|) * R ^ b :=
          mul_le_mul ha hyb (abs_nonneg _) (by positivity)
      _ = (a : ℝ) * R ^ (a + b) * |x - u| := by rw [pow_add]; ring
      _ ≤ (a : ℝ) * R ^ (a + b) * max |x - u| |y - v| :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have h2 : |u ^ a * (y ^ b - v ^ b)| ≤
      (b : ℝ) * R ^ (a + b) * max |x - u| |y - v| := by
    rw [abs_mul]
    calc |u ^ a| * |y ^ b - v ^ b|
        ≤ R ^ a * ((b : ℝ) * R ^ b * |y - v|) :=
          mul_le_mul hua hb (abs_nonneg _) (by positivity)
      _ = (b : ℝ) * R ^ (a + b) * |y - v| := by rw [pow_add]; ring
      _ ≤ (b : ℝ) * R ^ (a + b) * max |x - u| |y - v| :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hcast : ((a + b : ℕ) : ℝ) * R ^ (a + b) * max |x - u| |y - v| =
      (a : ℝ) * R ^ (a + b) * max |x - u| |y - v| +
        (b : ℝ) * R ^ (a + b) * max |x - u| |y - v| := by
    push_cast
    ring
  linarith

private lemma finsupp_fin2_sum (m : Fin 2 →₀ ℕ) :
    m.sum (fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma finsupp_fin2_prod (m : Fin 2 →₀ ℕ) (x y : ℝ) :
    m.prod (fun i e => (![x, y] i) ^ e) = x ^ m 0 * y ^ m 1 := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp

private lemma aeval_fin2_eq (P : MvPolynomial (Fin 2) ℤ) (x y : ℝ) :
    MvPolynomial.aeval ![x, y] P =
      ∑ m ∈ P.support, ((P.coeff m : ℤ) : ℝ) * (x ^ m 0 * y ^ m 1) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

private lemma support_card_le (P : MvPolynomial (Fin 2) ℤ) {D : ℕ} (hD : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ 2 := by
  let S : Finset (Fin 2 →₀ ℕ) :=
    (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).image
      (fun p => Finsupp.single (0 : Fin 2) p.1 + Finsupp.single (1 : Fin 2) p.2)
  have hsub : P.support ⊆ S := by
    intro m hm
    have hdeg : m 0 + m 1 ≤ D := by
      have hle := MvPolynomial.le_totalDegree hm
      rw [finsupp_fin2_sum] at hle
      exact le_trans hle hD
    rw [Finset.mem_image]
    refine ⟨(m 0, m 1), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    · ext i
      fin_cases i <;> simp
  calc P.support.card ≤ S.card := Finset.card_le_card hsub
    _ ≤ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).card := Finset.card_image_le
    _ = (D + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range]; ring

private lemma mvpoly_lip (P : MvPolynomial (Fin 2) ℤ) {D : ℕ} {C x y u v R : ℝ}
    (hD : P.totalDegree ≤ D) (hC0 : 0 ≤ C) (hC : ∀ m, |((P.coeff m : ℤ) : ℝ)| ≤ C)
    (hR : 1 ≤ R) (hx : |x| ≤ R) (hy : |y| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) :
    |MvPolynomial.aeval ![x, y] P - MvPolynomial.aeval ![u, v] P| ≤
      ((D + 1 : ℝ) ^ 2) * (D : ℝ) * R ^ D * C * max |x - u| |y - v| := by
  rw [aeval_fin2_eq, aeval_fin2_eq, ← Finset.sum_sub_distrib]
  have hstep :
      |∑ m ∈ P.support, (((P.coeff m : ℤ) : ℝ) * (x ^ m 0 * y ^ m 1) -
          ((P.coeff m : ℤ) : ℝ) * (u ^ m 0 * v ^ m 1))| ≤
        ∑ m ∈ P.support, (D : ℝ) * R ^ D * C * max |x - u| |y - v| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun m hm => ?_
    have hfac : ((P.coeff m : ℤ) : ℝ) * (x ^ m 0 * y ^ m 1) - ((P.coeff m : ℤ) : ℝ) * (u ^ m 0 * v ^ m 1) =
        ((P.coeff m : ℤ) : ℝ) * (x ^ m 0 * y ^ m 1 - u ^ m 0 * v ^ m 1) := by ring
    rw [hfac, abs_mul]
    have hdeg : m 0 + m 1 ≤ D := by
      have hle := MvPolynomial.le_totalDegree hm
      rw [finsupp_fin2_sum] at hle
      exact le_trans hle hD
    have hml := monomial_lip hR hx hy hu hv (m 0) (m 1)
    have hdeg_r : ((m 0 + m 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdeg
    have hRpow : R ^ (m 0 + m 1) ≤ R ^ D := pow_le_pow_right₀ hR hdeg
    have hml' : |x ^ m 0 * y ^ m 1 - u ^ m 0 * v ^ m 1| ≤
        (D : ℝ) * R ^ D * max |x - u| |y - v| := by
      calc |x ^ m 0 * y ^ m 1 - u ^ m 0 * v ^ m 1|
          ≤ ((m 0 + m 1 : ℕ) : ℝ) * R ^ (m 0 + m 1) * max |x - u| |y - v| := hml
        _ ≤ (D : ℝ) * R ^ D * max |x - u| |y - v| := by
            have hmax0 : 0 ≤ max |x - u| |y - v| := le_trans (abs_nonneg _) (le_max_left _ _)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hdeg_r hRpow (by positivity) (by positivity)) hmax0
    calc |((P.coeff m : ℤ) : ℝ)| * |x ^ m 0 * y ^ m 1 - u ^ m 0 * v ^ m 1|
        ≤ C * ((D : ℝ) * R ^ D * max |x - u| |y - v|) :=
          mul_le_mul (hC m) hml' (abs_nonneg _) hC0
      _ = (D : ℝ) * R ^ D * C * max |x - u| |y - v| := by ring
  rw [Finset.sum_const, nsmul_eq_mul] at hstep
  have hcard : (P.support.card : ℝ) ≤ (D + 1 : ℝ) ^ 2 := by
    exact_mod_cast support_card_le P hD
  have hnonneg : 0 ≤ (D : ℝ) * R ^ D * C * max |x - u| |y - v| := by
    have hmax0 : 0 ≤ max |x - u| |y - v| := le_trans (abs_nonneg _) (le_max_left _ _)
    have hR0 : 0 ≤ R := by linarith
    positivity
  calc |∑ m ∈ P.support, (((P.coeff m : ℤ) : ℝ) * (x ^ m 0 * y ^ m 1) -
          ((P.coeff m : ℤ) : ℝ) * (u ^ m 0 * v ^ m 1))|
      ≤ (P.support.card : ℝ) * ((D : ℝ) * R ^ D * C * max |x - u| |y - v|) := hstep
    _ ≤ ((D + 1 : ℝ) ^ 2) * ((D : ℝ) * R ^ D * C * max |x - u| |y - v|) :=
        mul_le_mul_of_nonneg_right hcard hnonneg
    _ = ((D + 1 : ℝ) ^ 2) * (D : ℝ) * R ^ D * C * max |x - u| |y - v| := by ring

/-- Bombieri-Vaaler / Minkowski bivariate Siegel lemma: for any real number field `K` of degree
`d` and elements `α, β ∈ K` of absolute logarithmic heights at most `h ≥ 10`, there exists a
nonzero integer polynomial `P ∈ ℤ[X, Y]` of total degree at most `D = 2 * Nat.sqrt d + 1`
vanishing at `(α, β)` whose coefficients are bounded in absolute value by `exp (3 * D * h)`. -/
def H1 : Prop :=
  ∀ (K : IntermediateField ℚ ℝ) [NumberField K] (α β : K) (h : ℝ),
    let d : ℕ := Module.finrank ℚ K
    let D : ℕ := 2 * Nat.sqrt d + 1
    10 ≤ h →
    Height.logHeight₁ α / (d : ℝ) ≤ h →
    Height.logHeight₁ β / (d : ℝ) ≤ h →
    ∃ P : MvPolynomial (Fin 2) ℤ,
      P ≠ 0 ∧
      P.totalDegree ≤ D ∧
      MvPolynomial.aeval ![((α : ℝ)), ((β : ℝ))] P = 0 ∧
      ∀ m : Fin 2 →₀ ℕ, |((P.coeff m : ℤ) : ℝ)| ≤ Real.exp (3 * (D : ℝ) * h)

/-- Algebraic independence measure for `(pi, omega)` at bounded degree `D ≤ 3 * 10 ^ 14`:
for sufficiently large log-height `H`, every nonzero integer polynomial `P ∈ ℤ[X, Y]` of total
degree at most `D` with coefficients bounded by `exp H` satisfies
`exp (-10 ^ 10 * D ^ 2 * H) ≤ |P(pi, omega)|`. -/
def H2 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∃ H₀ : ℝ, ∀ (D : ℕ) (H : ℝ) (P : MvPolynomial (Fin 2) ℤ),
    1 ≤ D →
    D ≤ 3 * 10 ^ 14 →
    H₀ ≤ H →
    P ≠ 0 →
    P.totalDegree ≤ D →
    (∀ m : Fin 2 →₀ ℕ, |((P.coeff m : ℤ) : ℝ)| ≤ Real.exp H) →
    Real.exp (-((10 : ℝ) ^ 10) * (D : ℝ) ^ 2 * H) ≤
      |MvPolynomial.aeval ![Real.pi, ω] P|

theorem main : H1 → H2 → OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1.H2 := by
  intro h1 h2
  set ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  rcases h2 with ⟨H₀, hH2⟩
  let R₀ : ℝ := max |Real.pi| |ω| + 1
  have hR₀_ge1 : 1 ≤ R₀ := by
    dsimp [R₀]
    linarith [le_trans (abs_nonneg Real.pi) (le_max_left |Real.pi| |ω|)]
  let Dmax : ℕ := 3 * 10 ^ 14
  let Mconst : ℝ := ((Dmax + 1 : ℝ) ^ 2) * (Dmax : ℝ) * R₀ ^ Dmax
  refine ⟨max (max 10 (max H₀ 0)) (Real.log (max Mconst 1) + 1), ?_⟩
  intro K _ α β h d hd_le hh_ge hα hβ
  have hd_pos_nat : 1 ≤ d := Module.finrank_pos (R := ℚ) (M := K)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos_nat
  have hh_ge10 : 10 ≤ h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hh_ge
  have hh_geH0 : H₀ ≤ h :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hh_ge
  have hh_geLog : Real.log (max Mconst 1) + 1 ≤ h := le_trans (le_max_right _ _) hh_ge
  have hh_pos : 0 < h := by linarith
  by_cases hfar : 1 ≤ max |Real.pi - (α : ℝ)| |ω - (β : ℝ)|
  · have hexp_le1 : Real.exp (-((10 : ℝ) ^ 12) * (d : ℝ) ^ ((3 : ℝ) / 2) * h) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hdr : 0 ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hd_pos.le _
      nlinarith
    exact le_trans hexp_le1 hfar
  · push Not at hfar
    have hpi_close : |Real.pi - (α : ℝ)| < 1 := lt_of_le_of_lt (le_max_left _ _) hfar
    have hω_close : |ω - (β : ℝ)| < 1 := lt_of_le_of_lt (le_max_right _ _) hfar
    have hpi_le : |Real.pi| ≤ R₀ := by
      dsimp [R₀]
      linarith [le_max_left |Real.pi| |ω|]
    have hω_le : |ω| ≤ R₀ := by
      dsimp [R₀]
      linarith [le_max_right |Real.pi| |ω|]
    have hα_le : |(α : ℝ)| ≤ R₀ := by
      have htri : |(α : ℝ)| ≤ |Real.pi| + |Real.pi - (α : ℝ)| := by
        have := abs_sub_le (α : ℝ) Real.pi 0
        rw [sub_zero, sub_zero, abs_sub_comm] at this
        linarith
      linarith [le_max_left |Real.pi| |ω|]
    have hβ_le : |(β : ℝ)| ≤ R₀ := by
      have htri : |(β : ℝ)| ≤ |ω| + |ω - (β : ℝ)| := by
        have := abs_sub_le (β : ℝ) ω 0
        rw [sub_zero, sub_zero, abs_sub_comm] at this
        linarith
      linarith [le_max_right |Real.pi| |ω|]
    set D : ℕ := 2 * Nat.sqrt d + 1
    have hD_ge3 : 3 ≤ D := by
      have hs1 : 1 ≤ Nat.sqrt d := Nat.sqrt_pos.mpr hd_pos_nat
      omega
    have hD_ge1 : 1 ≤ D := by omega
    have hD_le_max : D ≤ Dmax := by
      have hsq : Nat.sqrt d ≤ 10 ^ 14 := by
        calc Nat.sqrt d ≤ Nat.sqrt (10 ^ 28) := Nat.sqrt_le_sqrt hd_le
          _ = Nat.sqrt (10 ^ 14 * 10 ^ 14) := by norm_num
          _ = 10 ^ 14 := Nat.sqrt_eq (10 ^ 14)
      dsimp [D, Dmax]
      omega
    obtain ⟨P, hP_ne, hP_deg, hP_zero, hP_coeff⟩ := h1 K α β h hh_ge10 hα hβ
    set H : ℝ := 3 * (D : ℝ) * h
    have hD_r_ge3 : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge3
    have hH_ge_h : h ≤ H := by
      dsimp [H]
      nlinarith
    have hH_ge_H0 : H₀ ≤ H := le_trans hh_geH0 hH_ge_h
    have haim := hH2 D H P hD_ge1 hD_le_max hH_ge_H0 hP_ne hP_deg hP_coeff
    have hlip := mvpoly_lip P hP_deg (Real.exp_pos H).le hP_coeff hR₀_ge1
      hpi_le hω_le hα_le hβ_le
    rw [hP_zero, sub_zero] at hlip
    have hD_le_Dmax_r : (D : ℝ) ≤ (Dmax : ℝ) := by exact_mod_cast hD_le_max
    have hM_le : ((D + 1 : ℝ) ^ 2) * (D : ℝ) * R₀ ^ D ≤ Mconst := by
      dsimp [Mconst]
      have h1 : (D + 1 : ℝ) ^ 2 ≤ (Dmax + 1 : ℝ) ^ 2 := by
        nlinarith
      have h2 : R₀ ^ D ≤ R₀ ^ Dmax := pow_le_pow_right₀ hR₀_ge1 hD_le_max
      have h3 : ((D + 1 : ℝ) ^ 2) * (D : ℝ) ≤ ((Dmax + 1 : ℝ) ^ 2) * (Dmax : ℝ) :=
        mul_le_mul h1 hD_le_Dmax_r (by positivity) (by positivity)
      exact mul_le_mul h3 h2 (by positivity) (by positivity)
    have hM_le_expH : Mconst ≤ Real.exp H := by
      have hmax_pos : 0 < max Mconst 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have h1 : Mconst ≤ Real.exp (Real.log (max Mconst 1)) := by
        rw [Real.exp_log hmax_pos]
        exact le_max_left _ _
      exact le_trans h1 (Real.exp_le_exp.mpr (by linarith))
    have hcoeff_le_exp2H :
        ((D + 1 : ℝ) ^ 2) * (D : ℝ) * R₀ ^ D * Real.exp H ≤ Real.exp (2 * H) := by
      calc ((D + 1 : ℝ) ^ 2) * (D : ℝ) * R₀ ^ D * Real.exp H
          ≤ Mconst * Real.exp H := mul_le_mul_of_nonneg_right hM_le (Real.exp_pos H).le
        _ ≤ Real.exp H * Real.exp H := mul_le_mul_of_nonneg_right hM_le_expH (Real.exp_pos H).le
        _ = Real.exp (2 * H) := by rw [← Real.exp_add]; ring_nf
    have hmax_nonneg : 0 ≤ max |Real.pi - (α : ℝ)| |ω - (β : ℝ)| :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    have hupper : |MvPolynomial.aeval ![Real.pi, ω] P| ≤
        Real.exp (2 * H) * max |Real.pi - (α : ℝ)| |ω - (β : ℝ)| :=
      le_trans hlip (mul_le_mul_of_nonneg_right hcoeff_le_exp2H hmax_nonneg)
    have hcomb : Real.exp (-((10 : ℝ) ^ 10) * (D : ℝ) ^ 2 * H) ≤
        Real.exp (2 * H) * max |Real.pi - (α : ℝ)| |ω - (β : ℝ)| :=
      le_trans haim hupper
    have hdiv : Real.exp (-((10 : ℝ) ^ 10 * (D : ℝ) ^ 2 * H + 2 * H)) ≤
        max |Real.pi - (α : ℝ)| |ω - (β : ℝ)| := by
      calc Real.exp (-((10 : ℝ) ^ 10 * (D : ℝ) ^ 2 * H + 2 * H))
          = Real.exp (-(2 * H)) * Real.exp (-((10 : ℝ) ^ 10) * (D : ℝ) ^ 2 * H) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(2 * H)) * (Real.exp (2 * H) * max |Real.pi - (α : ℝ)| |ω - (β : ℝ)|) :=
            mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le
        _ = (Real.exp (-(2 * H)) * Real.exp (2 * H)) * max |Real.pi - (α : ℝ)| |ω - (β : ℝ)| := by
            ring
        _ = max |Real.pi - (α : ℝ)| |ω - (β : ℝ)| := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hsqrt_le : (Nat.sqrt d : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq_le : (Nat.sqrt d : ℝ) ^ 2 ≤ (d : ℝ) := by
        exact_mod_cast Nat.sqrt_le' d
      have hr : ((Nat.sqrt d : ℝ) ^ 2) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (sq_nonneg _) hsq_le (by norm_num)
      have hl : ((Nat.sqrt d : ℝ) ^ 2) ^ ((1 : ℝ) / 2) = (Nat.sqrt d : ℝ) := by
        rw [← Real.rpow_natCast (Nat.sqrt d : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      linarith
    have hd_half_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow hd_ge1 (by norm_num)
    have hD_le_3sqrt : (D : ℝ) ≤ 3 * (d : ℝ) ^ ((1 : ℝ) / 2) := by
      have hDcast : (D : ℝ) = 2 * (Nat.sqrt d : ℝ) + 1 := by
        dsimp [D]
        push_cast
        ring
      linarith
    have hD_pow3 : (D : ℝ) ^ 3 ≤ 27 * (d : ℝ) ^ ((3 : ℝ) / 2) := by
      have h3 : (D : ℝ) ^ 3 ≤ (3 * (d : ℝ) ^ ((1 : ℝ) / 2)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hD_le_3sqrt 3
      have hr : (3 * (d : ℝ) ^ ((1 : ℝ) / 2)) ^ 3 = 27 * (d : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ ((1 : ℝ) / 2)) 3,
          ← Real.rpow_mul hd_pos.le]
        norm_num
      linarith
    have hd_half_le_32 : (d : ℝ) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num)
    have hD_le_3d32 : (D : ℝ) ≤ 3 * (d : ℝ) ^ ((3 : ℝ) / 2) := by linarith
    have hexp_cmp :
        -((10 : ℝ) ^ 12) * (d : ℝ) ^ ((3 : ℝ) / 2) * h ≤
          -((10 : ℝ) ^ 10 * (D : ℝ) ^ 2 * H + 2 * H) := by
      have heq : (10 : ℝ) ^ 10 * (D : ℝ) ^ 2 * H + 2 * H =
          (3 * (10 : ℝ) ^ 10 * (D : ℝ) ^ 3 + 6 * (D : ℝ)) * h := by
        dsimp [H]
        ring
      rw [heq]
      have hcoef : 3 * (10 : ℝ) ^ 10 * (D : ℝ) ^ 3 + 6 * (D : ℝ) ≤
          (10 : ℝ) ^ 12 * (d : ℝ) ^ ((3 : ℝ) / 2) := by
        have h1 : 3 * (10 : ℝ) ^ 10 * (D : ℝ) ^ 3 ≤
            3 * (10 : ℝ) ^ 10 * (27 * (d : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hD_pow3 (by positivity)
        have h2 : 6 * (D : ℝ) ≤ 6 * (3 * (d : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hD_le_3d32 (by norm_num)
        have hdr_pos : 0 ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hd_pos.le _
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hcoef hh_pos.le
      linarith
    exact le_trans (Real.exp_le_exp.mpr hexp_cmp) hdiv

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1
