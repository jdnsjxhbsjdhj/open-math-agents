import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of `OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1.H1` to four
independent, decoupled leaves:
- `H1`: Buthe (2016, Math. Comp. 85, Theorem 2) finite-RH Chebyshev psi bound on
  `100 ≤ t ≤ Real.exp 40`: `|Chebyshev.psi t - t| ≤ Real.sqrt t`.
- `H2`: Dusart (2018, Ramanujan J. 45, Theorem 1.3) one-sided asymptotic Chebyshev
  psi lower bound for `Real.exp 40 ≤ t`: `t - (12 / 5) * t / (Real.log t) ^ 3 ≤ Chebyshev.psi t`.
- `H3`: Integer prime-counting certificate for primes `1772201 ≤ p < 18000000`.
- `H4`: Single prime-counting lower bound `1151350 ≤ Nat.primeCounting 18000000` at
  the anchor `18000000`.

Combining `H1` and `H2` with Mathlib's Costa-Pereira inequality gives the uniform
one-sided Chebyshev theta lower bound `t - (5 / 2) * t / (Real.log t) ^ 3 ≤ Chebyshev.theta t`
for all `t ≥ 18000000`, and Abel summation from the anchor `18000000` closes the
large-prime range.
-/

namespace OMA.FiroozbakhtR2Helpers

open Real MeasureTheory Set

private lemma log4_lt : Real.log 4 < (139 / 100 : ℝ) := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  rw [h4, Real.log_pow]
  have h2 := Real.log_two_lt_d9
  linarith

theorem anchor_le_exp40 : (18000000 : ℝ) ≤ Real.exp 40 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := le_of_lt ((by norm_num : (2 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9)
  have hpow : (2 : ℝ) ^ 40 ≤ Real.exp 40 := by
    rw [show Real.exp 40 = (Real.exp 1) ^ 40 by simp [← Real.exp_nat_mul]]
    exact pow_le_pow_left₀ (by norm_num) he 40
  linarith [hpow, show (18000000 : ℝ) ≤ (2 : ℝ) ^ 40 by norm_num]

theorem log_anchor_bounds :
    (16.70585 : ℝ) ≤ Real.log 18000000 ∧ Real.log 18000000 ≤ (16.71 : ℝ) := by
  have hsplit : (18000000 : ℝ) = (2 : ℝ) ^ 24 * (1 + (1222784 / 16777216 : ℝ)) := by norm_num
  have hlog : Real.log 18000000 = 24 * Real.log 2 + Real.log (1 + (1222784 / 16777216 : ℝ)) := by
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlo_u : (7032 / 100000 : ℝ) ≤ Real.log (1 + (1222784 / 16777216 : ℝ)) := by
    have h := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 1222784 / 16777216)
    have hnum : (7032 / 100000 : ℝ) ≤
        2 * (1222784 / 16777216 : ℝ) / ((1222784 / 16777216 : ℝ) + 2) := by norm_num
    exact hnum.trans h.le
  have hhi_u : Real.log (1 + (1222784 / 16777216 : ℝ)) ≤ (73 / 1000 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + (1222784 / 16777216 : ℝ))
    have hnum : (1 + (1222784 / 16777216 : ℝ)) - 1 ≤ (73 / 1000 : ℝ) := by norm_num
    exact h.trans hnum
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  constructor
  · rw [hlog]; linarith only [hlo_u, h2lo]
  · rw [hlog]; linarith only [hhi_u, h2hi]

theorem sqrt_anchor_bounds :
    (4242 : ℝ) ≤ Real.sqrt 18000000 ∧ Real.sqrt 18000000 ≤ (4243 : ℝ) := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [Real.sqrt_le_left (by norm_num)]
    norm_num

private lemma log_cube_le_const_mul_sqrt {A t : ℝ} (hA : 0 < A) (hlogA : 6 ≤ Real.log A)
    (ht : A ≤ t) :
    (Real.log t) ^ 3 ≤ ((Real.log A) ^ 3 / Real.sqrt A) * Real.sqrt t := by
  have ht_pos : 0 < t := hA.trans_le ht
  let s : ℝ := Real.exp (Real.log t / 6)
  let s0 : ℝ := Real.exp (Real.log A / 6)
  have hs_pos : 0 < s := Real.exp_pos _
  have hs0_pos : 0 < s0 := Real.exp_pos _
  have hlog_le : Real.log A ≤ Real.log t := Real.log_le_log hA ht
  have hs0_le_s : s0 ≤ s := Real.exp_le_exp.mpr (by linarith)
  have hratio_ge : 1 ≤ s / s0 := (one_le_div hs0_pos).mpr hs0_le_s
  have hsub := Real.log_le_sub_one_of_pos (div_pos hs_pos hs0_pos)
  rw [Real.log_div hs_pos.ne' hs0_pos.ne', Real.log_exp, Real.log_exp] at hsub
  have hmul_ge : (Real.log A / 6 - 1) * 1 ≤ (Real.log A / 6 - 1) * (s / s0) :=
    mul_le_mul_of_nonneg_left hratio_ge (by linarith)
  have hlog_div : Real.log t / 6 ≤ (Real.log A / 6) * (s / s0) := by linarith
  have hlog_lin : Real.log t ≤ (Real.log A / s0) * s := by
    have : Real.log t ≤ Real.log A * (s / s0) := by linarith
    simpa [div_mul_eq_mul_div, mul_div_assoc] using this
  have hlogt_nn : 0 ≤ Real.log t := by linarith
  have hcube : (Real.log t) ^ 3 ≤ ((Real.log A / s0) * s) ^ 3 :=
    pow_le_pow_left₀ hlogt_nn hlog_lin 3
  have hs3 : s ^ 3 = Real.sqrt t := by
    have hsq : (s ^ 3) ^ 2 = t := by
      have h6 : (s ^ 3) ^ 2 = s ^ 6 := by ring
      rw [h6]
      dsimp [s]
      rw [← Real.exp_nat_mul, show (6 : ℕ) * (Real.log t / 6) = Real.log t by ring,
        Real.exp_log ht_pos]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hs03 : s0 ^ 3 = Real.sqrt A := by
    have hsq : (s0 ^ 3) ^ 2 = A := by
      have h6 : (s0 ^ 3) ^ 2 = s0 ^ 6 := by ring
      rw [h6]
      dsimp [s0]
      rw [← Real.exp_nat_mul, show (6 : ℕ) * (Real.log A / 6) = Real.log A by ring,
        Real.exp_log hA]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  calc
    (Real.log t) ^ 3 ≤ ((Real.log A / s0) * s) ^ 3 := hcube
    _ = ((Real.log A) ^ 3 / s0 ^ 3) * s ^ 3 := by ring
    _ = ((Real.log A) ^ 3 / Real.sqrt A) * Real.sqrt t := by rw [hs3, hs03]

private lemma sqrt_le_div_log_cube_18M {t : ℝ} (ht : 18000000 ≤ t) :
    (11 / 5 : ℝ) * Real.sqrt t ≤ (5 / 2 : ℝ) * t / (Real.log t) ^ 3 := by
  have hlogA := log_anchor_bounds
  have hsqrtA := sqrt_anchor_bounds
  have hlogt_pos : 0 < Real.log t := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 18000000) ht
    linarith
  have hmain := log_cube_le_const_mul_sqrt (by norm_num : (0 : ℝ) < 18000000) (by linarith) ht
  have hcoef : (Real.log 18000000) ^ 3 / Real.sqrt 18000000 ≤ (25 / 22 : ℝ) := by
    have hnum : (Real.log 18000000) ^ 3 ≤ (16.71 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hlogA.2 3
    have hdiv : (Real.log 18000000) ^ 3 / Real.sqrt 18000000 ≤ (16.71 : ℝ) ^ 3 / 4242 :=
      div_le_div₀ (by positivity) hnum (by norm_num) hsqrtA.1
    linarith [hdiv, show (16.71 : ℝ) ^ 3 / 4242 ≤ (25 / 22 : ℝ) by norm_num]
  have hcube : (Real.log t) ^ 3 ≤ (25 / 22 : ℝ) * Real.sqrt t :=
    hmain.trans (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg t))
  rw [le_div_iff₀ (pow_pos hlogt_pos 3)]
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
  calc
    (11 / 5 : ℝ) * Real.sqrt t * (Real.log t) ^ 3
        ≤ (11 / 5 : ℝ) * Real.sqrt t * ((25 / 22 : ℝ) * Real.sqrt t) :=
      mul_le_mul_of_nonneg_left hcube (by positivity)
    _ = (5 / 2 : ℝ) * (Real.sqrt t * Real.sqrt t) := by ring
    _ = (5 / 2 : ℝ) * t := by rw [hsq]

private lemma sqrt_le_div_log_cube_exp40 {t : ℝ} (ht : Real.exp 40 ≤ t) :
    (17 : ℝ) * Real.sqrt t ≤ (1 / 10 : ℝ) * t / (Real.log t) ^ 3 := by
  have hA_pos : 0 < Real.exp 40 := Real.exp_pos 40
  have hlogA : Real.log (Real.exp 40) = 40 := Real.log_exp 40
  have hlogt_pos : 0 < Real.log t := by
    have := Real.log_le_log hA_pos ht
    linarith
  have hmain := log_cube_le_const_mul_sqrt hA_pos (by linarith) ht
  have hsqrtA : Real.sqrt (Real.exp 40) = Real.exp 20 := by
    have hsq : (Real.exp 20) ^ 2 = Real.exp 40 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [← hsq, Real.sqrt_sq (Real.exp_pos 20).le]
  have hexp20_ge : (5 / 2 : ℝ) ^ 20 ≤ Real.exp 20 := by
    have he : (5 / 2 : ℝ) ≤ Real.exp 1 :=
      le_of_lt ((by norm_num : (5 / 2 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9)
    rw [show Real.exp 20 = (Real.exp 1) ^ 20 by simp [← Real.exp_nat_mul]]
    exact pow_le_pow_left₀ (by norm_num) he 20
  have hcoef : (Real.log (Real.exp 40)) ^ 3 / Real.sqrt (Real.exp 40) ≤ (1 / 170 : ℝ) := by
    rw [hlogA, hsqrtA]
    have hdiv : (40 : ℝ) ^ 3 / Real.exp 20 ≤ (40 : ℝ) ^ 3 / (5 / 2 : ℝ) ^ 20 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hexp20_ge
    linarith [hdiv, show (40 : ℝ) ^ 3 / (5 / 2 : ℝ) ^ 20 ≤ (1 / 170 : ℝ) by norm_num]
  have hcube : (Real.log t) ^ 3 ≤ (1 / 170 : ℝ) * Real.sqrt t :=
    hmain.trans (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg t))
  rw [le_div_iff₀ (pow_pos hlogt_pos 3)]
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (hA_pos.le.trans ht)
  calc
    (17 : ℝ) * Real.sqrt t * (Real.log t) ^ 3
        ≤ (17 : ℝ) * Real.sqrt t * ((1 / 170 : ℝ) * Real.sqrt t) :=
      mul_le_mul_of_nonneg_left hcube (by positivity)
    _ = (1 / 10 : ℝ) * (Real.sqrt t * Real.sqrt t) := by ring
    _ = (1 / 10 : ℝ) * t := by rw [hsq]

private lemma rpow_le_const_mul_sqrt {t : ℝ} (ht : 18000000 ≤ t) :
    Real.sqrt (Real.sqrt t) ≤ (2 / 100 : ℝ) * Real.sqrt t ∧
    t ^ (3 : ℝ)⁻¹ ≤ (7 / 100 : ℝ) * Real.sqrt t ∧
    Real.sqrt (t ^ (3 : ℝ)⁻¹) ≤ (1 / 100 : ℝ) * Real.sqrt t ∧
    t ^ (5 : ℝ)⁻¹ ≤ (1 / 100 : ℝ) * Real.sqrt t := by
  have ht0 : 0 ≤ t := by linarith
  have hs0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hsq_t : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0
  have h1 : Real.sqrt (Real.sqrt t) ≤ (2 / 100 : ℝ) * Real.sqrt t := by
    rw [Real.sqrt_le_left (by positivity)]
    have h4 : (2 / 100 : ℝ) ^ 4 * t ^ 2 ≥ t := by nlinarith
    have hsq : ((2 / 100 : ℝ) * Real.sqrt t) ^ 2 = (2 / 100 : ℝ) ^ 2 * t := by
      rw [mul_pow, hsq_t]
    rw [hsq]
    have hle : Real.sqrt t ≤ (2 / 100 : ℝ) ^ 2 * t := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    exact hle
  have h2 : t ^ (3 : ℝ)⁻¹ ≤ (7 / 100 : ℝ) * Real.sqrt t := by
    by_contra hlt
    push Not at hlt
    have hp6 : ((7 / 100 : ℝ) * Real.sqrt t) ^ 6 < (t ^ (3 : ℝ)⁻¹) ^ 6 :=
      pow_lt_pow_left₀ hlt (by positivity) (by decide)
    have hL : ((7 / 100 : ℝ) * Real.sqrt t) ^ 6 = (7 / 100 : ℝ) ^ 6 * t ^ 3 := by
      have : (Real.sqrt t) ^ 6 = ((Real.sqrt t) ^ 2) ^ 3 := by ring
      rw [mul_pow, this, hsq_t]
    have hR : (t ^ (3 : ℝ)⁻¹) ^ 6 = t ^ 2 := by
      rw [← Real.rpow_natCast (t ^ (3 : ℝ)⁻¹) 6, ← Real.rpow_mul ht0]
      norm_num
    rw [hL, hR] at hp6
    have ht2 : 0 < t ^ 2 := by positivity
    have hnum : (1 : ℝ) ≤ (7 / 100 : ℝ) ^ 6 * 18000000 := by norm_num
    nlinarith
  have h3 : Real.sqrt (t ^ (3 : ℝ)⁻¹) ≤ (1 / 100 : ℝ) * Real.sqrt t := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : ((1 / 100 : ℝ) * Real.sqrt t) ^ 2 = (1 / 100 : ℝ) ^ 2 * t := by
      rw [mul_pow, hsq_t]
    rw [hsq]
    by_contra hlt
    push Not at hlt
    have hp3 : ((1 / 100 : ℝ) ^ 2 * t) ^ 3 < (t ^ (3 : ℝ)⁻¹) ^ 3 :=
      pow_lt_pow_left₀ hlt (by positivity) (by decide)
    have hR : (t ^ (3 : ℝ)⁻¹) ^ 3 = t := by
      rw [← Real.rpow_natCast (t ^ (3 : ℝ)⁻¹) 3, ← Real.rpow_mul ht0]
      norm_num
    rw [hR] at hp3
    have hnum : (1 : ℝ) ≤ ((1 / 100 : ℝ) ^ 2) ^ 3 * 18000000 ^ 2 := by norm_num
    have ht2 : 18000000 ^ 2 ≤ t ^ 2 := by nlinarith
    have hpos : 0 < t := by linarith
    nlinarith [mul_le_mul_of_nonneg_left ht2 (by positivity : (0 : ℝ) ≤ ((1 / 100 : ℝ) ^ 2) ^ 3)]
  have h4 : t ^ (5 : ℝ)⁻¹ ≤ (1 / 100 : ℝ) * Real.sqrt t := by
    by_contra hlt
    push Not at hlt
    have hp10 : ((1 / 100 : ℝ) * Real.sqrt t) ^ 10 < (t ^ (5 : ℝ)⁻¹) ^ 10 :=
      pow_lt_pow_left₀ hlt (by positivity) (by decide)
    have hL : ((1 / 100 : ℝ) * Real.sqrt t) ^ 10 = (1 / 100 : ℝ) ^ 10 * t ^ 5 := by
      have : (Real.sqrt t) ^ 10 = ((Real.sqrt t) ^ 2) ^ 5 := by ring
      rw [mul_pow, this, hsq_t]
    have hR : (t ^ (5 : ℝ)⁻¹) ^ 10 = t ^ 2 := by
      rw [← Real.rpow_natCast (t ^ (5 : ℝ)⁻¹) 10, ← Real.rpow_mul ht0]
      norm_num
    rw [hL, hR] at hp10
    have ht2 : 0 < t ^ 2 := by positivity
    have ht3 : 18000000 ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht 3
    have hnum : (1 : ℝ) ≤ (1 / 100 : ℝ) ^ 10 * 18000000 ^ 3 := by norm_num
    have hmul : (1 : ℝ) ≤ (1 / 100 : ℝ) ^ 10 * t ^ 3 :=
      hnum.trans (mul_le_mul_of_nonneg_left ht3 (by positivity))
    have : t ^ 2 ≤ (1 / 100 : ℝ) ^ 10 * t ^ 5 := by
      calc
        t ^ 2 = 1 * t ^ 2 := by ring
        _ ≤ ((1 / 100 : ℝ) ^ 10 * t ^ 3) * t ^ 2 := mul_le_mul_of_nonneg_right hmul ht2.le
        _ = (1 / 100 : ℝ) ^ 10 * t ^ 5 := by ring
    linarith
  exact ⟨h1, h2, h3, h4⟩

theorem theta_lower_from_psi
    (h1 : ∀ t : ℝ, 100 ≤ t → t ≤ Real.exp 40 → |Chebyshev.psi t - t| ≤ Real.sqrt t)
    (h2 : ∀ t : ℝ, Real.exp 40 ≤ t → t - (12 / 5 : ℝ) * t / (Real.log t) ^ 3 ≤ Chebyshev.psi t)
    {t : ℝ} (ht : 18000000 ≤ t) :
    t - (5 / 2 : ℝ) * t / (Real.log t) ^ 3 ≤ Chebyshev.theta t := by
  have ht0 : 0 ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi t
  have hhalf : t ^ (2 : ℝ)⁻¹ = Real.sqrt t := by rw [Real.sqrt_eq_rpow, one_div]
  rw [hhalf] at hcp
  have hconst_lt : Real.log 4 + 4 ≤ (54 / 10 : ℝ) := by linarith [log4_lt]
  rcases le_total t (Real.exp 40) with hle | hge
  · have hpsi_t : t - Real.sqrt t ≤ Chebyshev.psi t := by
      have := h1 t (by linarith) hle
      linarith [(abs_le.mp this).1]
    have hsqrt_ge : (100 : ℝ) ≤ Real.sqrt t := by
      rw [Real.le_sqrt (by norm_num) ht0]
      linarith
    have hsqrt_le : Real.sqrt t ≤ Real.exp 40 := by
      have : Real.sqrt t ≤ t := by
        rw [Real.sqrt_le_left ht0]
        nlinarith
      exact this.trans hle
    have hpsi2 : Chebyshev.psi (Real.sqrt t) ≤ Real.sqrt t + Real.sqrt (Real.sqrt t) := by
      have := h1 (Real.sqrt t) hsqrt_ge hsqrt_le
      linarith [(abs_le.mp this).2]
    have hcbrt_ge : (100 : ℝ) ≤ t ^ (3 : ℝ)⁻¹ := by
      by_contra hlt
      push Not at hlt
      have hp3 : (t ^ (3 : ℝ)⁻¹) ^ 3 < (100 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hlt (Real.rpow_nonneg ht0 _) (by decide)
      have hR : (t ^ (3 : ℝ)⁻¹) ^ 3 = t := by
        rw [← Real.rpow_natCast (t ^ (3 : ℝ)⁻¹) 3, ← Real.rpow_mul ht0]
        norm_num
      rw [hR] at hp3
      norm_num at hp3
      linarith
    have hcbrt_le : t ^ (3 : ℝ)⁻¹ ≤ Real.exp 40 := by
      have : t ^ (3 : ℝ)⁻¹ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
      rw [Real.rpow_one] at this
      exact this.trans hle
    have hpsi3 : Chebyshev.psi (t ^ (3 : ℝ)⁻¹) ≤ t ^ (3 : ℝ)⁻¹ + Real.sqrt (t ^ (3 : ℝ)⁻¹) := by
      have := h1 (t ^ (3 : ℝ)⁻¹) hcbrt_ge hcbrt_le
      linarith [(abs_le.mp this).2]
    have hpsi5 : Chebyshev.psi (t ^ (5 : ℝ)⁻¹) ≤ (54 / 10 : ℝ) * t ^ (5 : ℝ)⁻¹ := by
      calc
        Chebyshev.psi (t ^ (5 : ℝ)⁻¹) ≤ (Real.log 4 + 4) * t ^ (5 : ℝ)⁻¹ :=
          Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg ht0 _)
        _ ≤ (54 / 10 : ℝ) * t ^ (5 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hconst_lt (Real.rpow_nonneg ht0 _)
    obtain ⟨hb1, hb2, hb3, hb4⟩ := rpow_le_const_mul_sqrt ht
    have hdiff : Chebyshev.psi t - Chebyshev.theta t ≤ (6 / 5 : ℝ) * Real.sqrt t := by
      have hs_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      linarith
    have htheta_sqrt : t - (11 / 5 : ℝ) * Real.sqrt t ≤ Chebyshev.theta t := by linarith
    have hbridge := sqrt_le_div_log_cube_18M ht
    linarith
  · have hpsi_t := h2 t hge
    have h3_le : t ^ (3 : ℝ)⁻¹ ≤ Real.sqrt t := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    have h5_le : t ^ (5 : ℝ)⁻¹ ≤ Real.sqrt t := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    have h2_le : Chebyshev.psi (Real.sqrt t) ≤ (54 / 10 : ℝ) * Real.sqrt t := by
      calc
        Chebyshev.psi (Real.sqrt t) ≤ (Real.log 4 + 4) * Real.sqrt t :=
          Chebyshev.psi_le_const_mul_self (Real.sqrt_nonneg t)
        _ ≤ (54 / 10 : ℝ) * Real.sqrt t :=
          mul_le_mul_of_nonneg_right hconst_lt (Real.sqrt_nonneg t)
    have h3_psi : Chebyshev.psi (t ^ (3 : ℝ)⁻¹) ≤ (54 / 10 : ℝ) * Real.sqrt t := by
      calc
        Chebyshev.psi (t ^ (3 : ℝ)⁻¹) ≤ (Real.log 4 + 4) * t ^ (3 : ℝ)⁻¹ :=
          Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg ht0 _)
        _ ≤ (54 / 10 : ℝ) * t ^ (3 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hconst_lt (Real.rpow_nonneg ht0 _)
        _ ≤ (54 / 10 : ℝ) * Real.sqrt t := mul_le_mul_of_nonneg_left h3_le (by norm_num)
    have h5_psi : Chebyshev.psi (t ^ (5 : ℝ)⁻¹) ≤ (54 / 10 : ℝ) * Real.sqrt t := by
      calc
        Chebyshev.psi (t ^ (5 : ℝ)⁻¹) ≤ (Real.log 4 + 4) * t ^ (5 : ℝ)⁻¹ :=
          Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg ht0 _)
        _ ≤ (54 / 10 : ℝ) * t ^ (5 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hconst_lt (Real.rpow_nonneg ht0 _)
        _ ≤ (54 / 10 : ℝ) * Real.sqrt t := mul_le_mul_of_nonneg_left h5_le (by norm_num)
    have hdiff : Chebyshev.psi t - Chebyshev.theta t ≤ (17 : ℝ) * Real.sqrt t := by
      have hs_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      linarith
    have hbridge := sqrt_le_div_log_cube_exp40 hge
    have hcomb : (5 / 2 : ℝ) * t / (Real.log t) ^ 3 =
        (12 / 5 : ℝ) * t / (Real.log t) ^ 3 + (1 / 10 : ℝ) * t / (Real.log t) ^ 3 := by ring
    linarith

private lemma xpos_log_ne_zero {x : ℝ} (hx : 12 ≤ Real.log x) : x ≠ 0 := by
  rintro rfl
  simp only [Real.log_zero] at hx
  linarith

private lemma quadratic_pos {L : ℝ} (hL : 12 ≤ L) : 0 < L ^ 2 - L - 1 := by
  have h : 0 ≤ (L - 2) * (L + 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [h]

private theorem hasDerivAt_countComparison {x : ℝ} (hx : 12 ≤ Real.log x) :
    HasDerivAt (fun t : ℝ => t / (Real.log t - 1 - 1 / Real.log t))
      (((Real.log x) ^ 3 - 2 * (Real.log x) ^ 2 - Real.log x - 1) /
        ((Real.log x) ^ 2 - Real.log x - 1) ^ 2) x := by
  let L := Real.log x
  let Q := L ^ 2 - L - 1
  have hL : 0 < L := (show (0 : ℝ) < 12 by norm_num).trans_le hx
  have hQ : 0 < Q := quadratic_pos hx
  have hne : x ≠ 0 := xpos_log_ne_zero hx
  have hu : L - 1 - L⁻¹ = Q / L := by
    dsimp only [Q]
    field_simp [hL.ne']
  have hden : L - 1 - L⁻¹ ≠ 0 := by rw [hu]; exact (div_pos hQ hL).ne'
  have hlog := Real.hasDerivAt_log hne
  have hsub : HasDerivAt (fun t : ℝ => Real.log t - 1 - (Real.log t)⁻¹)
      (x⁻¹ - (-x⁻¹ / L ^ 2)) x :=
    (hlog.sub_const 1).sub (hlog.inv hL.ne')
  have hdiv := (hasDerivAt_id' x).fun_div hsub hden
  have hval : (1 * (L - 1 - L⁻¹) - x * (x⁻¹ - (-x⁻¹ / L ^ 2))) / (L - 1 - L⁻¹) ^ 2 =
      (L ^ 3 - 2 * L ^ 2 - L - 1) / Q ^ 2 := by
    rw [hu]
    dsimp only [Q]
    field_simp [hne, hL.ne', hQ.ne']
    ring
  change HasDerivAt (fun t : ℝ => t / (Real.log t - 1 - (Real.log t)⁻¹))
    ((1 * (L - 1 - L⁻¹) - x * (x⁻¹ - (-x⁻¹ / L ^ 2))) / (L - 1 - L⁻¹) ^ 2) x at hdiv
  rw [hval] at hdiv
  simpa only [one_div] using hdiv

private theorem deriv_countComparison_le {x : ℝ} (hx : 12 ≤ Real.log x) :
    ((Real.log x) ^ 3 - 2 * (Real.log x) ^ 2 - Real.log x - 1) /
      ((Real.log x) ^ 2 - Real.log x - 1) ^ 2 ≤
      1 / Real.log x - 3 / (Real.log x) ^ 4 := by
  let L := Real.log x
  let Q := L ^ 2 - L - 1
  have hL : 0 < L := (show (0 : ℝ) < 12 by norm_num).trans_le hx
  have hQ : 0 < Q := quadratic_pos hx
  have hQle : Q ≤ L ^ 2 := by dsimp only [Q]; linarith only [hL]
  have hs : Q ^ 2 ≤ L ^ 4 := by
    calc
      Q ^ 2 ≤ (L ^ 2) ^ 2 := pow_le_pow_left₀ hQ.le hQle 2
      _ = L ^ 4 := by ring
  have hfrac : (L ^ 3 - 2 * L ^ 2 - L - 1) / Q ^ 2 = 1 / L - (3 * L + 1) / (L * Q ^ 2) := by
    field_simp [hL.ne', hQ.ne']
    dsimp only [Q]
    ring
  have hgap : 3 / L ^ 4 ≤ (3 * L + 1) / (L * Q ^ 2) := by
    apply (div_le_div_iff₀ (pow_pos hL _) (mul_pos hL (pow_pos hQ _))).mpr
    calc
      3 * (L * Q ^ 2) = (3 * L) * Q ^ 2 := by ring
      _ ≤ (3 * L) * L ^ 4 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ (3 * L + 1) * L ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hL.le _)
  change (L ^ 3 - 2 * L ^ 2 - L - 1) / Q ^ 2 ≤ 1 / L - 3 / L ^ 4
  rw [hfrac]
  exact sub_le_sub_left hgap _

private theorem hasDerivAt_baseComparison {x : ℝ} (hx : 12 ≤ Real.log x) :
    HasDerivAt (fun t : ℝ => (t - (5 / 2 : ℝ) * t / (Real.log t) ^ 3) / Real.log t)
      (1 / Real.log x - 1 / (Real.log x) ^ 2 - (5 / 2 : ℝ) / (Real.log x) ^ 4 +
        10 / (Real.log x) ^ 5) x := by
  let L := Real.log x
  have hL : 0 < L := (show (0 : ℝ) < 12 by norm_num).trans_le hx
  have hne : x ≠ 0 := xpos_log_ne_zero hx
  have hlog := Real.hasDerivAt_log hne
  have hpow : HasDerivAt (fun t : ℝ => (Real.log t) ^ 3) (3 * L ^ 2 * x⁻¹) x :=
    hlog.fun_pow 3
  have hnum : HasDerivAt (fun t : ℝ => (5 / 2 : ℝ) * t) (5 / 2 : ℝ) x := by
    simpa using (hasDerivAt_id' x).const_mul (5 / 2 : ℝ)
  have htheta : HasDerivAt (fun t : ℝ => t - (5 / 2 : ℝ) * t / (Real.log t) ^ 3)
      (1 - ((5 / 2 : ℝ) * L ^ 3 - ((5 / 2 : ℝ) * x) * (3 * L ^ 2 * x⁻¹)) / (L ^ 3) ^ 2) x :=
    (hasDerivAt_id' x).fun_sub (hnum.fun_div hpow (pow_ne_zero 3 hL.ne'))
  have hval :
      ((1 - ((5 / 2 : ℝ) * L ^ 3 - ((5 / 2 : ℝ) * x) * (3 * L ^ 2 * x⁻¹)) / (L ^ 3) ^ 2) * L -
          (x - (5 / 2 : ℝ) * x / L ^ 3) * x⁻¹) / L ^ 2 =
        1 / L - 1 / L ^ 2 - (5 / 2 : ℝ) / L ^ 4 + 10 / L ^ 5 := by
    field_simp [hne, hL.ne']
    ring
  have hdiv := htheta.fun_div hlog hL.ne'
  rw [hval] at hdiv
  exact hdiv

theorem counting_from_theta_one_sided {A x : ℝ} (hA : 2 ≤ A) (hlogA : 12 ≤ Real.log A)
    (hx : A ≤ x)
    (hTheta : ∀ t ≥ A, t - (5 / 2 : ℝ) * t / (Real.log t) ^ 3 ≤ Chebyshev.theta t)
    (hThetaA : Chebyshev.theta A ≤ A + 4243)
    (hAnchor : A / (Real.log A - 1 - 1 / Real.log A) + 4243 / Real.log A +
      (5 / 2 : ℝ) * A / (Real.log A) ^ 4 ≤ (Nat.primeCounting ⌊A⌋₊ : ℝ)) :
    x / (Real.log x - 1 - 1 / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  let weight := fun t : ℝ => Chebyshev.theta t / (t * (Real.log t) ^ 2)
  let target := fun t : ℝ => t / (Real.log t - 1 - 1 / Real.log t)
  let base := fun t : ℝ => (t - (5 / 2 : ℝ) * t / (Real.log t) ^ 3) / Real.log t
  let rate := fun t : ℝ =>
    (((Real.log t) ^ 3 - 2 * (Real.log t) ^ 2 - Real.log t - 1) /
      ((Real.log t) ^ 2 - Real.log t - 1) ^ 2) -
    (1 / Real.log t - 1 / (Real.log t) ^ 2 - (5 / 2 : ℝ) / (Real.log t) ^ 4 +
      10 / (Real.log t) ^ 5)
  have logGe (t : ℝ) (ht : A ≤ t) : 12 ≤ Real.log t :=
    hlogA.trans (Real.log_le_log (by linarith) ht)
  have positive (t : ℝ) (ht : A ≤ t) : 0 < t ∧ 0 < Real.log t := by
    have hlt := logGe t ht
    exact ⟨by linarith, by linarith⟩
  have rateCont : ContinuousOn rate (Ici A) := by
    intro t ht
    have hlogt := logGe t ht
    have hL : 0 < Real.log t := by linarith
    have hQ := quadratic_pos hlogt
    have hlogc : ContinuousAt Real.log t := Real.continuousAt_log (xpos_log_ne_zero hlogt)
    have hnum : ContinuousAt (fun s : ℝ => (Real.log s) ^ 3 - 2 * (Real.log s) ^ 2 - Real.log s - 1) t :=
      (((hlogc.pow 3).sub (continuousAt_const.mul (hlogc.pow 2))).sub hlogc).sub continuousAt_const
    have hden : ContinuousAt (fun s : ℝ => (Real.log s) ^ 2 - Real.log s - 1) t :=
      ((hlogc.pow 2).sub hlogc).sub continuousAt_const
    have hleft := hnum.div (hden.pow 2) (pow_ne_zero 2 hQ.ne')
    have hinvpow (k : ℕ) (a : ℝ) : ContinuousAt (fun s : ℝ => a / (Real.log s) ^ k) t :=
      continuousAt_const.div (hlogc.pow k) (pow_ne_zero k hL.ne')
    have hinv : ContinuousAt (fun s : ℝ => 1 / Real.log s) t :=
      continuousAt_const.div hlogc hL.ne'
    have hright := (((hinv.sub (hinvpow 2 1)).sub (hinvpow 4 (5 / 2))).add (hinvpow 5 10))
    exact (hleft.sub hright).continuousWithinAt
  have intStart (t : ℝ) (ht : 2 ≤ t) : IntervalIntegrable weight volume 2 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq t)
  have intTail : IntervalIntegrable weight volume A x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).2
      ((Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set (Icc_subset_Icc_left hA))
  have intRate : IntervalIntegrable rate volume A x :=
    (rateCont.mono (fun _ ht => ht.1)).intervalIntegrable_of_Icc hx
  have rateBound (t : ℝ) (ht : t ∈ Icc A x) : rate t ≤ weight t := by
    have ⟨hp, hl⟩ := positive t ht.1
    have hlt := logGe t ht.1
    have hderiv := deriv_countComparison_le hlt
    have h4 : 0 ≤ 1 / (Real.log t) ^ 4 := by positivity
    have h5 : 0 ≤ 1 / (Real.log t) ^ 5 := by positivity
    have hr1 : rate t ≤ 1 / (Real.log t) ^ 2 - (5 / 2 : ℝ) / (Real.log t) ^ 5 := by
      dsimp only [rate]
      have h10 : (10 : ℝ) / (Real.log t) ^ 5 = 10 * (1 / (Real.log t) ^ 5) := by ring
      have h52_4 : (5 / 2 : ℝ) / (Real.log t) ^ 4 = (5 / 2 : ℝ) * (1 / (Real.log t) ^ 4) := by ring
      have h52_5 : (5 / 2 : ℝ) / (Real.log t) ^ 5 = (5 / 2 : ℝ) * (1 / (Real.log t) ^ 5) := by ring
      have h3_4 : (3 : ℝ) / (Real.log t) ^ 4 = 3 * (1 / (Real.log t) ^ 4) := by ring
      rw [h3_4] at hderiv
      rw [h10, h52_4, h52_5]
      linarith only [hderiv, h4, h5]
    calc
      rate t ≤ 1 / (Real.log t) ^ 2 - (5 / 2 : ℝ) / (Real.log t) ^ 5 := hr1
      _ = (t - (5 / 2 : ℝ) * t / (Real.log t) ^ 3) / (t * (Real.log t) ^ 2) := by
        field_simp [hp.ne', hl.ne']
      _ ≤ weight t := div_le_div_of_nonneg_right (hTheta t ht.1)
        (mul_nonneg hp.le (sq_nonneg (Real.log t)))
  have integralRate : (∫ t in A..x, rate t) = target x - base x - (target A - base A) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ intRate
    intro t ht
    rw [uIcc_of_le hx] at ht
    exact (hasDerivAt_countComparison (logGe t ht.1)).fun_sub
      (hasDerivAt_baseComparison (logGe t ht.1))
  have integralBound := intervalIntegral.integral_mono_on hx intRate intTail rateBound
  rw [integralRate] at integralBound
  have split := intervalIntegral.integral_add_adjacent_intervals (intStart A hA) intTail
  have piA := Chebyshev.primeCounting_eq_theta_div_log_add_integral hA
  have piX := Chebyshev.primeCounting_eq_theta_div_log_add_integral (hA.trans hx)
  change (Nat.primeCounting ⌊A⌋₊ : ℝ) = Chebyshev.theta A / Real.log A +
    (∫ t in 2..A, weight t) at piA
  change (Nat.primeCounting ⌊x⌋₊ : ℝ) = Chebyshev.theta x / Real.log x +
    (∫ t in 2..x, weight t) at piX
  have pointLo : base x ≤ Chebyshev.theta x / Real.log x :=
    div_le_div_of_nonneg_right (hTheta x hx) (positive x hx).2.le
  have pointHi : Chebyshev.theta A / Real.log A ≤ A / Real.log A + 4243 / Real.log A := by
    have hl := (positive A le_rfl).2
    calc
      Chebyshev.theta A / Real.log A ≤ (A + 4243) / Real.log A :=
        div_le_div_of_nonneg_right hThetaA hl.le
      _ = A / Real.log A + 4243 / Real.log A := by ring
  have baseA_eq : base A = A / Real.log A - (5 / 2 : ℝ) * A / (Real.log A) ^ 4 := by
    dsimp only [base]
    field_simp [(positive A le_rfl).2.ne']
  change target A + 4243 / Real.log A + (5 / 2 : ℝ) * A / (Real.log A) ^ 4 ≤ _ at hAnchor
  have anchorBridge : target A - base A ≤ (∫ t in 2..A, weight t) := by
    rw [baseA_eq]
    linarith only [hAnchor, piA, pointHi]
  change target x ≤ _
  linarith only [piX, split, integralBound, anchorBridge, pointLo]

theorem anchor_from_count (hcount : 1151350 ≤ Nat.primeCounting 18000000) :
    (18000000 : ℝ) / (Real.log 18000000 - 1 - 1 / Real.log 18000000) +
      4243 / Real.log 18000000 + (5 / 2 : ℝ) * 18000000 / (Real.log 18000000) ^ 4 ≤
      (Nat.primeCounting 18000000 : ℝ) := by
  let b : ℝ := 16.70585
  let L := Real.log (18000000 : ℝ)
  have hb : 0 < b := by norm_num [b]
  have hbl : b ≤ L := log_anchor_bounds.1
  have hden : 0 < b - 1 - 1 / b := by norm_num [b]
  have denComp : b - 1 - 1 / b ≤ L - 1 - 1 / L :=
    sub_le_sub (sub_le_sub_right hbl 1) (one_div_le_one_div_of_le hb hbl)
  have powComp : b ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hb.le hbl 4
  have ha := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 18000000) hden denComp
  have hm := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4243) hb hbl
  have he := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (5 / 2 : ℝ) * 18000000)
    (pow_pos hb 4) powComp
  have hv : (18000000 : ℝ) / (b - 1 - 1 / b) + 4243 / b + (5 / 2 : ℝ) * 18000000 / b ^ 4 ≤
      1151350 := by
    norm_num [b]
  have hc : (1151350 : ℝ) ≤ (Nat.primeCounting 18000000 : ℝ) := by exact_mod_cast hcount
  change (18000000 : ℝ) / (L - 1 - 1 / L) + 4243 / L + (5 / 2 : ℝ) * 18000000 / L ^ 4 ≤ _
  linarith only [ha, hm, he, hv, hc]

theorem finite_from_integer {p h : ℕ} (hpos : 0 < h) (cutoff : 2 ^ h ≤ p ^ 256)
    (certificate :
      let u := 693147 * h
      let v := 256000000
      p * u * v + p.primeCounting * (u * v + v ^ 2) ≤ p.primeCounting * u ^ 2) :
    (p : ℝ) ≤ (p.primeCounting : ℝ) * (Real.log p - 1 - 1 / Real.log p) := by
  let u := 693147 * h
  let v : ℕ := 256000000
  change p * u * v + p.primeCounting * (u * v + v ^ 2) ≤ p.primeCounting * u ^ 2 at certificate
  have hu : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide) hpos)
  have hv : (0 : ℝ) < (v : ℝ) := by norm_num [v]
  have cutoffReal : (2 : ℝ) ^ h ≤ (p : ℝ) ^ 256 := by exact_mod_cast cutoff
  have logs := Real.log_le_log (by positivity) cutoffReal
  simp only [Real.log_pow, Nat.cast_ofNat] at logs
  have coarse : (693147 / 1000000 : ℝ) ≤ Real.log 2 :=
    (by norm_num : (693147 / 1000000 : ℝ) < 0.6931471803).le.trans Real.log_two_gt_d9.le
  have ellLower : (u : ℝ) / (v : ℝ) ≤ Real.log p := by
    have hScaled := mul_le_mul_of_nonneg_left coarse (Nat.cast_nonneg h)
    dsimp only [u, v]
    push_cast
    linarith only [logs, hScaled]
  have ellPositive := div_pos hu hv
  have coeffLe : (u : ℝ) / (v : ℝ) - 1 - 1 / ((u : ℝ) / (v : ℝ)) ≤
      Real.log p - 1 - 1 / Real.log p :=
    sub_le_sub (sub_le_sub_right ellLower 1) (one_div_le_one_div_of_le ellPositive ellLower)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left coeffLe (Nat.cast_nonneg _))
  have certReal : (p : ℝ) * (u : ℝ) * (v : ℝ) +
      (p.primeCounting : ℝ) * ((u : ℝ) * (v : ℝ) + (v : ℝ) ^ 2) ≤
      (p.primeCounting : ℝ) * (u : ℝ) ^ 2 := by
    exact_mod_cast certificate
  apply (mul_le_mul_iff_left₀ (mul_pos hu hv)).mp
  have algebra :
      (p.primeCounting : ℝ) * ((u : ℝ) / (v : ℝ) - 1 - 1 / ((u : ℝ) / (v : ℝ))) *
          ((u : ℝ) * (v : ℝ)) =
        (p.primeCounting : ℝ) * ((u : ℝ) ^ 2 - ((u : ℝ) * (v : ℝ) + (v : ℝ) ^ 2)) := by
    field_simp [hu.ne', hv.ne']
    ring
  rw [algebra, mul_sub]
  linarith only [certReal]

end OMA.FiroozbakhtR2Helpers

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2

open Real OMA.FiroozbakhtR2Helpers

/-- Finite RH-verified Chebyshev psi bound on `100 ≤ t ≤ exp 40` (Buthe 2016, Theorem 2). -/
def H1 : Prop := ∀ t : ℝ, 100 ≤ t → t ≤ Real.exp 40 →
  |Chebyshev.psi t - t| ≤ Real.sqrt t

/-- One-sided asymptotic Chebyshev psi lower bound for `t ≥ exp 40` (Dusart 2018, Theorem 1.3). -/
def H2 : Prop := ∀ t : ℝ, Real.exp 40 ≤ t →
  t - (12 / 5 : ℝ) * t / (Real.log t) ^ 3 ≤ Chebyshev.psi t

/-- Integer prime-counting certificate for primes `1772201 ≤ p < 18000000`. -/
def H3 : Prop := ∀ p : ℕ, 1772201 ≤ p → p < 18000000 → p.Prime →
  ∃ h : ℕ, 0 < h ∧ 2 ^ h ≤ p ^ 256 ∧
    let u := 693147 * h
    let v := 256000000
    p * u * v + p.primeCounting * (u * v + v ^ 2) ≤ p.primeCounting * u ^ 2

/-- Single prime-counting lower bound at the anchor `18000000`. -/
def H4 : Prop := 1151350 ≤ Nat.primeCounting 18000000

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1.H1 := by
  intro h1 h2 h3 h4 p hmin hp
  by_cases hsmall : p < 18000000
  · obtain ⟨h, hpos, hpower, cert⟩ := h3 p hmin hsmall hp
    exact finite_from_integer hpos hpower cert
  · have hA : (2 : ℝ) ≤ 18000000 := by norm_num
    have hLogA : (12 : ℝ) ≤ Real.log 18000000 :=
      (by norm_num : (12 : ℝ) ≤ 16.70585).trans log_anchor_bounds.1
    have hLarge : (18000000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hsmall)
    have hTheta : ∀ t ≥ (18000000 : ℝ),
        t - (5 / 2 : ℝ) * t / (Real.log t) ^ 3 ≤ Chebyshev.theta t :=
      fun t ht => theta_lower_from_psi h1 h2 ht
    have hThetaA : Chebyshev.theta 18000000 ≤ 18000000 + 4243 := by
      have hle := Chebyshev.theta_le_psi 18000000
      have hpsi := h1 18000000 (by norm_num) anchor_le_exp40
      have hsq := sqrt_anchor_bounds.2
      linarith [(abs_le.mp hpsi).2]
    have hAnchor : (18000000 : ℝ) / (Real.log 18000000 - 1 - 1 / Real.log 18000000) +
        4243 / Real.log 18000000 + (5 / 2 : ℝ) * 18000000 / (Real.log 18000000) ^ 4 ≤
        (Nat.primeCounting ⌊(18000000 : ℝ)⌋₊ : ℝ) := by
      rw [show ⌊(18000000 : ℝ)⌋₊ = 18000000 by norm_num]
      exact anchor_from_count h4
    have count := counting_from_theta_one_sided hA hLogA hLarge hTheta hThetaA hAnchor
    rw [Nat.floor_natCast] at count
    have hLogP : (12 : ℝ) ≤ Real.log (p : ℝ) :=
      hLogA.trans (Real.log_le_log (by norm_num) hLarge)
    have invLe : 1 / Real.log (p : ℝ) ≤ (1 : ℝ) := by
      simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
        (by linarith : (1 : ℝ) ≤ Real.log (p : ℝ))
    exact (div_le_iff₀ (by linarith : 0 < Real.log (p : ℝ) - 1 - 1 / Real.log (p : ℝ))).mp count

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2
