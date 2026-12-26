import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3
import Mathlib

-- Credit: @bigdegenenergy
/-!
Reduction R1 of RiemannHypothesis.lagarias_criterion.R1.H1.R3.H4.

Reduces the prime-square loss lower bound for `74500 ≤ H` under `RiemannHypothesis` directly
to the two weighted Chebyshev theta tail estimates (`366 ≤ s` lower tail and `2 ≤ b` upper tail),
proving inside this file:
1. The explicit scalar lower bound `(113 / 50) * H^(-1/2) * (log H)⁻¹ ≤ L` for all `74500 ≤ H`;
2. The finite prime-sum split at `s = sqrt (2 * H)`;
3. The finite Abel-summation identity for `Chebyshev.theta` with kernel `1 / (t^2 * log t)`;
4. The convergent improper tail split on `Ioi s` vs `Ioi b`.

Portions adapted under Apache-2.0 from kimihiro64/Robin1984 (e3697139babfe0f6cc7a76a08bf41a92aa7a2978)
and existing formalizations in this repository.
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3_H4_R1

open Real Finset MeasureTheory Set

/-- Lower tail estimate for the second theta weight under RH for `366 ≤ s`. -/
def H1 : Prop :=
  RiemannHypothesis → ∀ s : ℝ, 366 ≤ s →
    2 * s ^ (-(1 : ℝ)) * (log s)⁻¹ - s ^ (-(1 : ℝ)) * ((log s) ^ 2)⁻¹ -
      (9 / 4 : ℝ) * s ^ (-(3 / 2 : ℝ)) * (log s)⁻¹ -
      log (2 * Real.pi) * s ^ (-(2 : ℝ)) * (log s)⁻¹ ≤
      (∫ t in Set.Ioi s, ((2 * log t + 1) / (t ^ 3 * (log t) ^ 2)) * Chebyshev.theta t)

/-- Upper tail estimate for the second theta weight under RH for `2 ≤ b`. -/
def H2 : Prop :=
  RiemannHypothesis → ∀ b : ℝ, 2 ≤ b →
    (∫ t in Set.Ioi b, ((2 * log t + 1) / (t ^ 3 * (log t) ^ 2)) * Chebyshev.theta t) ≤
      2 * b ^ (-(1 : ℝ)) * (log b)⁻¹ +
        (Real.eulerMascheroniConstant + 2 - log (4 * Real.pi)) *
          (b ^ ((1 / 2 : ℝ) - 2) * (log b)⁻¹ * (2 + (log b)⁻¹ + 4 / (3 * (log b) ^ 2)))

section ScalarBound

private lemma q1 : (69314 / 100000 : ℝ) ≤ Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h
  linarith

private lemma q2 : (253 / 100 : ℝ) ≤ Real.log (4 * Real.pi) := by
  have hSmall := Real.sum_range_le_log_div (x := (57 / 257 : ℝ)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at hSmall
  have hArg : (8 : ℝ) * (157 / 100) ≤ 4 * Real.pi := by linarith [Real.pi_gt_d2]
  have hLog := Real.log_le_log (by norm_num : (0 : ℝ) < 8 * (157 / 100)) hArg
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (by norm_num : (157 / 100 : ℝ) ≠ 0)] at hLog
  have hEight : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  rw [hEight] at hLog
  linarith [q1]

set_option maxRecDepth 2048 in
private lemma q3 : (harmonic 256 : ℝ) ≤ (15311 / 2500 : ℝ) := by
  have hRat : harmonic 256 ≤ (15311 / 2500 : ℚ) := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hCast : (harmonic 256 : ℝ) ≤ ((15311 / 2500 : ℚ) : ℝ) := Rat.cast_mono hRat
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hCast
  exact hCast

private lemma q4 :
    Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi) ≤ (1 / 20 : ℝ) := by
  have hGamma := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  change Real.eulerMascheroniConstant < (harmonic 256 : ℝ) - Real.log (256 : ℝ) at hGamma
  have hLog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  rw [hLog256] at hGamma
  linarith [q3, q1, q2]

private lemma q5 : Real.log 2 ≤ (69315 / 100000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith

private lemma robin_log_ten_bounds :
    (23 / 10 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ (288 / 125 : ℝ) := by
  have hLow := Real.sum_range_le_log_div (x := (1 / 9 : ℝ)) (by norm_num) (by norm_num) 2
  have hHigh := Real.log_div_le_sum_range_add (x := (1 / 9 : ℝ)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at hLow hHigh
  have hTen : Real.log (10 : ℝ) = 3 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (10 : ℝ) = 2 ^ 3 * (5 / 4) by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ^ 3 ≠ 0) (by norm_num : (5 / 4 : ℝ) ≠ 0), Real.log_pow]
    norm_num
  constructor <;> linarith [q1, q5]

private lemma robin_log_149_div_20_bounds :
    (2 : ℝ) ≤ Real.log (149 / 20 : ℝ) ∧ Real.log (149 / 20 : ℝ) ≤ (201 / 100 : ℝ) := by
  have hLow := Real.sum_range_le_log_div (x := (129 / 169 : ℝ)) (by norm_num) (by norm_num) 15
  have hHigh := Real.log_div_le_sum_range_add (x := (129 / 169 : ℝ)) (by norm_num) (by norm_num) 15
  norm_num [Finset.sum_range_succ] at hLow hHigh
  constructor <;> linarith

private lemma robin_log_74500_bounds :
    (56 / 5 : ℝ) ≤ Real.log 74500 ∧ Real.log 74500 ≤ (1123 / 100 : ℝ) := by
  have hEq : Real.log (74500 : ℝ) = 4 * Real.log 10 + Real.log (149 / 20 : ℝ) := by
    rw [show (74500 : ℝ) = 10 ^ 4 * (149 / 20) by norm_num,
      Real.log_mul (by norm_num : (10 : ℝ) ^ 4 ≠ 0) (by norm_num : (149 / 20 : ℝ) ≠ 0), Real.log_pow]
    norm_num
  rw [hEq]
  constructor
  · linarith [robin_log_ten_bounds.1, robin_log_149_div_20_bounds.1]
  · linarith [robin_log_ten_bounds.2, robin_log_149_div_20_bounds.2]

private lemma q6 : Real.log (2 * Real.pi) ≤ (46 / 25 : ℝ) := by
  have hSeries := Real.log_div_le_sum_range_add (x := (1651 / 2276 : ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hSeries
  have hArg : 2 * Real.pi ≤ (3927 / 625 : ℝ) := by linarith [Real.pi_lt_d4]
  have hLog := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hArg
  linarith

private lemma q7 {x b : ℝ} {a d : ℕ} (hx : 0 < x) (hb : 0 ≤ b) (hd : 0 < d)
    (h : 1 ≤ b ^ d * x ^ a) : x ^ (-((a : ℝ) / (d : ℝ))) ≤ b := by
  have hdPos : (0 : ℝ) < d := by exact_mod_cast hd
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx.le _) hb hdPos).mp
  rw [← Real.rpow_mul hx.le]
  have hExp : (-((a : ℝ) / (d : ℝ))) * (d : ℝ) = -(a : ℝ) := by field_simp
  rw [hExp, Real.rpow_neg hx.le, Real.rpow_natCast, Real.rpow_natCast]
  have hPos := pow_pos hx a
  have hCancel : (x ^ a)⁻¹ * x ^ a = 1 := by field_simp
  nlinarith

private lemma q8 {b x r : ℝ} (hb : 1 < b) (hbx : b ≤ x) (hr : 0 < r)
    (hStart : 1 ≤ r * Real.log b) :
    Real.log x * x ^ (-r) ≤ Real.log b * b ^ (-r) := by
  have hbPos : 0 < b := by linarith
  have hxPos : 0 < x := by linarith
  let t : ℝ := (x / b) ^ r
  have ht : 1 ≤ t := Real.one_le_rpow ((one_le_div hbPos).mpr hbx) hr.le
  have htPos : 0 < t := by linarith
  have hLogT : Real.log t = r * (Real.log x - Real.log b) := by
    dsimp [t]
    rw [Real.log_rpow (div_pos hxPos hbPos), Real.log_div hxPos.ne' hbPos.ne']
  have hLog := Real.log_le_sub_one_of_pos htPos
  have hFirst : Real.log x ≤ Real.log b * t := by nlinarith
  have hEq : t * x ^ (-r) = b ^ (-r) := by
    dsimp [t]
    rw [Real.div_rpow hxPos.le hbPos.le, Real.rpow_neg hxPos.le, Real.rpow_neg hbPos.le]
    have hXPow : x ^ r ≠ 0 := (Real.rpow_pos_of_pos hxPos r).ne'
    field_simp
  have h := mul_le_mul_of_nonneg_right hFirst (Real.rpow_nonneg hxPos.le (-r))
  calc _ ≤ (Real.log b * t) * x ^ (-r) := h
    _ = _ := by rw [mul_assoc, hEq]

private lemma q10 {H : ℝ} (hH : 74500 ≤ H) :
    (56 / 5 : ℝ) ≤ Real.log H ∧
      H ^ (-(1 / 4 : ℝ)) ≤ (61 / 1000 : ℝ) ∧
      H ^ (-(1 / 2 : ℝ)) ≤ (1 / 272 : ℝ) := by
  have hHPos : 0 < H := by linarith
  have hLog := Real.log_le_log (by norm_num : (0 : ℝ) < 74500) hH
  have hQuarter := q7 (a := 1) (d := 4) (b := (61 / 1000 : ℝ))
    hHPos (by norm_num) (by omega) (by norm_num; linarith)
  have hHalf := q7 (a := 1) (d := 2) (b := (1 / 272 : ℝ))
    hHPos (by norm_num) (by omega) (by norm_num; linarith)
  norm_num at hQuarter hHalf
  exact ⟨robin_log_74500_bounds.1.trans hLog, hQuarter, hHalf⟩

private lemma q11 : (7071 / 5000 : ℝ) ≤ Real.sqrt 2 := by
  have hSquare := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hNonneg := Real.sqrt_nonneg (2 : ℝ)
  nlinarith

private lemma q12 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (119 / 100 : ℝ) := by
  apply (Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 4)).mp
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [Real.rpow_natCast]

private noncomputable def q13 (n : ℕ) (x : ℝ) : ℝ :=
  (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
    (x ^ ((1 / 2 : ℝ) - (n : ℝ)) * (Real.log x)⁻¹ *
      ((n : ℝ) + (Real.log x)⁻¹ +
        4 * (((2 * n - 1 : ℕ) : ℝ) * (Real.log x) ^ 2)⁻¹))

private lemma q14 {H : ℝ} (hH : 74500 ≤ H) :
    (16 / 17 : ℝ) ≤ Real.log H / (Real.log H + Real.log 2) ∧
      Real.log H / (Real.log H + Real.log 2) ≤ 1 ∧
      (Real.log H + Real.log 2)⁻¹ ≤ (17 / 202 : ℝ) ∧
      Real.log H / (Real.log H - Real.log 2) ≤ (107 / 100 : ℝ) := by
  have hL := (q10 hH).1
  have hTwoLower : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [q1]
  have hTwoUpper : Real.log 2 ≤ (7 / 10 : ℝ) := by linarith [q5]
  have hPlus : 0 < Real.log H + Real.log 2 := by linarith
  have hMinus : 0 < Real.log H - Real.log 2 := by linarith
  have hUeq : (Real.log H / (Real.log H + Real.log 2)) * (Real.log H + Real.log 2) = Real.log H := by field_simp
  have hWeq : (Real.log H / (Real.log H - Real.log 2)) * (Real.log H - Real.log 2) = Real.log H := by field_simp
  have hUlo : (16 / 17 : ℝ) ≤ Real.log H / (Real.log H + Real.log 2) := by nlinarith
  have hUhi : Real.log H / (Real.log H + Real.log 2) ≤ 1 := (div_le_one hPlus).mpr (by linarith)
  have hV := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 202 / 17)
    (show (202 / 17 : ℝ) ≤ Real.log H + Real.log 2 by linarith)
  norm_num only [one_div, inv_div, inv_inv] at hV
  have hW : Real.log H / (Real.log H - Real.log 2) ≤ (107 / 100 : ℝ) := by nlinarith
  exact ⟨hUlo, hUhi, hV, hW⟩

private lemma q15 {H : ℝ} (hH : 74500 ≤ H) :
    H ^ (-(1 / 4 : ℝ)) * (Real.log H / (Real.log H + Real.log 2)) ≤ (573 / 10000 : ℝ) ∧
      H ^ (-(1 / 2 : ℝ)) * (Real.log H / (Real.log H + Real.log 2)) ≤ (7 / 2000 : ℝ) ∧
      H ^ (-(1 / 2 : ℝ)) * (Real.log H / (Real.log H - Real.log 2)) ≤ (197 / 50000 : ℝ) := by
  have hHPos : 0 < H := by linarith
  have hRatios := q14 hH
  have hQuarterAtCutoff : (74500 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (303 / 5000 : ℝ) := by
    have h := q7 (x := (74500 : ℝ)) (a := 1) (d := 4) (b := (303 / 5000 : ℝ))
      (by norm_num) (by norm_num) (by omega) (by norm_num)
    norm_num at h
    exact h
  have hQuarterMono := q8 (b := (74500 : ℝ)) (by norm_num) hH (r := (1 / 4 : ℝ)) (by norm_num)
    (by nlinarith [robin_log_74500_bounds.1])
  have hQuarterNumerator : Real.log H * H ^ (-(1 / 4 : ℝ)) ≤ (1123 / 100 : ℝ) * (303 / 5000 : ℝ) := by
    have hAtCutoff : Real.log (74500 : ℝ) * (74500 : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        (1123 / 100 : ℝ) * (303 / 5000 : ℝ) :=
      mul_le_mul robin_log_74500_bounds.2 hQuarterAtCutoff
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 74500) _) (by norm_num : (0 : ℝ) ≤ 1123 / 100)
    exact hQuarterMono.trans hAtCutoff
  have hHalfMono := q8 (b := (74500 : ℝ)) (by norm_num) hH (r := (1 / 2 : ℝ)) (by norm_num)
    (by nlinarith [robin_log_74500_bounds.1])
  have hHalfNumerator : Real.log H * H ^ (-(1 / 2 : ℝ)) ≤ (1123 / 100 : ℝ) * (1 / 272 : ℝ) := by
    have hAtCutoff : Real.log (74500 : ℝ) * (74500 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (1123 / 100 : ℝ) * (1 / 272 : ℝ) :=
      mul_le_mul robin_log_74500_bounds.2 ((q10 (show (74500 : ℝ) ≤ 74500 by norm_num)).2.2)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 74500) _) (by norm_num : (0 : ℝ) ≤ 1123 / 100)
    exact hHalfMono.trans hAtCutoff
  have hPlus : 0 < Real.log H + Real.log 2 := by nlinarith [(q10 hH).1, q1]
  have hMinus : 0 < Real.log H - Real.log 2 := by nlinarith [(q10 hH).1, q5]
  have hW : 0 ≤ Real.log H / (Real.log H - Real.log 2) :=
    div_nonneg (Real.log_nonneg (by linarith)) hMinus.le
  have hQuarterEq : H ^ (-(1 / 4 : ℝ)) * (Real.log H / (Real.log H + Real.log 2)) =
      (Real.log H * H ^ (-(1 / 4 : ℝ))) * (Real.log H + Real.log 2)⁻¹ := by field_simp
  have hHalfEq : H ^ (-(1 / 2 : ℝ)) * (Real.log H / (Real.log H + Real.log 2)) =
      (Real.log H * H ^ (-(1 / 2 : ℝ))) * (Real.log H + Real.log 2)⁻¹ := by field_simp
  have hQuarter : H ^ (-(1 / 4 : ℝ)) * (Real.log H / (Real.log H + Real.log 2)) ≤ (573 / 10000 : ℝ) := by
    rw [hQuarterEq]
    calc _ ≤ ((1123 / 100 : ℝ) * (303 / 5000 : ℝ)) * (17 / 202 : ℝ) :=
          mul_le_mul hQuarterNumerator hRatios.2.2.1 (inv_nonneg.mpr hPlus.le) (by positivity)
      _ ≤ _ := by norm_num
  have hHalf : H ^ (-(1 / 2 : ℝ)) * (Real.log H / (Real.log H + Real.log 2)) ≤ (7 / 2000 : ℝ) := by
    rw [hHalfEq]
    calc _ ≤ ((1123 / 100 : ℝ) * (1 / 272 : ℝ)) * (17 / 202 : ℝ) :=
          mul_le_mul hHalfNumerator hRatios.2.2.1 (inv_nonneg.mpr hPlus.le) (by positivity)
      _ ≤ _ := by norm_num
  have hFar : H ^ (-(1 / 2 : ℝ)) * (Real.log H / (Real.log H - Real.log 2)) ≤ (197 / 50000 : ℝ) := by
    calc _ ≤ (1 / 272 : ℝ) * (107 / 100 : ℝ) :=
          mul_le_mul (q10 hH).2.2 hRatios.2.2.2 hW (by norm_num)
      _ ≤ _ := by norm_num
  exact ⟨hQuarter, hHalf, hFar⟩

private noncomputable def q16 (H : ℝ) : ℝ :=
  2 * Real.sqrt 2 * (Real.log H / (Real.log H + Real.log 2)) *
      (1 - (Real.log H + Real.log 2)⁻¹) -
    (9 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) * H ^ (-(1 / 4 : ℝ)) *
      (Real.log H / (Real.log H + Real.log 2)) -
    Real.log (2 * Real.pi) * H ^ (-(1 / 2 : ℝ)) *
      (Real.log H / (Real.log H + Real.log 2)) -
    4 * H ^ (-(1 / 2 : ℝ)) * (Real.log H / (Real.log H - Real.log 2)) -
    (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (2 * Real.sqrt 2) * H ^ (-(1 : ℝ)) *
      (Real.log H / (Real.log H - Real.log 2)) *
      (2 + (Real.log H - Real.log 2)⁻¹ + (4 / 3 : ℝ) * ((Real.log H - Real.log 2)⁻¹) ^ 2)

private lemma q17 {H : ℝ} (hH : 74500 ≤ H) : (113 / 50 : ℝ) ≤ q16 H := by
  have hHPos : 0 < H := by linarith
  have hData := q10 hH
  have hRatios := q14 hH
  have hProducts := q15 hH
  have hLogTwoPos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hLogHPos : 0 < Real.log H := by linarith [hData.1]
  have hU : 0 ≤ Real.log H / (Real.log H + Real.log 2) := by positivity
  have hW : 0 ≤ Real.log H / (Real.log H - Real.log 2) := by
    have hMinus : 0 < Real.log H - Real.log 2 := by linarith [hData.1, q5]
    positivity
  have hMain : 2 * (7071 / 5000 : ℝ) * (16 / 17 : ℝ) * (1 - (17 / 202 : ℝ)) ≤
      2 * Real.sqrt 2 * (Real.log H / (Real.log H + Real.log 2)) *
        (1 - (Real.log H + Real.log 2)⁻¹) := by
    have hOne := mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ 2)
    have hTwo := mul_le_mul hOne hRatios.1 (by norm_num : (0 : ℝ) ≤ 16 / 17)
      (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)
    exact mul_le_mul hTwo (sub_le_sub_left hRatios.2.2.1 1)
      (by norm_num : (0 : ℝ) ≤ 1 - 17 / 202) (by positivity)
  have hRoot : (9 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) * H ^ (-(1 / 4 : ℝ)) *
      (Real.log H / (Real.log H + Real.log 2)) ≤
        (9 / 4 : ℝ) * (119 / 100 : ℝ) * (573 / 10000 : ℝ) := by
    calc _ = (9 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
          (H ^ (-(1 / 4 : ℝ)) * (Real.log H / (Real.log H + Real.log 2))) := by ring
      _ ≤ _ := by
        have hCoeff : (9 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (9 / 4 : ℝ) * (119 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left q12 (by norm_num)
        exact mul_le_mul hCoeff hProducts.1 (mul_nonneg (Real.rpow_nonneg hHPos.le _) hU) (by positivity)
  have hPi : Real.log (2 * Real.pi) * H ^ (-(1 / 2 : ℝ)) *
      (Real.log H / (Real.log H + Real.log 2)) ≤ (46 / 25 : ℝ) * (7 / 2000 : ℝ) := by
    calc _ = Real.log (2 * Real.pi) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H / (Real.log H + Real.log 2))) := by ring
      _ ≤ _ := mul_le_mul q6 hProducts.2.1 (mul_nonneg (Real.rpow_nonneg hHPos.le _) hU) (by norm_num)
  have hFar : 4 * H ^ (-(1 / 2 : ℝ)) * (Real.log H / (Real.log H - Real.log 2)) ≤
      4 * (197 / 50000 : ℝ) := by nlinarith [hProducts.2.2]
  have hSqrtUpper : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    have hSquare := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hNonneg := Real.sqrt_nonneg (2 : ℝ)
    nlinarith
  have hInvH : H ^ (-(1 : ℝ)) ≤ (1 / 74500 : ℝ) := by
    rw [Real.rpow_neg_one]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 74500) hH
  have hQMinus : (Real.log H - Real.log 2)⁻¹ ≤ (2 / 21 : ℝ) := by
    have hDen : (21 / 2 : ℝ) ≤ Real.log H - Real.log 2 := by nlinarith [hData.1, q5]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 21 / 2) hDen
    norm_num only [one_div, inv_div, inv_inv] at h
    exact h
  have hQMinusNonneg : 0 ≤ (Real.log H - Real.log 2)⁻¹ := inv_nonneg.mpr (by nlinarith [hData.1, q5])
  have hQMinusSq : ((Real.log H - Real.log 2)⁻¹) ^ 2 ≤ (2 / 21 : ℝ) ^ 2 := by
    nlinarith [mul_self_le_mul_self hQMinusNonneg hQMinus]
  have hTailPoly : 2 + (Real.log H - Real.log 2)⁻¹ +
      (4 / 3 : ℝ) * ((Real.log H - Real.log 2)⁻¹) ^ 2 ≤ (211 / 100 : ℝ) := by nlinarith
  have hTailPolyNonneg : 0 ≤ 2 + (Real.log H - Real.log 2)⁻¹ +
      (4 / 3 : ℝ) * ((Real.log H - Real.log 2)⁻¹) ^ 2 := by positivity
  have hInvHNonneg : 0 ≤ H ^ (-(1 : ℝ)) := Real.rpow_nonneg hHPos.le (-(1 : ℝ))
  have hTail :
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        (2 * Real.sqrt 2) * H ^ (-(1 : ℝ)) * (Real.log H / (Real.log H - Real.log 2)) *
        (2 + (Real.log H - Real.log 2)⁻¹ + (4 / 3 : ℝ) * ((Real.log H - Real.log 2)⁻¹) ^ 2) ≤
          (1 / 10000 : ℝ) := by
    have hFirst := mul_le_mul_of_nonneg_right q4
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * Real.sqrt 2) hInvHNonneg) hW) hTailPolyNonneg)
    have hSqrtFactor : (1 / 20 : ℝ) * (2 * Real.sqrt 2) ≤ (1 / 20 : ℝ) * (2 * (3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSqrtUpper (by norm_num)) (by norm_num)
    have hWithH := mul_le_mul hSqrtFactor hInvH hInvHNonneg (by positivity)
    have hWithW := mul_le_mul hWithH hRatios.2.2.2 hW (by positivity)
    have hWithPoly := mul_le_mul hWithW hTailPoly hTailPolyNonneg (by positivity)
    calc _ ≤ (1 / 20 : ℝ) * (2 * Real.sqrt 2) * H ^ (-(1 : ℝ)) *
          (Real.log H / (Real.log H - Real.log 2)) *
          (2 + (Real.log H - Real.log 2)⁻¹ + (4 / 3 : ℝ) * ((Real.log H - Real.log 2)⁻¹) ^ 2) := by
            simpa only [mul_assoc] using hFirst
      _ ≤ (1 / 20 : ℝ) * (2 * (3 / 2 : ℝ)) * (1 / 74500 : ℝ) * (107 / 100 : ℝ) * (211 / 100 : ℝ) := hWithPoly
      _ ≤ _ := by norm_num
  unfold q16
  nlinarith

private lemma q18 {H : ℝ} (hH : 74500 ≤ H) :
    (let s := Real.sqrt (2 * H)
     let b := H / 2
     2 * s ^ (-(1 : ℝ)) * (Real.log s)⁻¹ -
       s ^ (-(1 : ℝ)) * ((Real.log s) ^ 2)⁻¹ -
       (9 / 4 : ℝ) * s ^ (-(3 / 2 : ℝ)) * (Real.log s)⁻¹ -
       Real.log (2 * Real.pi) * s ^ (-(2 : ℝ)) * (Real.log s)⁻¹ -
       2 * b ^ (-(1 : ℝ)) * (Real.log b)⁻¹ -
       q13 2 b) =
      (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) * q16 H := by
  have hHPos : 0 < H := by linarith
  have hLogHPos : 0 < Real.log H := Real.log_pos (by linarith)
  have hPlus : Real.log H + Real.log 2 ≠ 0 := by positivity
  have hMinus : Real.log H - Real.log 2 ≠ 0 := by
    have hL := (q10 hH).1
    have hU := q5
    linarith
  have hRootPow (r : ℝ) : (Real.sqrt (2 * H)) ^ r = (2 : ℝ) ^ (r / 2) * H ^ (r / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (show 0 ≤ 2 * H by linarith),
      show (1 / 2 : ℝ) * r = r / 2 by ring, Real.mul_rpow (by norm_num) hHPos.le]
  have hHalfTwo : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 / 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
    have hSq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hPos := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
    field_simp
    nlinarith
  have hQuarterTwo : (2 : ℝ) ^ (-(3 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 4 : ℝ) / 2 := by
    have h := Real.rpow_add (by norm_num : (0 : ℝ) < 2) (1 / 4 : ℝ) (-1 : ℝ)
    norm_num at h
    linarith
  have hThreeQuarter : H ^ (-(3 / 4 : ℝ)) = H ^ (-(1 / 2 : ℝ)) * H ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hHPos]; norm_num
  have hFull : H ^ (-(1 : ℝ)) = H ^ (-(1 / 2 : ℝ)) * H ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hHPos]; norm_num
  have hThreeFull : H ^ (-(3 / 2 : ℝ)) = H ^ (-(1 / 2 : ℝ)) * H ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hHPos]; norm_num
  have hOne : (Real.sqrt (2 * H)) ^ (-(1 : ℝ)) = (Real.sqrt 2 / 2) * H ^ (-(1 / 2 : ℝ)) := by
    have h := hRootPow (-1)
    rw [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num, hHalfTwo] at h
    exact h
  have hThree : (Real.sqrt (2 * H)) ^ (-(3 / 2 : ℝ)) =
      ((2 : ℝ) ^ (1 / 4 : ℝ) / 2) * (H ^ (-(1 / 2 : ℝ)) * H ^ (-(1 / 4 : ℝ))) := by
    have h := hRootPow (-(3 / 2 : ℝ))
    rw [show (-(3 / 2 : ℝ)) / 2 = -(3 / 4 : ℝ) by norm_num, hQuarterTwo, hThreeQuarter] at h
    exact h
  have hTwo : (Real.sqrt (2 * H)) ^ (-(2 : ℝ)) = (1 / 2 : ℝ) * H ^ (-(1 : ℝ)) := by
    have h := hRootPow (-2)
    norm_num at h
    norm_num
    exact h
  have hB : (H / 2) ^ (-(1 : ℝ)) = 2 * H ^ (-(1 : ℝ)) := by
    rw [Real.div_rpow hHPos.le (by norm_num)]; norm_num; ring
  have hTwoScaled : (Real.sqrt (2 * H)) ^ (-(2 : ℝ)) =
      (1 / 2 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * H ^ (-(1 / 2 : ℝ))) := by rw [hTwo, hFull]
  have hBScaled : (H / 2) ^ (-(1 : ℝ)) =
      2 * (H ^ (-(1 / 2 : ℝ)) * H ^ (-(1 / 2 : ℝ))) := by rw [hB, hFull]
  have hTwoThree : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = Real.sqrt 2 / 4 := by
    rw [show (-(3 / 2 : ℝ)) = -(1 / 2 : ℝ) + (-1 : ℝ) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), hHalfTwo]
    norm_num; ring
  have hBThree : (H / 2) ^ (-(3 / 2 : ℝ)) =
      (2 * Real.sqrt 2) * (H ^ (-(1 / 2 : ℝ)) * H ^ (-(1 : ℝ))) := by
    rw [Real.div_rpow hHPos.le (by norm_num), hTwoThree, hThreeFull]
    have hSq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hPos := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
    field_simp
    nlinarith
  have hLogS : Real.log (Real.sqrt (2 * H)) = (1 / 2 : ℝ) * (Real.log H + Real.log 2) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (show 0 < 2 * H by linarith),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hHPos.ne']
    ring
  have hLogB : Real.log (H / 2) = Real.log H - Real.log 2 := Real.log_div hHPos.ne' (by norm_num)
  have hScalar : q13 2 (H / 2) =
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        ((H / 2) ^ (-(3 / 2 : ℝ)) * (Real.log (H / 2))⁻¹ *
          (2 + (Real.log (H / 2))⁻¹ + 4 * (3 * (Real.log (H / 2)) ^ 2)⁻¹)) := by
    unfold q13; norm_num
  dsimp only
  rw [hScalar, hOne, hThree, hTwoScaled, hBScaled, hBThree, hLogS, hLogB]
  unfold q16
  field_simp [hLogHPos.ne', hPlus, hMinus]
  ring

private lemma scalar_lower {H : ℝ} (hH : 74500 ≤ H) :
    let s := Real.sqrt (2 * H)
    let b := H / 2
    let err := (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (b ^ ((1 / 2 : ℝ) - 2) * (Real.log b)⁻¹ *
        (2 + (Real.log b)⁻¹ + 4 / (3 * (Real.log b) ^ 2)))
    let L := 2 * s ^ (-(1 : ℝ)) * (Real.log s)⁻¹ -
      s ^ (-(1 : ℝ)) * ((Real.log s) ^ 2)⁻¹ -
      (9 / 4 : ℝ) * s ^ (-(3 / 2 : ℝ)) * (Real.log s)⁻¹ -
      Real.log (2 * Real.pi) * s ^ (-(2 : ℝ)) * (Real.log s)⁻¹ -
      2 * b ^ (-(1 : ℝ)) * (Real.log b)⁻¹ - err
    (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) ≤ L := by
  have hpos : 0 < H := by linarith
  have hlog : 0 < log H := log_pos (by linarith)
  have hscale : 0 ≤ H ^ (-(1 / 2 : ℝ)) * (log H)⁻¹ := by positivity
  have h := mul_le_mul_of_nonneg_right (q17 hH) hscale
  have norm := q18 hH
  dsimp only at norm
  rw [mul_comm (q16 H), ← norm] at h
  simpa only [q13, Nat.cast_ofNat, Nat.reduceMul, Nat.reduceSub, Nat.cast_one, div_eq_mul_inv] using h

end ScalarBound

section PrimeSplitAndAbel

private lemma prime_min_split {H s b : ℝ} (hH : 1 < H) (hs : 1 < s) (hsb : s ≤ b)
    (hD : H * log H ≤ s ^ 2 * log s) :
    Chebyshev.theta s / (s ^ 2 * Real.log s) +
      ∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ^ 2 ≤
      ∑ p ∈ Nat.primesLE ⌊b⌋₊, min (log p / (H * log H)) ((p : ℝ)⁻¹ ^ 2) := by
  have hS := Real.log_pos hs
  have key (p : ℕ) (hp : p.Prime) : log p / (s ^ 2 * log s) ≤ log p / (H * log H) ∧
      ((p : ℝ) ≤ s → log p / (s ^ 2 * log s) ≤ (p : ℝ)⁻¹ ^ 2) ∧
      (s ≤ p → (p : ℝ)⁻¹ ^ 2 ≤ log p / (s ^ 2 * log s)) := by
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hl := Real.log_pos h1
    refine ⟨div_le_div_of_nonneg_left hl.le (mul_pos (by linarith) (Real.log_pos hH)) hD,
      fun h => ?_, fun h => ?_⟩
    · rw [div_le_iff₀ (by positivity), inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul (pow_le_pow_left₀ (by linarith) h 2) (Real.log_le_log (by linarith) h)
        hl.le (by positivity)]
    · rw [le_div_iff₀ (by positivity), inv_pow, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul (pow_le_pow_left₀ (by linarith) h 2) (Real.log_le_log (by linarith) h)
        hS.le (by positivity)]
  rw [Chebyshev.theta_eq_sum_primesLE, sum_div,
    ← sum_sdiff (Nat.primesLE_mono (Nat.floor_mono hsb))]
  have hI : Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊s⌋₊ = (Finset.Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext p
    by_cases hp : p.Prime <;> simp [Nat.mem_primesLE, hp] <;> omega
  rw [hI]
  refine (add_le_add (sum_le_sum fun p hp => ?_) (sum_le_sum fun p hp => ?_)).trans (add_comm _ _).le
  · have hp' := Nat.prime_of_mem_primesLE hp
    exact le_min (key p hp').1
      ((key p hp').2.1 ((Nat.le_floor_iff (by linarith)).1 (Nat.le_of_mem_primesLE hp)))
  · obtain ⟨hp, hp'⟩ := mem_filter.1 hp
    exact le_min (((key p hp').2.2 ((Nat.floor_lt (by linarith)).1 (mem_Ioc.1 hp).1).le).trans
      (key p hp').1) le_rfl

private lemma abel_identity {s b : ℝ} (hs : 1 < s) (hsb : s ≤ b) :
    Chebyshev.theta s / (s ^ 2 * log s) +
      (∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ^ 2) =
    Chebyshev.theta b / (b ^ 2 * log b) +
      (∫ t in Set.Ioc s b, ((2 * log t + 1) / (t ^ 3 * (log t) ^ 2)) * Chebyshev.theta t) := by
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hderiv : ∀ t : ℝ, 1 < t →
      HasDerivAt (fun t : ℝ => (t ^ 2 * log t)⁻¹)
        (-((2 * log t + 1) / (t ^ 3 * (log t) ^ 2))) t := by
    intro t ht
    have ht0 : t ≠ 0 := by positivity
    have hl : log t ≠ 0 := (Real.log_pos ht).ne'
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 * log t) (2 * t * log t + t ^ 2 * t⁻¹) t :=
      ((hasDerivAt_pow 2 t).mul (Real.hasDerivAt_log ht0)).congr_deriv (by norm_num)
    have h2 := h1.inv (mul_ne_zero (pow_ne_zero 2 ht0) hl)
    refine h2.congr_deriv ?_
    field_simp
  have hdiff : ∀ t ∈ Set.Icc s b, DifferentiableAt ℝ (fun t : ℝ => (t ^ 2 * log t)⁻¹) t :=
    fun t ht => (hderiv t (lt_of_lt_of_le hs ht.1)).differentiableAt
  have hcont : ContinuousOn (fun t : ℝ => -((2 * log t + 1) / (t ^ 3 * (log t) ^ 2))) (Set.Icc s b) := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hs ht.1
    have ht0 : t ≠ 0 := by positivity
    have hl : log t ≠ 0 := (Real.log_pos ht1).ne'
    have : t ^ 3 * (log t) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 3 ht0) (pow_ne_zero 2 hl)
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hint : IntegrableOn (deriv fun t : ℝ => (t ^ 2 * log t)⁻¹) (Set.Icc s b) := by
    refine (hcont.integrableOn_Icc).congr_fun (fun t ht => ?_) measurableSet_Icc
    exact (hderiv t (lt_of_lt_of_le hs ht.1)).deriv.symm
  have key := sum_mul_eq_sub_sub_integral_mul
    (fun n : ℕ => if n.Prime then log (n : ℝ) else 0) hs0 hsb hdiff hint
  have hθ : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime then log (k : ℝ) else 0) = Chebyshev.theta t := by
    intro t
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  simp only [hθ] at key
  have hsum : ∑ k ∈ Finset.Ioc ⌊s⌋₊ ⌊b⌋₊, ((k : ℝ) ^ 2 * log (k : ℝ))⁻¹ * (if k.Prime then log (k : ℝ) else 0)
      = ∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · have hk1 : (1 : ℝ) < k := by exact_mod_cast hk.one_lt
      have hl : log (k : ℝ) ≠ 0 := (Real.log_pos hk1).ne'
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      field_simp
    · simp
  rw [hsum] at key
  have hI : ∫ t in Set.Ioc s b, deriv (fun t : ℝ => (t ^ 2 * log t)⁻¹) t * Chebyshev.theta t
      = -∫ t in Set.Ioc s b, ((2 * log t + 1) / (t ^ 3 * (log t) ^ 2)) * Chebyshev.theta t := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have := (hderiv t (lt_trans hs ht.1)).deriv
    simp only [this]
    ring
  rw [hI] at key
  rw [key]
  simp only [div_eq_mul_inv]
  ring

private lemma tail_split {s b : ℝ} (hs : 366 ≤ s) (hsb : s ≤ b) :
    (∫ t in Set.Ioi s, ((2 * log t + 1) / (t ^ 3 * (log t) ^ 2)) * Chebyshev.theta t) -
      (∫ t in Set.Ioi b, ((2 * log t + 1) / (t ^ 3 * (log t) ^ 2)) * Chebyshev.theta t) =
      (∫ t in Set.Ioc s b, ((2 * log t + 1) / (t ^ 3 * (log t) ^ 2)) * Chebyshev.theta t) := by
  let f (t : ℝ) := ((2 * log t + 1) / (t ^ 3 * (log t) ^ 2)) * Chebyshev.theta t
  have bound := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (c := s) (by linarith)
  have hf : IntegrableOn f (Set.Ioi s) := by
    apply (bound.const_mul (3 * log 4)).mono'
    · have htheta := Chebyshev.theta_mono.measurable
      have hm : Measurable f := by dsimp [f]; fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ts : s < t := ht
      have ht0 : 0 < t := by linarith
      have hl : 1 ≤ log t := by
        rw [Real.le_log_iff_exp_le ht0]
        linarith [Real.exp_one_lt_d9]
      have hθ := Chebyshev.theta_le_log4_mul_x ht0.le
      have hθ0 := Chebyshev.theta_nonneg t
      have hK : 0 ≤ (2 * log t + 1) / (t ^ 3 * (log t) ^ 2) := div_nonneg (by linarith) (by positivity)
      have hK' : (2 * log t + 1) / (t ^ 3 * (log t) ^ 2) ≤ 3 / t ^ 3 := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith [mul_nonneg (show 0 ≤ t ^ 3 by positivity)
          (show 0 ≤ 3 * (log t) ^ 2 - (2 * log t + 1) by nlinarith [sq_nonneg (log t - 1)])]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK hθ0)]
      calc _ ≤ (3 / t ^ 3) * (log 4 * t) := mul_le_mul hK' hθ hθ0 (by positivity)
           _ = (3 * log 4) * t ^ (-2 : ℝ) := by
             rw [show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by rw [Real.rpow_neg ht0.le]; norm_num]
             field_simp
  simpa only [intervalIntegral.integral_of_le hsb] using intervalIntegral.integral_Ioi_sub_Ioi hf hsb

end PrimeSplitAndAbel

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3.H4 := by
  intro lo hi rh H hH
  have hs := Real.sq_sqrt (show 0 ≤ 2 * H by linarith)
  have hnon := Real.sqrt_nonneg (2 * H)
  have lower : 366 ≤ Real.sqrt (2 * H) := by nlinarith
  have upper : Real.sqrt (2 * H) ≤ H / 2 := by
    nlinarith [mul_nonneg (show 0 ≤ H by linarith) (show 0 ≤ H - 8 by linarith)]
  have hlog : log (Real.sqrt (2 * H)) = (log 2 + log H) / 2 := by
    rw [Real.log_sqrt (by linarith), Real.log_mul (by norm_num) (by linarith)]
  have hden : H * log H ≤ Real.sqrt (2 * H) ^ 2 * log (Real.sqrt (2 * H)) := by
    rw [hs, hlog]
    nlinarith [mul_nonneg (show 0 ≤ H by linarith) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  have hThetaPos : 0 ≤ Chebyshev.theta (H / 2) / ((H / 2) ^ 2 * log (H / 2)) :=
    div_nonneg (Chebyshev.theta_nonneg _) (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith)))
  have hAnalytic :
      (let s := Real.sqrt (2 * H)
       let b := H / 2
       let err := (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
         (b ^ ((1 / 2 : ℝ) - 2) * (Real.log b)⁻¹ *
           (2 + (Real.log b)⁻¹ + 4 / (3 * (Real.log b) ^ 2)))
       2 * s ^ (-(1 : ℝ)) * (Real.log s)⁻¹ -
         s ^ (-(1 : ℝ)) * ((Real.log s) ^ 2)⁻¹ -
         (9 / 4 : ℝ) * s ^ (-(3 / 2 : ℝ)) * (Real.log s)⁻¹ -
         Real.log (2 * Real.pi) * s ^ (-(2 : ℝ)) * (Real.log s)⁻¹ -
         2 * b ^ (-(1 : ℝ)) * (Real.log b)⁻¹ - err) ≤
        Chebyshev.theta (Real.sqrt (2 * H)) / (Real.sqrt (2 * H) ^ 2 * Real.log (Real.sqrt (2 * H))) +
          ∑ p ∈ (Finset.Ioc ⌊Real.sqrt (2 * H)⌋₊ ⌊H / 2⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ^ 2 := by
    dsimp only
    rw [abel_identity (by linarith) upper, ← tail_split lower upper]
    linarith only [hThetaPos, lo rh _ lower, hi rh (H / 2) (by linarith)]
  exact (scalar_lower hH).trans (hAnalytic.trans (prime_min_split (by linarith) (by linarith) upper hden))

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3_H4_R1
