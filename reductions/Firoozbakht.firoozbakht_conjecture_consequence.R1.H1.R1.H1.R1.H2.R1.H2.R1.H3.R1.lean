import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Transfer the smoothed explicit formula to the low zeros using bounds on the
Chebyshev function. Centering the average subtracts the averaged main term
exactly. The high-zero bound already proved in the parent controls the
difference between the full zero sum and the sum at the specified height.
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

open MeasureTheory Real

open private avg iterAvg avg_integrable iterAvg_monoOn exp_le_inv_one_sub from OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1_H2_R1
open private zeroTerm countFn mainCount errCount summable_low_zeroTerm high_zero_tail_bound from OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1_H2_R1

private theorem avg_affine {h : ℝ} (hh : 0 < h) (a b x : ℝ) :
    avg h (fun y => a * y + b) x = a * x * (Real.sinh h / h) + b := by
  have he : IntervalIntegrable Real.exp volume (-h) h :=
    Real.continuous_exp.intervalIntegrable _ _
  have he' := he.const_mul (a * x)
  unfold avg
  simp only [← mul_assoc a x]
  rw [intervalIntegral.integral_add he' intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_exp, intervalIntegral.integral_const,
    smul_eq_mul, Real.sinh_eq]
  field_simp
  ring

private theorem exp_window {h z u : ℝ} {k : ℕ} (hz : 0 ≤ z) (hu : u ∈ Set.Icc (-h) h) :
    Set.Icc (z * exp (-((k + 1 : ℕ) : ℝ) * h)) (z * exp ((k + 1 : ℕ) * h)) ⊇
      Set.Icc ((z * exp u) * exp (-(k : ℝ) * h)) ((z * exp u) * exp ((k : ℝ) * h)) := by
  intro y hy
  constructor
  · refine le_trans ?_ hy.1
    rw [mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by push_cast; linarith [hu.1])) hz
  · refine hy.2.trans ?_
    rw [mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by push_cast; linarith [hu.2])) hz

private theorem avg_error (k : ℕ) {h z C : ℝ} (hh : 0 < h) (hz : 0 ≤ z) {f : ℝ → ℝ}
    (mono : MonotoneOn f (Set.Ici 0))
    (bound : ∀ y ∈ Set.Icc (z * exp (-(k : ℝ) * h)) (z * exp ((k : ℝ) * h)),
      |f y - y| ≤ C) :
    |iterAvg k h f z - z * (sinh h / h) ^ k| ≤ C := by
  induction k generalizing z with
  | zero =>
    simpa [iterAvg] using bound z (by simp)
  | succ k ih =>
    let a := (sinh h / h) ^ k
    let g := iterAvg k h f
    have hInt := avg_integrable (h := h) hz (iterAvg_monoOn k hh mono)
    have hAffine (b : ℝ) : IntervalIntegrable
        (fun u => a * (z * exp u) + b) volume (-h) h :=
      (((continuous_const.mul (continuous_const.mul continuous_exp)).add
        continuous_const).intervalIntegrable _ _)
    have hPoint (u : ℝ) (hu : u ∈ Set.Icc (-h) h) :
        |g (z * exp u) - a * (z * exp u)| ≤ C := by
      have hb := ih (mul_nonneg hz (exp_pos u).le)
        (fun y hy => bound y (exp_window hz hu hy))
      simpa only [g, a, mul_comm (z * exp u)] using hb
    have ha : avg h (fun y => a * y + -C) z ≤ avg h g z := by
      unfold avg
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply intervalIntegral.integral_mono_on (by linarith) (hAffine _) hInt
      intro u hu
      linarith only [(abs_le.mp (hPoint u hu)).1]
    have hb : avg h g z ≤ avg h (fun y => a * y + C) z := by
      unfold avg
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply intervalIntegral.integral_mono_on (by linarith) hInt (hAffine _)
      intro u hu
      linarith only [(abs_le.mp (hPoint u hu)).2]
    rw [avg_affine hh] at ha hb
    rw [iterAvg, Function.iterate_succ_apply']
    change |avg h g z - z * (sinh h / h) ^ (k + 1)| ≤ C
    rw [pow_succ, ← mul_assoc, mul_comm z a]
    exact abs_le.mpr ⟨by linarith only [ha], by linarith only [hb]⟩

/-- Smoothed von Mangoldt explicit formula for the 16-fold logarithmic average of `Chebyshev.psi`. -/
def H1 : Prop :=
  ∀ z h : ℝ, 1000 ≤ z → 0 < h → h ≤ 1 / 100 →
    |((fun f x => (1 / (2 * h)) * ∫ u in (-h)..h, f (x * Real.exp u))^[16] Chebyshev.psi) z -
        z * (Real.sinh h / h) ^ 16 +
      ∑' ρ : ℂ, if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im then
        2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
          (((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16).re
      else 0| ≤ 3

/-- Rosser (1941, Theorem 19) / Backlund explicit zero-counting bound for `T ≥ 100`. -/
def H2 : Prop :=
  ∀ T : ℝ, 100 ≤ T →
    |(∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8)| <
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588

/-- The lower bound follows from Table 1 of Büthe, arXiv:1511.02032, and (6.2).
The same data give the upper bound outside the two rows with an upper error bound of 0.88. -/
def H3 : Prop :=
  ∀ x : ℝ, 1779800 ≤ x → x ≤ 3200080000000 →
    -(86 / 100 : ℝ) * Real.sqrt x ≤ Chebyshev.psi x - x ∧
    ((x ≤ 160000000000 ∨ 640000000000 ≤ x) →
      Chebyshev.psi x - x ≤ (86 / 100 : ℝ) * Real.sqrt x)

/-! For these rows the electronic appendix to Büthe’s thesis reports raw
error bounds 0.864114 and 0.864913 on overlapping intervals. The per-run
roundoff estimate in Appendix A.3 adds less than 0.00015 to either bound.
The upper bound is only needed at integer arguments. -/
def H4 : Prop :=
  ∀ n : ℕ, 160000000000 ≤ n → n ≤ 640000000000 →
    Chebyshev.psi (n : ℝ) - n ≤ (8728 / 10000 : ℝ) * Real.sqrt n

theorem psi_envelope (h3 : H3) (h4 : H4) {y : ℝ}
    (hylo : 1779800 ≤ y) (hyhi : y ≤ 3200080000000) :
    |Chebyshev.psi y - y| ≤ (8728 / 10000 : ℝ) * sqrt y := by
  obtain ⟨hlo, hhi⟩ := h3 y hylo hyhi
  have hroot := sqrt_nonneg y
  apply abs_le.mpr
  refine ⟨by linarith only [hlo, hroot], ?_⟩
  by_cases hout : y ≤ 160000000000 ∨ 640000000000 ≤ y
  · linarith only [hhi hout, hroot]
  push Not at hout
  have hyp : 0 ≤ y := by linarith
  have hfloor : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hyp
  have hnlo : 160000000000 ≤ ⌊y⌋₊ :=
    (Nat.le_floor_iff hyp).mpr (by exact hout.1.le)
  have hnhi : ⌊y⌋₊ ≤ 640000000000 := by
    exact_mod_cast (hfloor.trans hout.2.le)
  have hcert := h4 ⌊y⌋₊ hnlo hnhi
  have hroot_le := sqrt_le_sqrt hfloor
  rw [Chebyshev.psi_eq_psi_coe_floor y]
  linarith only [hfloor, hcert, hroot_le]

private theorem centered_error (h3 : H3) (h4 : H4) {z h : ℝ}
    (hzlo : 1779900 ≤ z) (hzhi : z ≤ 3200040000000)
    (hh : 0 < h) (hhhi : h ≤ 1 / (3999 * sqrt z)) :
    |iterAvg 16 h Chebyshev.psi z - z * (sinh h / h) ^ 16| + 3 +
      (1 / 10000 : ℝ) * sqrt z ≤ (873 / 1000 : ℝ) * sqrt z := by
  let s := sqrt z
  have hz0 : 0 ≤ z := by linarith
  have hs2 : s ^ 2 = z := sq_sqrt hz0
  have hs : 1334 ≤ s := le_sqrt_of_sq_le (by linarith)
  have hspos : 0 < s := by linarith
  have hhprod : h * (3999 * s) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hhhi
  have htiny : 16 * h ≤ 1 / 300000 := by
    have hprod := mul_le_mul_of_nonneg_left hs hh.le
    nlinarith only [hhprod, hprod]
  have hexp_hi : exp (16 * h) ≤ 100001 / 100000 := by
    calc
      exp (16 * h) ≤ 1 / (1 - 16 * h) :=
        exp_le_inv_one_sub (by linarith only [htiny])
      _ ≤ 1 / (1 - 1 / 300000) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [htiny])
      _ ≤ 100001 / 100000 := by norm_num
  have hexp_lo : (299999 / 300000 : ℝ) ≤ exp (-(16 : ℝ) * h) := by
    linarith only [add_one_le_exp (-(16 : ℝ) * h), htiny]
  have window_lo : 1779800 ≤ z * exp (-(16 : ℝ) * h) :=
    (show (1779800 : ℝ) ≤ 1779900 * (299999 / 300000) by norm_num).trans
      (mul_le_mul hzlo hexp_lo (by norm_num) hz0)
  have window_hi : z * exp (16 * h) ≤ z * (100001 / 100000) :=
    mul_le_mul_of_nonneg_left hexp_hi hz0
  have window_hi' : z * exp (16 * h) ≤ 3200080000000 := by
    linarith only [window_hi, hzhi]
  have root_bound {y : ℝ} (hy : y ≤ z * exp (16 * h)) :
      sqrt y ≤ (100001 / 100000) * s := by
    by_cases h0 : 0 ≤ y
    · apply sqrt_le_iff.mpr
      constructor
      · positivity
      · have hyz := hy.trans window_hi
        nlinarith only [hyz, hs2, hz0]
    · rw [sqrt_eq_zero_of_nonpos (le_of_not_ge h0)]
      positivity
  by_cases hzsmall : z ≤ 100000000000
  · have bound := avg_error 16 hh hz0 (Chebyshev.psi_mono.monotoneOn (Set.Ici 0))
      (C := (86 / 100 : ℝ) * ((100001 / 100000) * s)) (by
        intro y hy
        norm_num1 at hy
        have hyl := window_lo.trans hy.1
        have hyh := hy.2.trans window_hi'
        have hyout : y ≤ 160000000000 := by
          linarith only [hy.2, window_hi, hzsmall]
        obtain ⟨hl, hr⟩ := h3 y hyl hyh
        have hyroot := root_bound hy.2
        exact abs_le.mpr ⟨by linarith only [hl, hyroot],
          by linarith only [hr (Or.inl hyout), hyroot]⟩)
    change _ + 3 + (1 / 10000 : ℝ) * s ≤ (873 / 1000 : ℝ) * s
    linarith only [bound, hs]
  · have hslarge : 300000 ≤ s :=
      le_sqrt_of_sq_le (by linarith only [lt_of_not_ge hzsmall])
    have bound := avg_error 16 hh hz0 (Chebyshev.psi_mono.monotoneOn (Set.Ici 0))
      (C := (8728 / 10000 : ℝ) * ((100001 / 100000) * s)) (by
        intro y hy
        norm_num1 at hy
        exact (psi_envelope h3 h4 (window_lo.trans hy.1) (hy.2.trans window_hi')).trans
          (mul_le_mul_of_nonneg_left (root_bound hy.2) (by norm_num)))
    change _ + 3 + (1 / 10000 : ℝ) * s ≤ (873 / 1000 : ℝ) * s
    linarith only [bound, hslarge]

theorem main : H1 → H2 → H3 → H4 → OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 z h hzlo hzhi hhlo hhhi
  have hs : 1334 ≤ sqrt z := le_sqrt_of_sq_le (by linarith)
  have hh : 0 < h := (by positivity : 0 < 1 / (4001 * sqrt z)).trans_le hhlo
  have hhsmall : h ≤ 1 / 100 := by
    exact hhhi.trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have hformula := h1 z h (by linarith) hh hhsmall
  change |iterAvg 16 h Chebyshev.psi z - z * (sinh h / h) ^ 16 +
    (∑' ρ : ℂ, zeroTerm 16 h z ρ)| ≤ 3 at hformula
  have hros : ∀ T : ℝ, 100 ≤ T →
      |(∑' ρ : ℂ, countFn T ρ) - mainCount T| < errCount T := h2
  have hlow_sum := summable_low_zeroTerm hros h z
  obtain ⟨hhigh_sum, hhigh_bd⟩ := high_zero_tail_bound hros hzlo hzhi hhlo hhhi
  let low : ℂ → ℝ := fun ρ => if ρ.im ≤ (3 * 10 ^ 12 : ℝ) then zeroTerm 16 h z ρ else 0
  let high : ℂ → ℝ := fun ρ => if (3 * 10 ^ 12 : ℝ) < ρ.im then zeroTerm 16 h z ρ else 0
  have hsplit : (∑' ρ : ℂ, zeroTerm 16 h z ρ) =
      (∑' ρ : ℂ, low ρ) + (∑' ρ : ℂ, high ρ) := by
    rw [← Summable.tsum_add (f := low) (g := high) hlow_sum hhigh_sum]
    apply tsum_congr
    intro ρ
    by_cases hle : ρ.im ≤ (3 * 10 ^ 12 : ℝ)
    · simp [low, high, hle, not_lt.mpr hle]
    · simp [low, high, hle, lt_of_not_ge hle]
  rw [hsplit] at hformula
  have hbudget := centered_error h3 h4 hzlo hzhi hh hhhi
  change |∑' ρ : ℂ, low ρ| ≤ (873 / 1000 : ℝ) * sqrt z
  change |∑' ρ : ℂ, high ρ| ≤ (1 / 10000 : ℝ) * sqrt z at hhigh_bd
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [(abs_le.mp hformula).1, le_abs_self
      (iterAvg 16 h Chebyshev.psi z - z * (sinh h / h) ^ 16), (abs_le.mp hhigh_bd).2, hbudget]
  · linarith only [(abs_le.mp hformula).2, neg_abs_le
      (iterAvg 16 h Chebyshev.psi z - z * (sinh h / h) ^ 16), (abs_le.mp hhigh_bd).1, hbudget]

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
