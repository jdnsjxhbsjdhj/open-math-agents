import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H3

open OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1
open MeasureTheory Set Filter Complex
open scoped Topology Interval ArithmeticFunction

noncomputable section

def kernel (x : ℝ) : ℝ :=
  let r := Int.fract x
  r * (1 - r) * (2 * r - 1) / 12

def remainderIntegrand (b x : ℝ) : ℝ :=
  let y := x + 1 / 4
  kernel x * (2 * b * (b ^ 2 - 3 * y ^ 2) / (y ^ 2 + b ^ 2) ^ 3)

def gammaError (t : ℝ) : ℝ :=
  let b := t / 2
  let a : ℝ := 1 / 4
  b / 2 * Real.log (1 + (a / b) ^ 2) + Real.arctan (a / b) / 4
    - b / (12 * (a ^ 2 + b ^ 2)) + ∫ x in Ioi (0 : ℝ), remainderIntegrand b x

private lemma measurable_kernel : Measurable kernel := by
  have h : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  unfold kernel
  fun_prop

private lemma measurable_remainder :
    Measurable (fun p : ℝ × ℝ => remainderIntegrand p.1 p.2) := by
  have h := measurable_kernel
  unfold remainderIntegrand
  fun_prop

private lemma kernel_le_one (x : ℝ) : |kernel x| ≤ 1 := by
  let r := Int.fract x
  have h0 : 0 ≤ r := Int.fract_nonneg x
  have h1 : r ≤ 1 := (Int.fract_lt_one x).le
  have h2 : |2 * r - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  change |r * (1 - r) * (2 * r - 1) / 12| ≤ 1
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
  apply (div_le_iff₀ (by norm_num)).mpr
  calc
    r * (1 - r) * |2 * r - 1| ≤ 1 * 1 * 1 := by
      gcongr
      linarith
    _ ≤ 1 * 12 := by norm_num

private lemma remainder_bound (b : ℝ) (hb : 0 < b) (x : ℝ) :
    |remainderIntegrand b x| ≤ 6 * b / ((x + 1 / 4) ^ 2 + b ^ 2) ^ 2 := by
  let y := x + 1 / 4
  let q := y ^ 2 + b ^ 2
  have hq : 0 < q := by dsimp [q]; positivity
  have h : |b ^ 2 - 3 * y ^ 2| ≤ 3 * q := abs_le.mpr
    ⟨by dsimp [q]; nlinarith [sq_nonneg b], by dsimp [q]; nlinarith [sq_nonneg y, sq_nonneg b]⟩
  change |kernel x * (2 * b * (b ^ 2 - 3 * y ^ 2) / q ^ 3)| ≤ 6 * b / q ^ 2
  rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * b),
    abs_of_nonneg (by positivity : 0 ≤ q ^ 3)]
  calc
    |kernel x| * (2 * b * |b ^ 2 - 3 * y ^ 2| / q ^ 3)
        ≤ 1 * (2 * b * (3 * q) / q ^ 3) := by gcongr; exact kernel_le_one x
    _ = 6 * b / q ^ 2 := by
      field_simp
      norm_num

private lemma remainder_integral_bound (b : ℝ) (hb : 0 < b) :
    |∫ x in Ioi (0 : ℝ), remainderIntegrand b x| ≤ 8 / b ^ 2 := by
  let f := remainderIntegrand b
  let g (x : ℝ) := 6 * b * x ^ (-(4 : ℝ))
  have hm : Measurable f := measurable_remainder.comp
    (measurable_const.prodMk measurable_id)
  have habs {s : Set ℝ} (hs : MeasurableSet s) {g : ℝ → ℝ}
      (hg : IntegrableOn g s)
      (hle : ∀ x ∈ s, |f x| ≤ g x) :
      IntegrableOn f s ∧ |∫ x in s, f x| ≤ ∫ x in s, g x := by
    have hae := (ae_restrict_mem (μ := volume) hs).mono hle
    have hf : IntegrableOn f s := hg.mono' hm.aestronglyMeasurable (by simpa using hae)
    exact ⟨hf, (abs_integral_le_integral_abs).trans (integral_mono_ae hf.abs hg hae)⟩
  have hleft := habs (s := Ioc 0 b) measurableSet_Ioc
    (g := fun _ => 6 / b ^ 3) (integrableOn_const (by simp)) (fun x _ => by
      refine (remainder_bound b hb x).trans ?_
      calc
        _ ≤ 6 * b / (b ^ 2) ^ 2 := by
          gcongr
          linarith [sq_nonneg (x + 1 / 4)]
        _ = _ := by field_simp)
  have hright := habs (s := Ioi b) measurableSet_Ioi (g := g)
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(4 : ℝ) < -1) hb).const_mul (6 * b))
    (fun x hx => by
      have hx' : 0 < x := hb.trans hx
      refine (remainder_bound b hb x).trans ?_
      calc
        _ ≤ 6 * b / (x ^ 2) ^ 2 := by
          gcongr
          nlinarith [sq_nonneg b]
        _ = g x := by
          dsimp [g]
          rw [Real.rpow_neg hx'.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring)
  have hu : Ioc (0 : ℝ) b ∪ Ioi b = Ioi 0 := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    grind
  have hd : Disjoint (Ioc (0 : ℝ) b) (Ioi b) := by
    rw [Set.disjoint_left]
    exact fun x hx hxb => (not_lt_of_ge hx.2) hxb
  have hsplit : (∫ x in Ioi (0 : ℝ), f x) =
      (∫ x in Ioc 0 b, f x) + ∫ x in Ioi b, f x := by
    rw [← hu, setIntegral_union hd measurableSet_Ioi hleft.1 hright.1]
  have hl : (∫ _x in Ioc 0 b, (6 / b ^ 3 : ℝ)) = 6 / b ^ 2 := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    simp only [sub_zero, smul_eq_mul]
    field_simp
  have hr : (∫ x in Ioi b, g x) = 2 / b ^ 2 := by
    unfold g
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hb]
    norm_num [Real.rpow_neg hb.le, Real.rpow_natCast]
    field_simp <;> norm_num
  change |∫ x in Ioi (0 : ℝ), f x| ≤ 8 / b ^ 2
  rw [hsplit]
  calc
    _ ≤ |∫ x in Ioc 0 b, f x| + |∫ x in Ioi b, f x| := abs_add_le _ _
    _ ≤ 6 / b ^ 2 + 2 / b ^ 2 := add_le_add (hleft.2.trans_eq hl) (hright.2.trans_eq hr)
    _ = _ := by ring

private lemma arctan_bounds (x : ℝ) (hx : 0 ≤ x) :
    x / (1 + x ^ 2) ≤ Real.arctan x ∧ Real.arctan x ≤ x := by
  let f (u : ℝ) := (1 + u ^ 2)⁻¹
  have hcont : Continuous f := by
    dsimp [f]
    refine (continuous_const.add (continuous_id.pow 2)).inv₀ ?_
    intro y
    exact (show (0 : ℝ) < 1 + y ^ 2 by positivity).ne'
  have hf : IntervalIntegrable f volume 0 x := hcont.intervalIntegrable _ _
  have hEq : (∫ u in (0 : ℝ)..x, f u) = Real.arctan x := by
    exact (integral_inv_one_add_sq (a := 0) (b := x)).trans (by simp)
  constructor
  · have h := intervalIntegral.integral_mono_on hx intervalIntegrable_const hf (fun u hu => by
      change (1 + x ^ 2)⁻¹ ≤ (1 + u ^ 2)⁻¹
      have hu0 : 0 ≤ u := hu.1
      have hu1 : u ≤ x := hu.2
      exact inv_anti₀ (by positivity) (by gcongr))
    rwa [hEq, intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← div_eq_mul_inv] at h
  · have h := intervalIntegral.integral_mono_on (g := fun _ => (1 : ℝ)) hx hf
      intervalIntegrable_const (fun u _ => inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg u)))
    simpa [hEq] using h

private lemma gamma_main_bound (b : ℝ) (hb : 500 ≤ b) :
    |b / 2 * Real.log (1 + ((1 / 4 : ℝ) / b) ^ 2) + Real.arctan (1 / 4 / b) / 4
      - b / (12 * ((1 / 4 : ℝ) ^ 2 + b ^ 2))| ≤ 1 / (32 * b) := by
  have hb0 : 0 < b := by linarith
  let x := (1 / 4 : ℝ) / b
  let q := 1 + x ^ 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have har := arctan_bounds x hx
  have hll : x ^ 2 / q ≤ Real.log q := by
    have h := Real.one_sub_inv_le_log_of_pos hq
    convert h using 1
    dsimp [q]
    field_simp
    ring
  have hlu : Real.log q ≤ x ^ 2 := by
    simpa [q] using Real.log_le_sub_one_of_pos hq
  have hcenter : b / (12 * ((1 / 4 : ℝ) ^ 2 + b ^ 2)) = 1 / (12 * b * q) := by
    dsimp [q, x]
    field_simp
    ring
  have hcenterlo : 1 / (16 * b) ≤ 1 / (12 * b * q) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    dsimp [q, x]
    field_simp
    nlinarith [sq_nonneg b]
  have hl : (3 / 32 : ℝ) / (b * q) ≤ b / 2 * Real.log q + Real.arctan x / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hll (by positivity : 0 ≤ b / 2)
    have h2 := div_le_div_of_nonneg_right har.1 (by norm_num : (0 : ℝ) ≤ 4)
    calc
      _ = b / 2 * (x ^ 2 / q) + (x / q) / 4 := by dsimp [x]; field_simp; ring
      _ ≤ _ := add_le_add h1 h2
  have hu : b / 2 * Real.log q + Real.arctan x / 4 ≤ (3 / 32 : ℝ) / b := by
    have h1 := mul_le_mul_of_nonneg_left hlu (by positivity : 0 ≤ b / 2)
    have h2 := div_le_div_of_nonneg_right har.2 (by norm_num : (0 : ℝ) ≤ 4)
    calc
      _ ≤ b / 2 * x ^ 2 + x / 4 := add_le_add h1 h2
      _ = _ := by dsimp [x]; field_simp; ring
  change |b / 2 * Real.log q + Real.arctan x / 4 -
    b / (12 * ((1 / 4 : ℝ) ^ 2 + b ^ 2))| ≤ _
  rw [hcenter, abs_of_nonneg]
  · linarith only [hcenterlo, hu,
      show (3 / 32 : ℝ) / b - 1 / (16 * b) = 1 / (32 * b) by ring]
  · have hh : 1 / (12 * b * q) ≤ (3 / 32 : ℝ) / (b * q) := by
      rw [show 12 * b * q = 12 * (b * q) by ring, div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [hh, hl]

private lemma gamma_bound (t : ℝ) (ht : 1000 ≤ t) :
    |gammaError t| ≤ 1 / (8 * t) := by
  let b := t / 2
  have hb : 500 ≤ b := by dsimp [b]; linarith
  have hb0 : 0 < b := by linarith
  have hsmall : 8 / b ^ 2 ≤ 1 / (32 * b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hb0.le (show 0 ≤ b - 500 by linarith)]
  unfold gammaError
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ 1 / (32 * b) + 8 / b ^ 2 :=
      add_le_add (gamma_main_bound b hb) (remainder_integral_bound b hb0)
    _ ≤ 1 / (32 * b) + 1 / (32 * b) := add_le_add_right hsmall _
    _ = _ := by dsimp [b]; ring

private lemma measurable_gammaError : Measurable gammaError := by
  have hi : Measurable (fun t : ℝ => ∫ x in Ioi (0 : ℝ), remainderIntegrand (t / 2) x) := by
    have hf : Measurable (fun p : ℝ × ℝ => remainderIntegrand (p.1 / 2) p.2) :=
      measurable_remainder.comp (show Measurable (fun p : ℝ × ℝ => (p.1 / 2, p.2)) by fun_prop)
    exact (hf.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
  have hmain : Measurable (fun t : ℝ =>
      let b := t / 2
      let a : ℝ := 1 / 4
      b / 2 * Real.log (1 + (a / b) ^ 2) + Real.arctan (a / b) / 4
        - b / (12 * (a ^ 2 + b ^ 2))) := by fun_prop
  exact hmain.add hi

end

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H3

open OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  exact ⟨measurable_gammaError, gamma_bound⟩
