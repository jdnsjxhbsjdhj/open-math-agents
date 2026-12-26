import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset MeasureTheory
open scoped Classical

noncomputable section

/-- Lower endpoint of the j-th prime interval in MRT Definition 2.1. -/
private def lower (h : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then Real.log h ^ (480 : ℕ)
  else Real.exp ((j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) *
    Real.log (Real.log h ^ (480 : ℕ)))

/-- Upper endpoint of the j-th prime interval in MRT Definition 2.1. -/
private def upper (h : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then h
  else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)

private def typical (X h : ℝ) (n : ℕ) : Prop :=
  X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧
    ∀ j : ℕ, 1 ≤ j → upper h j ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ lower h j ≤ p ∧ (p : ℝ) ≤ upper h j

private def kept (X h : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if typical X h n then f n else 0

private def weight (X h : ℝ) (n : ℕ) : ℝ :=
  if typical X h n then 1 else 0

private def window (x h : ℝ) : Finset ℕ := Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊

private def short (h : ℝ) (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  (1 / (h : ℂ)) * ∑ n ∈ window x h, f n

private def countAvg (h : ℝ) (w : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑ n ∈ window x h, w n) / h

private def density (X h : ℝ) : ℝ :=
  (∑ n ∈ window X X, weight X h n) / X

private def logRatio (h : ℝ) : ℝ := Real.log (Real.log h) / Real.log h

private def scaleErr (X : ℝ) : ℝ := 1 / Real.log X ^ (1 / 50 : ℝ)

private def distBound (X : ℝ) (f : ℕ → ℂ) (M : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
    (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)

private theorem integrable_window
    (X h : ℝ) (hX : 0 ≤ X) (F : ℕ × ℕ → ℝ) :
    IntervalIntegrable (fun x : ℝ => F (⌈x⌉₊, ⌊x + h⌋₊)) volume X (2 * X) := by
  have hXX : X ≤ 2 * X := by linarith
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hXX]
  let K : ℕ := ⌈2 * X⌉₊ + ⌊2 * X + h⌋₊ + 1
  let s : Finset (ℕ × ℕ) := (range K) ×ˢ (range K)
  refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne ?_ (M := ∑ a ∈ s, ‖F a‖) ?_
  · exact (Measurable.of_discrete.comp
      (Nat.measurable_ceil.prodMk (Nat.measurable_floor.comp (measurable_id.add_const h)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc X (2 * X)) measurableSet_Ioc] with x hx
    have hc : ⌈x⌉₊ ≤ ⌈2 * X⌉₊ := Nat.ceil_mono hx.2
    have hf : ⌊x + h⌋₊ ≤ ⌊2 * X + h⌋₊ := Nat.floor_mono (add_le_add_left hx.2 h)
    apply Finset.single_le_sum (fun a _ => norm_nonneg (F a))
    simp only [s, mem_product, mem_range]
    dsimp [K]
    omega

theorem rounding (x h : ℝ) (hx : 0 ≤ x) (hh : 10 ≤ h) :
    |countAvg h (fun _ => 1) x - 1| ≤ 1 / h := by
  have hp : 0 < h := by linarith
  have h1 := Nat.le_ceil x
  have h2 := Nat.ceil_lt_add_one hx
  have h3 := Nat.floor_le (show 0 ≤ x + h by linarith)
  have h4 := Nat.lt_floor_add_one (x + h)
  have hcf : ⌈x⌉₊ ≤ ⌊x + h⌋₊ := by
    exact_mod_cast (show (⌈x⌉₊ : ℝ) ≤ (⌊x + h⌋₊ : ℝ) by linarith)
  have hl : ⌈x⌉₊ ≤ ⌊x + h⌋₊ + 1 := by omega
  simp only [countAvg, window, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
    Nat.cast_sub hl, Nat.cast_add, Nat.cast_one]
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hp.le

private theorem norm_split (X h : ℝ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hh : 0 < h) (x : ℝ) :
    ‖short h f x‖ ≤ ‖short h (kept X h f) x‖ +
      (countAvg h (fun _ => 1) x - countAvg h (weight X h) x) := by
  let g : ℕ → ℂ := fun n => f n - kept X h f n
  have hsum : short h f x = short h (kept X h f) x + short h g x := by
    unfold short
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun n _ => by simp [g])
  have hg : ‖short h g x‖ ≤ countAvg h (fun _ => 1) x - countAvg h (weight X h) x := by
    rw [short, norm_mul]
    have hc : ‖1 / (h : ℂ)‖ = 1 / h := by simp [abs_of_pos hh]
    rw [hc]
    calc
      _ ≤ (1 / h) * ∑ n ∈ window x h, ‖g n‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / h) * ∑ n ∈ window x h, (1 - weight X h n) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro n _
        by_cases hn : typical X h n <;> simp [g, kept, weight, hn, hf n]
      _ = _ := by rw [Finset.sum_sub_distrib]; simp only [countAvg]; ring
  rw [hsum]
  exact (norm_add_le _ _).trans (add_le_add_right hg _)

private theorem window_energy (X h : ℝ) (hX : 0 < X) (hh : 10 ≤ h)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    (1 / X) * ∫ x in X..(2 * X), ‖short h f x‖ ^ 2 ≤
      4 * ((1 / X) * (∫ x in X..(2 * X), ‖short h (kept X h f) x‖ ^ 2) +
        (1 / X) * (∫ x in X..(2 * X), (countAvg h (weight X h) x - density X h) ^ 2) +
        (1 - density X h) ^ 2 + (1 / h) ^ 2) := by
  have hp : 0 < h := by linarith
  let u : ℝ → ℝ := fun x => ‖short h f x‖ ^ 2
  let v : ℝ → ℝ := fun x => ‖short h (kept X h f) x‖ ^ 2
  let w : ℝ → ℝ := fun x => (countAvg h (weight X h) x - density X h) ^ 2
  let c : ℝ := (1 - density X h) ^ 2 + (1 / h) ^ 2
  have hu : IntervalIntegrable u volume X (2 * X) :=
    integrable_window X h hX.le (fun a => ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc a.1 a.2, f n‖ ^ 2)
  have hv : IntervalIntegrable v volume X (2 * X) :=
    integrable_window X h hX.le
      (fun a => ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc a.1 a.2, kept X h f n‖ ^ 2)
  have hw : IntervalIntegrable w volume X (2 * X) :=
    integrable_window X h hX.le
      (fun a => ((∑ n ∈ Finset.Icc a.1 a.2, weight X h n) / h - density X h) ^ 2)
  have hc : IntervalIntegrable (fun _ : ℝ => c) volume X (2 * X) := intervalIntegrable_const
  have hpt (x : ℝ) (hx : x ∈ Set.Icc X (2 * X)) :
      u x ≤ 4 * (v x + w x + c) := by
    let a := ‖short h (kept X h f) x‖
    let b := |countAvg h (weight X h) x - density X h|
    let d := |1 - density X h|
    let e := 1 / h
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := abs_nonneg _
    have hd : 0 ≤ d := abs_nonneg _
    have he : 0 ≤ e := by dsimp [e]; positivity
    have hround := (abs_le.mp (rounding x h (hX.le.trans hx.1) hh)).2
    have hnorm := norm_split X h f hf hp x
    have hb' : -(countAvg h (weight X h) x - density X h) ≤ b := neg_le_abs _
    have hd' : 1 - density X h ≤ d := le_abs_self _
    have hlin : ‖short h f x‖ ≤ a + b + d + e := by
      dsimp only [a, e] at *
      linarith only [hnorm, hround, hb', hd']
    have hs := pow_le_pow_left₀ (norm_nonneg _) hlin 2
    have hquad : (a + b + d + e) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2) := by
      nlinarith only [sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (a - e),
        sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (d - e)]
    simpa [u, v, w, c, a, b, d, e, sq_abs, add_assoc] using hs.trans hquad
  have hint := intervalIntegral.integral_mono_on (show X ≤ 2 * X by linarith)
    hu (((hv.add hw).add hc).const_mul 4) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hv.add hw) hc,
    intervalIntegral.integral_add hv hw, intervalIntegral.integral_const] at hint
  have hscale := mul_le_mul_of_nonneg_left hint (show 0 ≤ 1 / X by positivity)
  rw [show 2 * X - X = X by ring, smul_eq_mul] at hscale
  have hone : (1 / X) * X = 1 := by field_simp
  change (1 / X) * (∫ x in X..(2 * X), u x) ≤
    4 * ((1 / X) * (∫ x in X..(2 * X), v x) + (1 / X) * (∫ x in X..(2 * X), w x) +
      (1 - density X h) ^ 2 + (1 / h) ^ 2)
  calc
    _ ≤ _ := hscale
    _ = _ := by
      dsimp only [c] at hone ⊢
      linear_combination (4 * ((1 - density X h) ^ 2 + (1 / h) ^ 2)) * hone

theorem log_log_ten_pos : 0 < Real.log (Real.log 10) := by
  apply Real.log_pos
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 10)).2
  exact Real.exp_one_lt_d9.trans (by norm_num)

theorem inv_le_logRatio (h : ℝ) (hh : 10 ≤ h) :
    1 / h ≤ logRatio h / Real.log (Real.log 10) := by
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 10) hh
  have ht : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog : 0 < Real.log h := ht.trans_le hl
  have hn := Real.log_le_log ht hl
  have hp : 0 < h := by linarith
  calc
    _ ≤ 1 / Real.log h :=
      div_le_div_of_nonneg_left zero_le_one hlog (Real.log_le_self hp.le)
    _ ≤ _ := by
      unfold logRatio
      rw [div_right_comm, one_div, div_eq_mul_inv, div_eq_mul_inv]
      exact le_mul_of_one_le_left (by positivity) ((one_le_div log_log_ten_pos).2 hn)

private theorem rounding_square_le (h : ℝ) (hh : 10 ≤ h) :
    (1 / h) ^ 2 ≤ (1 / (Real.log (Real.log 10)) ^ 2) * logRatio h ^ 2 := by
  calc
    _ ≤ (logRatio h / Real.log (Real.log 10)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_le_logRatio h hh) 2
    _ = _ := by ring

/-- The sifted estimate from MRT Theorem A.2 with eta equal to 1/12. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) →
    (∀ n : ℕ, ‖f n‖ ≤ 1) → ∀ M : ℝ, 1 ≤ M → distBound X f M →
    (1 / X) * ∫ x in X..(2 * X), ‖short h (kept X h f) x‖ ^ 2 ≤
      A * (Real.exp (-M) * M + logRatio h ^ 2 + scaleErr X)

/-- The mean-square short-interval count estimate for the sifted set. -/
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    (1 / X) * ∫ x in X..(2 * X),
      (countAvg h (weight X h) x - density X h) ^ 2 ≤
      B * (logRatio h ^ 2 + scaleErr X)

/-- The long-interval density estimate from MRT Lemma 2.2. -/
def H3 : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    |1 - density X h| ≤ D * logRatio h

theorem main : H1 → H2 → H3 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hmain hvar hdensity
  obtain ⟨A, hA, XA, hAest⟩ := hmain
  obtain ⟨B, hB, XB, hBest⟩ := hvar
  obtain ⟨D, hD, XD, hDest⟩ := hdensity
  let K := 1 / (Real.log (Real.log 10)) ^ 2
  refine ⟨4 * (A + B + D ^ 2 + K), by dsimp [K]; positivity,
    max 10 (max XA (max XB XD)), ?_⟩
  intro X h hX hh hhX f hf1 hmul hf M hM hd
  have hX10 : 10 ≤ X := (le_max_left _ _).trans hX
  have hXp : 0 < X := by linarith
  have hXr : max XA (max XB XD) ≤ X := (le_max_right _ _).trans hX
  have hXA : XA ≤ X := (le_max_left _ _).trans hXr
  have hXBD : max XB XD ≤ X := (le_max_right _ _).trans hXr
  have hXB : XB ≤ X := (le_max_left _ _).trans hXBD
  have hXD : XD ≤ X := (le_max_right _ _).trans hXBD
  have ha := hAest X h hXA hh hhX f hf1 hmul hf M hM hd
  have hb := hBest X h hXB hh hhX
  have hd' := hDest X h hXD hh hhX
  have hdsq : (1 - density X h) ^ 2 ≤ D ^ 2 * logRatio h ^ 2 := by
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hd' 2
  have hk := rounding_square_le h hh
  have hE := window_energy X h hXp hh f hf
  have hdist0 : 0 ≤ Real.exp (-M) * M := by positivity
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hscale0 : 0 ≤ scaleErr X := by unfold scaleErr; positivity
  let E := Real.exp (-M) * M + logRatio h ^ 2 + scaleErr X
  have hBE : B * (logRatio h ^ 2 + scaleErr X) ≤ B * E := by
    apply mul_le_mul_of_nonneg_left _ hB.le
    dsimp [E]
    linarith only [hdist0]
  have hRE : logRatio h ^ 2 ≤ E := by dsimp [E]; linarith only [hdist0, hscale0]
  have hDE := mul_le_mul_of_nonneg_left hRE (sq_nonneg D)
  have hKE := mul_le_mul_of_nonneg_left hRE (show 0 ≤ K by dsimp [K]; positivity)
  change (1 / X) * (∫ x in X..(2 * X), ‖short h f x‖ ^ 2) ≤
    4 * (A + B + D ^ 2 + K) *
      (Real.exp (-M) * M + Real.log (Real.log h) ^ 2 / Real.log h ^ 2 + scaleErr X)
  rw [← div_pow]
  change _ ≤ 4 * (A + B + D ^ 2 + K) * E
  change (1 / h) ^ 2 ≤ K * logRatio h ^ 2 at hk
  change _ ≤ A * E at ha
  calc
    _ ≤ 4 * (A * E + B * E + D ^ 2 * E + K * E) := hE.trans (by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add ha (hb.trans hBE)) (hdsq.trans hDE))
          (hk.trans hKE)) (by norm_num))
    _ = _ := by ring

end
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
