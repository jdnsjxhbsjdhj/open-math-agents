import OMAReductions.R_mo_496227_R1_H3_R1
import Mathlib

/-! Odd-kernel Taylor moments: a dominant central moment gives positivity on the strip. -/

-- Credit: @bigdegenenergy

open MeasureTheory Set Finset Polynomial MatrixGroups OMA.S_mo_496227
open scoped BigOperators

namespace OMA.R_mo_496227_R1_H3_R1_H3_R1

private theorem sterm_nonneg {u : ℝ} (hu : 0 ≤ u) (j : ℕ) :
    0 ≤ u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) := by
  positivity

private theorem sterm_le_cosh {u : ℝ} (hu : 0 ≤ u) (j : ℕ) :
    u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) ≤ Real.cosh u := by
  have h := Real.hasSum_sinh u
  have h1 : u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) ≤ Real.sinh u := by
    rw [← h.tsum_eq]
    simpa using h.summable.sum_le_tsum ({j} : Finset ℕ) (fun i _ ↦ sterm_nonneg hu i)
  exact h1.trans (Real.sinh_lt_cosh u).le

private theorem kernel_hasSum (x u : ℝ) :
    HasSum (fun j : ℕ ↦ x ^ (2 * j) * (u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)))
      (if x = 0 then u else Real.sinh (x * u) / x) := by
  by_cases hx : x = 0
  · subst hx
    rw [if_pos rfl]
    have hfun : (fun j : ℕ ↦ (0 : ℝ) ^ (2 * j) * (u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))) =
        fun j ↦ if j = 0 then u else 0 := by
      funext j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · simp [hj.ne', zero_pow (by omega : 2 * j ≠ 0)]
    rw [hfun]
    exact hasSum_ite_eq 0 u
  · rw [if_neg hx]
    have h := (Real.hasSum_sinh (x * u)).div_const x
    have hfun : (fun j : ℕ ↦ x ^ (2 * j) * (u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))) =
        fun j : ℕ ↦ (x * u) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) / x := by
      funext j
      have hf : ((2 * j + 1).factorial : ℝ) ≠ 0 := by positivity
      rw [mul_pow, pow_succ x (2 * j)]
      field_simp
    rw [hfun]
    exact h

private theorem remainder_bound {u x : ℝ} (hu : 0 ≤ u) (hx : x ∈ Icc (0 : ℝ) (1 / 2))
    (n : ℕ) :
    let r := (if x = 0 then u else Real.sinh (x * u) / x) -
      ∑ j ∈ range n, x ^ (2 * j) * (u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
    0 ≤ r ∧ r ≤ (1 / 4 : ℝ) ^ n * Real.cosh u := by
  intro r
  let term (j : ℕ) := x ^ (2 * j) * (u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
  let sterm (j : ℕ) := u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)
  have hx₀ : 0 ≤ x := hx.1
  have hx₁ : x ≤ 1 / 2 := hx.2
  have hs : HasSum term (if x = 0 then u else Real.sinh (x * u) / x) := kernel_hasSum x u
  have ht : HasSum sterm (Real.sinh u) := Real.hasSum_sinh u
  have hs' := hs.summable.sum_add_tsum_nat_add n
  have ht' := ht.summable.sum_add_tsum_nat_add n
  rw [hs.tsum_eq] at hs'
  rw [ht.tsum_eq] at ht'
  have hsTail : Summable (fun j : ℕ ↦ term (j + n)) :=
    (summable_nat_add_iff n).2 hs.summable
  have htTail : Summable (fun j : ℕ ↦ sterm (j + n)) :=
    (summable_nat_add_iff n).2 ht.summable
  have hcmp (j : ℕ) : term (j + n) ≤ (1 / 4 : ℝ) ^ n * sterm (j + n) := by
    have hxPow : x ^ (2 * (j + n)) ≤ (1 / 4 : ℝ) ^ n := by
      calc
        x ^ (2 * (j + n)) ≤ (1 / 2 : ℝ) ^ (2 * (j + n)) :=
          pow_le_pow_left₀ hx₀ hx₁ _
        _ ≤ (1 / 2 : ℝ) ^ (2 * n) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = _ := by rw [pow_mul]; norm_num
    show x ^ (2 * (j + n)) * sterm (j + n) ≤ (1 / 4 : ℝ) ^ n * sterm (j + n)
    exact mul_le_mul_of_nonneg_right hxPow (sterm_nonneg hu _)
  have hb := hsTail.tsum_le_tsum hcmp (htTail.mul_left ((1 / 4 : ℝ) ^ n))
  rw [tsum_mul_left] at hb
  have hpos : 0 ≤ ∑' j : ℕ, term (j + n) :=
    tsum_nonneg (fun j ↦ mul_nonneg (pow_nonneg hx₀ _) (sterm_nonneg hu _))
  have hsum : 0 ≤ ∑ j ∈ range n, sterm j := sum_nonneg (fun j _ ↦ sterm_nonneg hu j)
  have hsc := (Real.sinh_lt_cosh u).le
  have htBound : (∑' j : ℕ, sterm (j + n)) ≤ Real.cosh u := by linarith
  have hr : r = (if x = 0 then u else Real.sinh (x * u) / x) - ∑ j ∈ range n, term j := rfl
  have htMul := mul_le_mul_of_nonneg_left htBound (by positivity : 0 ≤ (1 / 4 : ℝ) ^ n)
  constructor
  · rw [hr]; linarith
  · rw [hr]; linarith

private theorem bernstein_pos {m : ℕ} {b : Fin (m + 1) → ℝ}
    (hb : ∀ i, 0 < b i) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    0 < ∑ i : Fin (m + 1), b i * w ^ (i : ℕ) * (1 - w) ^ (m - (i : ℕ)) := by
  have hw₀ : 0 ≤ w := hw.1
  have hw₁ : w ≤ 1 := hw.2
  apply sum_pos'
  · intro i _
    have := hb i
    positivity
  · rcases hw₁.eq_or_lt with rfl | hwlt
    · refine ⟨Fin.last m, mem_univ _, ?_⟩
      simpa using hb (Fin.last m)
    · refine ⟨0, mem_univ _, ?_⟩
      simp only [Fin.val_zero, pow_zero, mul_one, Nat.sub_zero]
      exact mul_pos (hb 0) (pow_pos (sub_pos.mpr hwlt) _)

private theorem bernstein_eval_pos {p : Polynomial ℝ} {m : ℕ} {b : Fin (m + 1) → ℝ}
    (hb : ∀ i, 0 < b i)
    (hp : p = ∑ i : Fin (m + 1), C (b i) * X ^ (i : ℕ) * (1 - X) ^ (m - (i : ℕ)))
    {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) : 0 < p.eval w := by
  rw [hp]
  simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
    using bernstein_pos hb hw

private theorem moment_le_integral (D : ℝ → ℝ)
    (hDm : AEStronglyMeasurable D (volume.restrict (Ioi (0 : ℝ))))
    (hB : Integrable (fun t ↦ |D t| * Real.cosh |Real.log t|) (volume.restrict (Ioi (0 : ℝ))))
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2))
    (hS : Integrable (fun t ↦ D t *
      (if x = 0 then |Real.log t| else Real.sinh (x * |Real.log t|) / x))
      (volume.restrict (Ioi (0 : ℝ)))) :
    let M (j : ℕ) := ∫ t in Ioi (0 : ℝ), D t *
      (|Real.log t| ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
    let A := (1 / 4 : ℝ) ^ n * ∫ t in Ioi (0 : ℝ), |D t| * Real.cosh |Real.log t|
    ((∑ j ∈ range n, C (M j) * X ^ j) - C A).eval (x ^ 2) ≤
      ∫ t in Ioi (0 : ℝ), D t *
        (if x = 0 then |Real.log t| else Real.sinh (x * |Real.log t|) / x) := by
  intro M A
  let μ := volume.restrict (Ioi (0 : ℝ))
  let B (t : ℝ) := |D t| * Real.cosh |Real.log t|
  let S (t : ℝ) := D t * (if x = 0 then |Real.log t| else Real.sinh (x * |Real.log t|) / x)
  let T (j : ℕ) (t : ℝ) := D t * (|Real.log t| ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
  let w : ℝ := x ^ 2
  let E : ℝ := (1 / 4 : ℝ) ^ n
  have hTerm (j : ℕ) : Integrable (T j) μ := by
    apply hB.mono' (hDm.mul ?_) (Filter.Eventually.of_forall ?_)
    · change AEStronglyMeasurable (fun t : ℝ ↦
        (|Real.log t| ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))) μ
      fun_prop
    · intro t
      have hu : 0 ≤ |Real.log t| := abs_nonneg _
      change ‖D t * (|Real.log t| ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))‖ ≤
        |D t| * Real.cosh |Real.log t|
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sterm_nonneg hu j)]
      exact mul_le_mul_of_nonneg_left (sterm_le_cosh hu j) (abs_nonneg _)
  have hscaled (j : ℕ) (_ : j ∈ range n) : Integrable (fun t ↦ w ^ j * T j t) μ :=
    (hTerm j).const_mul _
  have hsumI : Integrable (fun t ↦ ∑ j ∈ range n, w ^ j * T j t) μ :=
    integrable_finsetSum _ hscaled
  have hEP : Integrable (fun t ↦ E * B t) μ := hB.const_mul E
  change ((∑ j ∈ range n, C (∫ t, T j t ∂μ) * X ^ j) -
    C (E * ∫ t, B t ∂μ)).eval w ≤ ∫ t, S t ∂μ
  simp only [eval_sub, eval_finsetSum, eval_mul, eval_C, eval_X_pow]
  have heval (j : ℕ) : (∫ t, T j t ∂μ) * w ^ j =
      ∫ t, w ^ j * T j t ∂μ := by rw [integral_const_mul, mul_comm]
  simp_rw [heval]
  rw [← integral_finsetSum _ hscaled, ← integral_const_mul, ← integral_sub hsumI hEP]
  apply integral_mono (hsumI.sub hEP) hS
  intro t
  let u : ℝ := |Real.log t|
  have htaylor (j : ℕ) : w ^ j * T j t =
      D t * (x ^ (2 * j) * (u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))) := by
    change (x ^ 2) ^ j * (D t * (u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))) = _
    rw [← pow_mul]
    ring
  change (∑ j ∈ range n, w ^ j * T j t) - E * B t ≤ S t
  simp_rw [htaylor]
  rw [← mul_sum]
  change D t * (∑ j ∈ range n, x ^ (2 * j) * (u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))) -
    E * (|D t| * Real.cosh u) ≤ D t * (if x = 0 then u else Real.sinh (x * u) / x)
  obtain ⟨hlo, hhi⟩ := remainder_bound (abs_nonneg (Real.log t)) hx n
  have hbound := mul_le_mul_of_nonneg_left hhi (abs_nonneg (D t))
  have hd : -D t ≤ |D t| := neg_le_abs _
  have hcontrast := mul_le_mul_of_nonneg_right hd hlo
  nlinarith only [hcontrast, hbound]

/-- The constant coefficient dominates the sum of the negative nonconstant coefficients. -/
def H1 : Prop :=
  ∀ (m : ℕ) (M : ℕ → ℝ) (A : ℝ),
    A + (∑ j ∈ range m, max (-M (j + 1)) 0) < M 0 →
    ∃ b : Fin (m + 1) → ℝ, (∀ i, 0 < b i) ∧
      (∑ j ∈ range (m + 1), C (M j) * X ^ j) - C A =
        ∑ i : Fin (m + 1), C (b i) * X ^ (i : ℕ) * (1 - X) ^ (m - (i : ℕ))

/-- Absolute integrability of the even Mellin kernel. -/
def H2 : Prop :=
  ∀ (k : ℕ), 0 < (k : ℤ) → ∀ (f : LevelOneCuspForm k) (x : ℝ),
    IntegrableOn (fun t : ℝ ↦ (t ^ ((k : ℝ) / 2 - 1) *
      (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re) *
        Real.cosh (x * |Real.log t|)) (Ioi 0)

/-- For negative root number, some eigenform has a central odd moment that exceeds
the negative higher odd moments and the uniform truncation error. -/
def H3 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) → k % 4 = 2 →
    ∃ (f : LevelOneCuspForm k) (c : ℝ) (m : ℕ), IsNormalizedHeckeEigenform f ∧
      let D (t : ℝ) := c * ((if 1 ≤ t then 1 else -1) * (t ^ ((k : ℝ) / 2 - 1) *
        (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re))
      let M (j : ℕ) := ∫ t in Ioi (0 : ℝ), D t *
        (|Real.log t| ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
      let A := (1 / 4 : ℝ) ^ (m + 1) * ∫ t in Ioi (0 : ℝ), |D t| * Real.cosh |Real.log t|
      A + (∑ j ∈ range m, max (-M (j + 1)) 0) < M 0

theorem main : H1 → H2 → H3 → OMA.R_mo_496227_R1_H3_R1.H3 := by
  intro hBasis hI hMargin k hk hdim hk4
  obtain ⟨f, c, m, hf, hp⟩ := hMargin k hk hdim hk4
  have hk0 : ¬ (k % 4 = 0) := by omega
  let g (t : ℝ) : ℝ := t ^ ((k : ℝ) / 2 - 1) *
    (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re
  let D (t : ℝ) : ℝ := c * ((if 1 ≤ t then 1 else -1) * g t)
  let M (j : ℕ) := ∫ t in Ioi (0 : ℝ), D t *
    (|Real.log t| ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
  let A := (1 / 4 : ℝ) ^ (m + 1) * ∫ t in Ioi (0 : ℝ), |D t| * Real.cosh |Real.log t|
  obtain ⟨b, hb, heq⟩ := hBasis m M A hp
  have hg : Integrable g (volume.restrict (Ioi (0 : ℝ))) := by
    have h0 := hI k hk f 0
    simp only [zero_mul, Real.cosh_zero, mul_one] at h0
    exact h0
  have hsgm : Measurable (fun t : ℝ ↦ if 1 ≤ t then (1 : ℝ) else -1) :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hDm : AEStronglyMeasurable D (volume.restrict (Ioi (0 : ℝ))) :=
    aestronglyMeasurable_const.mul (hsgm.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  have hcosh (y : ℝ) : |Real.cosh y| = Real.cosh y := abs_of_pos (Real.cosh_pos y)
  have hB : Integrable (fun t ↦ |D t| * Real.cosh |Real.log t|)
      (volume.restrict (Ioi (0 : ℝ))) := by
    have h := ((hI k hk f 1).norm).const_mul |c|
    refine h.congr (Filter.Eventually.of_forall (fun t ↦ ?_))
    have hs : |(if 1 ≤ t then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
    show |c| * ‖g t * Real.cosh (1 * |Real.log t|)‖ = |D t| * Real.cosh |Real.log t|
    rw [Real.norm_eq_abs, abs_mul, hcosh, one_mul]
    simp only [D, abs_mul, hs]
    ring
  refine ⟨f, c, hf, ?_⟩
  intro x hx
  have hKm : Measurable (fun t : ℝ ↦
      if x = 0 then |Real.log t| else Real.sinh (x * |Real.log t|) / x) := by
    by_cases hx0 : x = 0
    · simp only [hx0, ↓reduceIte]
      fun_prop
    · simp only [hx0, ↓reduceIte]
      fun_prop
  have hS : Integrable (fun t ↦ D t *
      (if x = 0 then |Real.log t| else Real.sinh (x * |Real.log t|) / x))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine hB.mono' (hDm.mul hKm.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun t ↦ ?_))
    obtain ⟨hlo, hhi⟩ := remainder_bound (abs_nonneg (Real.log t)) hx 0
    simp only [Finset.sum_range_zero, sub_zero, pow_zero, one_mul] at hlo hhi
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlo]
    exact mul_le_mul_of_nonneg_left hhi (abs_nonneg _)
  have hw : x ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [hx.1, hx.2]⟩
  have hpos := bernstein_eval_pos hb heq hw
  have hle := moment_le_integral D hDm hB (m + 1) hx hS
  have key := hpos.trans_le hle
  refine lt_of_lt_of_eq key ?_
  congr 1
  funext t
  simp only [D, g, hk0, false_or, ↓reduceIte]
  ring

end OMA.R_mo_496227_R1_H3_R1_H3_R1
