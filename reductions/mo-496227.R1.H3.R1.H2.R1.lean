import OMAReductions.R_mo_496227_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Set Finset Polynomial MatrixGroups OMA.S_mo_496227
open scoped BigOperators

namespace OMA.R_mo_496227_R1_H3_R1_H2_R1

private theorem term_nonneg {u : ℝ} (hu : 0 ≤ u) (j : ℕ) : 0 ≤ u ^ (2 * j) / ((2 * j).factorial : ℝ) := by
  positivity

private theorem term_le_cosh {u : ℝ} (hu : 0 ≤ u) (j : ℕ) :
    u ^ (2 * j) / ((2 * j).factorial : ℝ) ≤ Real.cosh u := by
  have h := Real.hasSum_cosh u
  rw [← h.tsum_eq]
  simpa using h.summable.sum_le_tsum ({j} : Finset ℕ) (fun i _ ↦ term_nonneg hu i)

private theorem remainder_bound {u x : ℝ} (hu : 0 ≤ u) (hx : x ∈ Icc (0 : ℝ) (1 / 2))
    (n : ℕ) :
    let r := Real.cosh (x * u) - ∑ j ∈ range n, (x * u) ^ (2 * j) / ((2 * j).factorial : ℝ)
    0 ≤ r ∧ r ≤ (1 / 4 : ℝ) ^ n * Real.cosh u := by
  let term (v : ℝ) (j : ℕ) := v ^ (2 * j) / ((2 * j).factorial : ℝ)
  have hx₀ : 0 ≤ x := hx.1
  have hx₁ : x ≤ 1 / 2 := hx.2
  have hs : HasSum (term (x * u)) (Real.cosh (x * u)) := Real.hasSum_cosh _
  have ht : HasSum (term u) (Real.cosh u) := Real.hasSum_cosh _
  have hs' := hs.summable.sum_add_tsum_nat_add n
  have ht' := ht.summable.sum_add_tsum_nat_add n
  rw [hs.tsum_eq] at hs'
  rw [ht.tsum_eq] at ht'
  have hsTail : Summable (fun j : ℕ ↦ term (x * u) (j + n)) :=
    (summable_nat_add_iff n).2 hs.summable
  have htTail : Summable (fun j : ℕ ↦ term u (j + n)) :=
    (summable_nat_add_iff n).2 ht.summable
  have hcmp (j : ℕ) : term (x * u) (j + n) ≤ (1 / 4 : ℝ) ^ n * term u (j + n) := by
    have hxPow : x ^ (2 * (j + n)) ≤ (1 / 4 : ℝ) ^ n := by
      calc
        x ^ (2 * (j + n)) ≤ (1 / 2 : ℝ) ^ (2 * (j + n)) :=
          pow_le_pow_left₀ hx₀ hx₁ _
        _ ≤ (1 / 2 : ℝ) ^ (2 * n) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = _ := by rw [pow_mul]; norm_num
    dsimp only [term]
    rw [mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hxPow (by positivity)
  have hb := hsTail.tsum_le_tsum hcmp (htTail.mul_left ((1 / 4 : ℝ) ^ n))
  rw [tsum_mul_left] at hb
  have hpos : 0 ≤ ∑' j : ℕ, term (x * u) (j + n) :=
    tsum_nonneg (fun _ ↦ term_nonneg (mul_nonneg hx₀ hu) _)
  have hsum : 0 ≤ ∑ j ∈ range n, term u j :=
    sum_nonneg (fun j _ ↦ term_nonneg hu j)
  have htBound : (∑' j : ℕ, term u (j + n)) ≤ Real.cosh u := by linarith
  let r := Real.cosh (x * u) - ∑ j ∈ range n, term (x * u) j
  change 0 ≤ r ∧ r ≤ (1 / 4 : ℝ) ^ n * Real.cosh u
  dsimp only [r]
  constructor
  · linarith
  · have htMul := mul_le_mul_of_nonneg_left htBound (by positivity : 0 ≤ (1 / 4 : ℝ) ^ n)
    linarith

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

private theorem moment_le_integral (D : ℝ → ℝ)
    (hI : ∀ y : ℝ, IntegrableOn (fun t ↦ D t * Real.cosh (y * |Real.log t|)) (Ioi 0))
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    let M (j : ℕ) := ∫ t in Ioi (0 : ℝ), D t *
      ((|Real.log t| / 2) ^ (2 * j) / ((2 * j).factorial : ℝ))
    let A := (1 / 4 : ℝ) ^ n * ∫ t in Ioi (0 : ℝ), |D t| * Real.cosh |Real.log t|
    ((∑ j ∈ range n, C (M j) * X ^ j) - C A).eval ((2 * x) ^ 2) ≤
      ∫ t in Ioi (0 : ℝ), D t * Real.cosh (x * |Real.log t|) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let B (t : ℝ) := |D t| * Real.cosh |Real.log t|
  let S (t : ℝ) := D t * Real.cosh (x * |Real.log t|)
  let T (j : ℕ) (t : ℝ) := D t * ((|Real.log t| / 2) ^ (2 * j) / ((2 * j).factorial : ℝ))
  let w : ℝ := (2 * x) ^ 2
  let E : ℝ := (1 / 4 : ℝ) ^ n
  have hS : Integrable S μ := hI x
  have hD : Integrable D μ := by
    have h₀ := hI 0
    change Integrable (fun t ↦ D t * Real.cosh ((0 : ℝ) * |Real.log t|)) μ at h₀
    simpa only [zero_mul, Real.cosh_zero, mul_one] using h₀
  have hB : Integrable B μ := by
    simpa [B, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.cosh_pos _)] using (hI 1).norm
  have hTerm (j : ℕ) : Integrable (T j) μ := by
    apply hB.mono' (hD.aestronglyMeasurable.mul ?_) (Filter.Eventually.of_forall ?_)
    · change AEStronglyMeasurable (fun t : ℝ ↦ ((|Real.log t| / 2) ^ (2 * j) / ((2 * j).factorial : ℝ))) μ
      fun_prop
    · intro t
      have hu : 0 ≤ |Real.log t| := abs_nonneg _
      have hle : |Real.log t| / 2 ≤ |Real.log t| := by linarith
      have hnonneg : 0 ≤ |Real.log t| / 2 := by positivity
      have hcmp : ((|Real.log t| / 2) ^ (2 * j) / ((2 * j).factorial : ℝ)) ≤ (|Real.log t| ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
        gcongr
      change ‖D t * ((|Real.log t| / 2) ^ (2 * j) / ((2 * j).factorial : ℝ))‖ ≤ |D t| * Real.cosh |Real.log t|
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (term_nonneg hnonneg j)]
      exact mul_le_mul_of_nonneg_left (hcmp.trans (term_le_cosh hu j)) (abs_nonneg _)
  have hscaled (j : ℕ) (_ : j ∈ range n) : Integrable (fun t ↦ w ^ j * T j t) μ :=
    (hTerm j).const_mul _
  have hsumI : Integrable (fun t ↦ ∑ j ∈ range n, w ^ j * T j t) μ :=
    integrable_finsetSum _ hscaled
  have hEP : Integrable (fun t ↦ E * B t) μ := hB.const_mul E
  change ((∑ j ∈ range n, C (∫ t, T j t ∂μ) * X ^ j) -
    C (E * ∫ t, B t ∂μ)).eval w ≤ ∫ t, S t ∂μ
  simp only [eval_sub, eval_finsetSum, eval_mul, eval_C, eval_X_pow]
  change (∑ j ∈ range n, (∫ t, T j t ∂μ) * w ^ j) -
    E * (∫ t, B t ∂μ) ≤ ∫ t, S t ∂μ
  have heval (j : ℕ) : (∫ t, T j t ∂μ) * w ^ j =
      ∫ t, w ^ j * T j t ∂μ := by rw [integral_const_mul, mul_comm]
  simp_rw [heval]
  rw [← integral_finsetSum _ hscaled, ← integral_const_mul, ← integral_sub hsumI hEP]
  apply integral_mono (hsumI.sub hEP) hS
  intro t
  let u : ℝ := |Real.log t|
  have htaylor (j : ℕ) : w ^ j * T j t = D t * ((x * u) ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
    have hpow : w ^ j * (u / 2) ^ (2 * j) = (x * u) ^ (2 * j) := by
      rw [show w ^ j = (2 * x) ^ (2 * j) from (pow_mul (2 * x) 2 j).symm,
        ← mul_pow, show 2 * x * (u / 2) = x * u by ring]
    change w ^ j * (D t * ((u / 2) ^ (2 * j) / ((2 * j).factorial : ℝ))) =
      D t * ((x * u) ^ (2 * j) / ((2 * j).factorial : ℝ))
    calc
      _ = D t * ((w ^ j * (u / 2) ^ (2 * j)) / ((2 * j).factorial : ℝ)) := by ring
      _ = _ := by rw [hpow]
  change (∑ j ∈ range n, w ^ j * T j t) - E * B t ≤ S t
  simp_rw [htaylor]
  rw [← mul_sum]
  change D t * (∑ j ∈ range n, ((x * u) ^ (2 * j) / ((2 * j).factorial : ℝ))) - E * (|D t| * Real.cosh u) ≤
    D t * Real.cosh (x * u)
  obtain ⟨hlo, hhi⟩ := remainder_bound (abs_nonneg (Real.log t)) hx n
  have hbound := mul_le_mul_of_nonneg_left hhi (abs_nonneg (D t))
  have hd : -D t ≤ |D t| := neg_le_abs _
  have hcontrast := mul_le_mul_of_nonneg_right hd hlo
  nlinarith only [hcontrast, hbound]

private theorem bernstein_eval_pos {p : Polynomial ℝ} {m : ℕ} {b : Fin (m + 1) → ℝ}
    (hb : ∀ i, 0 < b i)
    (hp : p = ∑ i : Fin (m + 1), C (b i) * X ^ (i : ℕ) * (1 - X) ^ (m - (i : ℕ)))
    {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) : 0 < p.eval w := by
  rw [hp]
  simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
    using bernstein_pos hb hw

/-- Absolute integrability of the even Mellin kernel. -/
def H1 : Prop :=
  ∀ (k : ℕ), 0 < (k : ℤ) → ∀ (f : LevelOneCuspForm k) (x : ℝ),
    IntegrableOn (fun t : ℝ ↦ (t ^ ((k : ℝ) / 2 - 1) *
      (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re) *
        Real.cosh (x * |Real.log t|)) (Ioi 0)

/-- A finite certificate of positivity in the Bernstein basis on the unit interval.
The polynomial uses Mellin moments and subtracts a uniform bound on the omitted terms. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) → k % 4 = 0 →
    ∃ (f : LevelOneCuspForm k) (c : ℝ) (n m : ℕ) (b : Fin (m + 1) → ℝ),
      IsNormalizedHeckeEigenform f ∧ (∀ i, 0 < b i) ∧
      let D (t : ℝ) := c * (t ^ ((k : ℝ) / 2 - 1) *
        (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re)
      let M (j : ℕ) := ∫ t in Ioi (0 : ℝ), D t *
        ((|Real.log t| / 2) ^ (2 * j) / ((2 * j).factorial : ℝ))
      let A := (1 / 4 : ℝ) ^ n * ∫ t in Ioi (0 : ℝ), |D t| * Real.cosh |Real.log t|
      (∑ j ∈ range n, C (M j) * X ^ j) - C A =
        ∑ i : Fin (m + 1), C (b i) * X ^ (i : ℕ) * (1 - X) ^ (m - (i : ℕ))

theorem main : H1 → H2 → OMA.R_mo_496227_R1_H3_R1.H2 := by
  intro hI hCert k hk hdim hk4
  obtain ⟨f, c, n, m, b, hf, hb, hpoly⟩ := hCert k hk hdim hk4
  let D (t : ℝ) := c * (t ^ ((k : ℝ) / 2 - 1) *
    (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re)
  have hInt (y : ℝ) : IntegrableOn (fun t ↦ D t * Real.cosh (y * |Real.log t|)) (Ioi 0) := by
    change Integrable (fun t ↦ D t * Real.cosh (y * |Real.log t|))
      (volume.restrict (Ioi (0 : ℝ)))
    simpa only [D, mul_assoc] using (hI k hk f y).const_mul c
  refine ⟨f, c, hf, ?_⟩
  intro x hx
  have hx₀ : 0 ≤ x := hx.1
  have hx₁ : x ≤ 1 / 2 := hx.2
  have hw : (2 * x) ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by
      have h : (2 * x) ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) _
      simpa only [one_pow] using h⟩
  have hpos := bernstein_eval_pos hb hpoly hw
  simpa only [hk4, true_or, if_true, one_mul, D, mul_assoc] using
    hpos.trans_le (moment_le_integral D hInt n hx)

end OMA.R_mo_496227_R1_H3_R1_H2_R1
