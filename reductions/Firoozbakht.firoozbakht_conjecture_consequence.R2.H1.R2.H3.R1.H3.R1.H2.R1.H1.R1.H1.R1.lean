import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! The Euler-product phase and the periodic gamma remainder. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1

open Complex Filter Set MeasureTheory
open scoped Topology Interval

noncomputable section

private def gammaPoint (t : ℝ) : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I

private def eulerPhase (t : ℝ) (n : ℕ) : ℝ :=
  (gammaPoint t * (Real.log n : ℂ) -
    ∑ j ∈ Finset.range (n + 1), Complex.log (gammaPoint t + j)).im

private def kernel (x : ℝ) : ℝ :=
  let r := Int.fract x
  r * (1 - r) * (2 * r - 1) / 12

private def remainderIntegrand (b x : ℝ) : ℝ :=
  let y := x + 1 / 4
  kernel x * (2 * b * (b ^ 2 - 3 * y ^ 2) / (y ^ 2 + b ^ 2) ^ 3)

private def gammaError (t : ℝ) : ℝ :=
  let b := t / 2
  let a : ℝ := 1 / 4
  b / 2 * Real.log (1 + (a / b) ^ 2) + Real.arctan (a / b) / 4
    - b / (12 * (a ^ 2 + b ^ 2)) + ∫ x in Ioi (0 : ℝ), remainderIntegrand b x

private def correction (w : ℂ) : ℂ :=
  (w + 1 / 2) * (Complex.log (w + 1) - Complex.log w) - 1

private lemma sum_log_eq (z : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), Complex.log (z + j) =
      (z + n + 1 / 2) * Complex.log (z + n) - (z - 1 / 2) * Complex.log z - n -
        ∑ k ∈ Finset.range n, correction (z + k) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, correction]
    push_cast
    rw [add_assoc z (n : ℂ) 1]
    ring

private lemma tendsto_log_shift {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => (z + n + 1 / 2) * (Complex.log (z + n) -
      (Real.log n : ℂ))) atTop (𝓝 z) := by
  have hne (r : ℝ) : z + (r : ℂ) ≠ 0 := by
    intro h
    apply hz
    simpa using congrArg Complex.im h
  have hz0 : z ≠ 0 := by simpa using hne 0
  have hu : Tendsto (fun n : ℕ => z / n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat z, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero hz0 (Nat.cast_ne_zero.2 (by omega))
  have hd : HasDerivAt Complex.log 1 1 := by
    simpa using Complex.hasDerivAt_log (by simp : (1 : ℂ) ∈ slitPlane)
  have hs := hd.tendsto_slope_zero.comp hu
  have hc : Tendsto (fun n : ℕ => z + z * (z + 1 / 2) * (1 / (n : ℂ))) atTop (𝓝 z) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ)).const_mul
      (z * (z + 1 / 2)) |>.const_add z
  have hh := hc.mul hs
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have heq : z + n = n * (1 + z / n) := by field_simp; ring
  have h1 : (1 : ℂ) + z / n ≠ 0 := by
    intro h
    apply hne n
    rw [ofReal_natCast, heq, h, mul_zero]
  have hsplit : Complex.log (z + n) = (Real.log n : ℂ) + Complex.log (1 + z / n) := by
    rw [← log_ofReal_mul hn0 h1]
    congr 1
  simp only [Function.comp, log_one, sub_zero, smul_eq_mul, hsplit, add_sub_cancel_left]
  field_simp
  ring

private lemma leading_phase {t : ℝ} (ht : 0 < t) :
    ((gammaPoint t - 1 / 2) * Complex.log (gammaPoint t)).im =
      let b := t / 2
      let a : ℝ := 1 / 4
      b * Real.log b - Real.pi / 8 +
        (b / 2 * Real.log (1 + (a / b) ^ 2) + Real.arctan (a / b) / 4) := by
  let b := t / 2
  let a : ℝ := 1 / 4
  let z := gammaPoint t
  change ((z - 1 / 2) * Complex.log z).im =
    b * Real.log b - Real.pi / 8 +
      (b / 2 * Real.log (1 + (a / b) ^ 2) + Real.arctan (a / b) / 4)
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 < a := by norm_num [a]
  have hre : z.re = a := by norm_num [z, gammaPoint, a, Complex.div_re, Complex.normSq_apply]
  have him : z.im = b := by norm_num [z, gammaPoint, b, Complex.div_im, Complex.normSq_apply]
  have harg : z.arg = Real.arctan (b / a) := by
    have hpos : 0 < z.re := by rw [hre]; exact ha
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos))
    rw [← him, ← hre, ← Complex.tan_arg, Real.arctan_tan hlo hhi]
  have harg' : z.arg = Real.pi / 2 - Real.arctan (a / b) := by
    have heq : b / a = (a / b)⁻¹ := by rw [inv_div]
    rw [harg, heq, Real.arctan_inv_of_pos (div_pos ha hb)]
  have hnorm : Real.log ‖z‖ = Real.log b + Real.log (1 + (a / b) ^ 2) / 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
    have hsq : a ^ 2 + b ^ 2 = b ^ 2 * (1 + (a / b) ^ 2) := by field_simp; ring
    rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hb.le,
      Real.log_mul hb.ne' (Real.sqrt_pos.2 (by positivity)).ne', Real.log_sqrt (by positivity)]
  rw [Complex.mul_im, Complex.log_re, Complex.log_im, harg', hnorm]
  norm_num [hre, him, a, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  <;> ring

private lemma euler_limit {t : ℝ} (ht : 1000 ≤ t)
    (h : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (correction (gammaPoint t + k)).im) atTop
      (𝓝 (let b := t / 2;
        - b / (12 * ((1 / 4 : ℝ) ^ 2 + b ^ 2)) +
          ∫ x in Ioi (0 : ℝ), remainderIntegrand b x))) :
    Tendsto (eulerPhase t) atTop
      (𝓝 (t / 2 * Real.log (t / 2) - t / 2 - Real.pi / 8 + gammaError t)) := by
  let z := gammaPoint t
  have hzi : z.im = t / 2 := by
    norm_num [z, gammaPoint, Complex.div_im, Complex.normSq_apply]
  have hshift := (Complex.continuous_im.tendsto _).comp
    (tendsto_log_shift (z := z) (by rw [hzi]; linarith))
  have hlim := (h.const_add (((z - 1 / 2) * Complex.log z).im)).sub hshift
  have hvalue :
      ((z - 1 / 2) * Complex.log z).im +
          (let b := t / 2; -b / (12 * ((1 / 4 : ℝ) ^ 2 + b ^ 2)) +
            ∫ x in Ioi (0 : ℝ), remainderIntegrand b x) - z.im =
        t / 2 * Real.log (t / 2) - t / 2 - Real.pi / 8 + gammaError t := by
    rw [hzi, show z = gammaPoint t by rfl, leading_phase (show 0 < t by linarith)]
    dsimp [gammaError]
    ring
  rw [hvalue] at hlim
  refine hlim.congr (fun n => ?_)
  simp only [Function.comp_def, eulerPhase, sum_log_eq, Complex.sub_im,
      Complex.natCast_im, sub_zero, Complex.im_sum, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.add_im, add_zero]
  simp [z, Complex.log_re, Complex.norm_natCast] <;> ring

private def zeroCount (t : ℝ) : ℝ :=
  ∑' ρ : ℂ, if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ t then
    ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0

private def zetaArgument (t : ℝ) : ℝ :=
  ∫ σ in Ioi (1 / 2 : ℝ), -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).im

private def mainTerm (t : ℝ) : ℝ :=
  t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi) + 7 / 8

private def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

private def rectangleCount (t : ℝ) : ℂ :=
  let z : ℂ := -1
  let w : ℂ := 2 + (t : ℂ) * I
  let F := logDeriv xi
  (1 / (2 * (Real.pi : ℂ) * I)) •
    ((∫ x in z.re..w.re, F ((x : ℂ) + (z.im : ℂ) * I)) -
      (∫ x in z.re..w.re, F ((x : ℂ) + (w.im : ℂ) * I)) +
      I • (∫ y in z.im..w.im, F ((w.re : ℝ) + (y : ℂ) * I)) -
      I • (∫ y in z.im..w.im, F ((z.re : ℝ) + (y : ℂ) * I)))

/-- The argument principle on the rectangle for the entire completed zeta function. -/
def H1 : Prop :=
  ∀ t : ℝ, 1000 ≤ t →
    (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t) → rectangleCount t = (zeroCount t : ℂ)

/-- Convergence of the summed Gudermann correction to the periodic integral. -/
def H2 : Prop :=
  ∀ t : ℝ, 1000 ≤ t →
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (correction (gammaPoint t + k)).im) atTop
      (𝓝 (let b := t / 2;
        - b / (12 * ((1 / 4 : ℝ) ^ 2 + b ^ 2)) +
          ∫ x in Ioi (0 : ℝ), remainderIntegrand b x))

/-- The evaluation of the same contour using the normalized Euler-product phase. -/
def H3 : Prop :=
  ∀ t : ℝ, 1000 ≤ t →
    (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t) → ∀ phase : ℝ,
      Tendsto (eulerPhase t) atTop (𝓝 phase) →
        rectangleCount t =
          ((1 + (zetaArgument t + phase - t / 2 * Real.log Real.pi) / Real.pi : ℝ) : ℂ)

theorem main : H1 → H2 → H3 → OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro hcount hcorrection heval
  change ∀ᵐ t ∂volume.restrict (Ici (1000 : ℝ)),
    zeroCount t - mainTerm t = (zetaArgument t + gammaError t) / Real.pi
  have hbad : (Complex.im '' riemannZetaZeros).Countable :=
    ((IsLindelof.of_coe (s := riemannZetaZeros)).countable_of_isDiscrete
      isDiscrete_riemannZetaZeros).image _
  have hae := ae_restrict_of_ae (hbad.ae_notMem volume) (s := Ici (1000 : ℝ))
  filter_upwards [hae, ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (1000 : ℝ)))]
    with t hgood ht
  have hz (ρ : ℂ) (hr : riemannZeta ρ = 0) : ρ.im ≠ t :=
    fun he => hgood ⟨ρ, hr, he⟩
  have he : zeroCount t = _ := Complex.ofReal_injective
    ((hcount t ht hz).symm.trans (heval t ht hz _ (euler_limit ht (hcorrection t ht))))
  rw [he]
  have ht0 : 0 < t := by have := ht.out; linarith
  have hπ := Real.pi_pos
  have hdiv : t / (2 * Real.pi) = (t / 2) / Real.pi := by ring
  rw [mainTerm, hdiv, Real.log_div (by positivity) hπ.ne']
  field_simp
  <;> ring

end

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
