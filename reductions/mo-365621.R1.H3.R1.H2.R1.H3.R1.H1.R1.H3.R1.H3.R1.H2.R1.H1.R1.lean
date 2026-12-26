import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Completed L-function and Cayley-disk logarithmic-derivative reduction for
mo-365621.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.

For a primitive even Dirichlet character `χ` of conductor `d ≥ 2`, the Cayley map
`w ↦ (1 - w)⁻¹` sends the open unit disk `‖w‖ < 1` bijectively onto the half-plane
`1 / 2 < s.re`, with `w = 0` corresponding to `s = 1`. Writing
`g(w) = χ.completedLFunction (1 - w)⁻¹` and `F(w) = deriv g w / g w`, we reduce
nonvanishing of `χ.LFunction` on `1 / 2 < s.re < 1, 0 ≤ s.im` to three hypotheses:
  H1 (unconditional): `g` is nonzero near `0` and `F` equals its Maclaurin series on a small
      disk around `0`;
  H2 (unconditional): if a holomorphic function `g` on the open unit disk with `g 0 ≠ 0`
      satisfies `(∑' n, c n * w ^ n) * g w = deriv g w` near `0` for a power series converging
      absolutely on `‖w‖ < 1`, then `g` is nonvanishing on `‖w‖ < 1`;
  H3 (Generalized Li / Cayley-series radius-of-convergence criterion): the Maclaurin series
      of `F` at `0` converges absolutely on the entire open unit disk `‖w‖ < 1`.

Inside this reduction we prove unconditionally:
  1. `χ ≠ 1` for primitive characters of conductor `d ≥ 2`.
  2. Holomorphy of `g(w) = χ.completedLFunction (1 - w)⁻¹` on the open unit disk `‖w‖ < 1`.
  3. Nonvanishing at the origin `g 0 = χ.completedLFunction 1 = χ.LFunction 1 ≠ 0` via
     Dirichlet's theorem (`LFunction_apply_one_ne_zero`) and `Gammaℝ 1 = 1`.
  4. Cayley map inclusion `1 / 2 < s.re → ‖1 - s⁻¹‖ < 1` and inversion `(1 - (1 - s⁻¹))⁻¹ = s`.
  5. Transfer of nonvanishing from `χ.completedLFunction s` to `χ.LFunction s` via
     `Gammaℝ_ne_zero_of_re_pos`.
-/

namespace OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1

open Complex Filter

/-- Hypothesis 1 (unconditional): Local nonvanishing and Maclaurin expansion of the Cayley
logarithmic derivative `F(w) = deriv g w / g w` around `w = 0`, where
`g(w) = χ.completedLFunction (1 - w)⁻¹`. -/
def H1 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ.Even →
      let g : ℂ → ℂ := fun w => χ.completedLFunction (1 - w)⁻¹
      let F : ℂ → ℂ := fun w => deriv g w / g w
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        ∀ w : ℂ, ‖w‖ < δ →
          g w ≠ 0 ∧
          HasSum (fun n : ℕ => (iteratedDeriv n F 0 / (n.factorial : ℂ)) * w ^ n) (F w)

/-- Hypothesis 2 (unconditional): A holomorphic function `g` on the open unit disk with `g 0 ≠ 0`
whose logarithmic derivative near `0` agrees with a power series converging absolutely on the open
unit disk has no zeros on the open unit disk. -/
def H2 : Prop :=
  ∀ (g : ℂ → ℂ) (c : ℕ → ℂ),
    DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) →
    g 0 ≠ 0 →
    (∀ r : ℝ, 0 < r → r < 1 → Summable (fun n : ℕ => ‖c n‖ * r ^ n)) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, ‖w‖ < δ → (∑' n : ℕ, c n * w ^ n) * g w = deriv g w) →
    ∀ w : ℂ, ‖w‖ < 1 → g w ≠ 0

/-- Hypothesis 3 (Generalized Li / Cayley-series criterion): For every primitive even Dirichlet
character `χ` of conductor `d ≥ 2` with `d % 4 ≠ 2`, the Maclaurin series at `0` of the Cayley
logarithmic derivative `F(w) = deriv g w / g w` converges absolutely on `‖w‖ < 1`. -/
def H3 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → d % 4 ≠ 2 →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ.Even →
      let g : ℂ → ℂ := fun w => χ.completedLFunction (1 - w)⁻¹
      let F : ℂ → ℂ := fun w => deriv g w / g w
      ∀ r : ℝ, 0 < r → r < 1 →
        Summable (fun n : ℕ => ‖iteratedDeriv n F 0 / (n.factorial : ℂ)‖ * r ^ n)

section Helpers

private theorem primitive_ne_one {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro heq
  have hc : χ.conductor = 1 :=
    DirichletCharacter.eq_one_iff_conductor_eq_one.mp heq
  have hp : χ.conductor = d := hχ
  omega

private theorem cayley_differentiableOn_ball {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) :
    DifferentiableOn ℂ (fun w : ℂ => χ.completedLFunction (1 - w)⁻¹) (Metric.ball (0 : ℂ) 1) := by
  have hne : χ ≠ 1 := primitive_ne_one hd hχ
  have hcomp : Differentiable ℂ (DirichletCharacter.completedLFunction χ) :=
    DirichletCharacter.differentiable_completedLFunction hne
  intro w hw
  have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hsub_ne : (1 : ℂ) - w ≠ 0 := by
    intro h0
    have hw1 : w = 1 := by linear_combination -h0
    rw [hw1, norm_one] at hw_lt
    exact lt_irrefl (1 : ℝ) hw_lt
  have hinv : DifferentiableAt ℂ (fun z : ℂ => (1 - z)⁻¹) w :=
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv hsub_ne
  exact (hcomp ((1 - w)⁻¹)).comp w hinv |>.differentiableWithinAt

private theorem cayley_zero_ne_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) (hEven : χ.Even) :
    χ.completedLFunction (1 - (0 : ℂ))⁻¹ ≠ 0 := by
  have hne : χ ≠ 1 := primitive_ne_one hd hχ
  have hd1 : d ≠ 1 := by omega
  have hL1 : χ.LFunction 1 = χ.completedLFunction 1 / χ.gammaFactor 1 :=
    DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 1 (Or.inr hd1)
  rw [hEven.gammaFactor_def 1, Complex.Gammaℝ_one, div_one] at hL1
  have hne1 : χ.LFunction 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hne
  simpa [sub_zero, inv_one, ← hL1] using hne1

private theorem cayley_inv_mem_ball {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    ‖(1 : ℂ) - s⁻¹‖ < 1 := by
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    linarith
  have hrewrite : (1 : ℂ) - s⁻¹ = (s - 1) / s := by
    field_simp [hs_ne]
  rw [hrewrite, norm_div]
  have hsn_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  rw [div_lt_one hsn_pos]
  have hsq : Complex.normSq (s - 1) < Complex.normSq s := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      sub_zero]
    nlinarith
  have hnorm_sq : ‖s - 1‖ ^ 2 < ‖s‖ ^ 2 := by
    simpa [Complex.sq_norm] using hsq
  nlinarith [norm_nonneg (s - 1), norm_nonneg s]

private theorem LFunction_ne_zero_of_completed_ne_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hEven : χ.Even) {s : ℂ} (hs : 0 < s.re)
    (hcomp : χ.completedLFunction s ≠ 0) : χ.LFunction s ≠ 0 := by
  have hd1 : d ≠ 1 := by omega
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hd1),
    hEven.gammaFactor_def s]
  exact div_ne_zero hcomp (Complex.Gammaℝ_ne_zero_of_re_pos hs)

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 d _ hd hdmod χ hχ hEven s hre_lo _hre_hi _him
  set g : ℂ → ℂ := fun w => χ.completedLFunction (1 - w)⁻¹
  set F : ℂ → ℂ := fun w => deriv g w / g w
  set c : ℕ → ℂ := fun n => iteratedDeriv n F 0 / (n.factorial : ℂ)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    cayley_differentiableOn_ball hd hχ
  have hg0 : g 0 ≠ 0 := cayley_zero_ne_zero hd hχ hEven
  have hc_sum : ∀ r : ℝ, 0 < r → r < 1 → Summable (fun n : ℕ => ‖c n‖ * r ^ n) :=
    h3 d hd hdmod χ hχ hEven
  obtain ⟨δ, hδ_pos, _hδ_le, hδ_prop⟩ := h1 d hd χ hχ hEven
  have hlocal : ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ w : ℂ, ‖w‖ < δ₀ → (∑' n : ℕ, c n * w ^ n) * g w = deriv g w := by
    refine ⟨δ, hδ_pos, fun w hw => ?_⟩
    obtain ⟨hgw_ne, hsum_w⟩ := hδ_prop w hw
    have htsum : (∑' n : ℕ, c n * w ^ n) = F w := hsum_w.tsum_eq
    rw [htsum]
    dsimp only [F]
    exact div_mul_cancel₀ (deriv g w) hgw_ne
  have hg_ne_ball : ∀ w : ℂ, ‖w‖ < 1 → g w ≠ 0 :=
    h2 g c hg_diff hg0 hc_sum hlocal
  set w : ℂ := 1 - s⁻¹
  have hw_norm : ‖w‖ < 1 := cayley_inv_mem_ball hre_lo
  have hgw_ne : g w ≠ 0 := hg_ne_ball w hw_norm
  have hinv_eq : (1 - w)⁻¹ = s := by
    dsimp only [w]
    simp
  have hcomp_ne : χ.completedLFunction s ≠ 0 := by
    simpa [g, hinv_eq] using hgw_ne
  exact LFunction_ne_zero_of_completed_ne_zero hd hEven (by linarith) hcomp_ne

end OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
