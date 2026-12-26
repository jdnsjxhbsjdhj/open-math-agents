import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Generalized Li positivity reduction for
mo-365621.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.

For a primitive even Dirichlet character `χ` of conductor `d ≥ 2`, the symmetrized completed
L-function on the Cayley unit disk is
  `G(w) = (d : ℂ) ^ ((1 - w)⁻¹ / 2) * χ.completedLFunction (1 - w)⁻¹`,
which differs from `g(w) = χ.completedLFunction (1 - w)⁻¹` by the nowhere-vanishing holomorphic
factor `(d : ℂ) ^ ((1 - w)⁻¹ / 2)`.

We reduce absolute convergence of the Maclaurin series of `F(w) = deriv g w / g w` on the open
unit disk to two hypotheses:
  H1 (unconditional complex analysis): if a holomorphic function `G` on the open unit disk with
      `G 0 ≠ 0` has nonnegative real parts for all Maclaurin coefficients of `deriv G / G` at `0`,
      then `G` is nonvanishing on the open unit disk;
  H2 (Generalized Li positivity criterion): for every primitive even Dirichlet character `χ` of
      conductor `d ≥ 2` with `d % 4 ≠ 2`, every Maclaurin coefficient of `deriv G / G` at `0` has
      nonnegative real part.

Inside this reduction we prove unconditionally:
  1. Holomorphy and nonvanishing at `0` of `G` on `Metric.ball (0 : ℂ) 1`.
  2. Transfer of nonvanishing on `Metric.ball (0 : ℂ) 1` from `G` to `g`.
  3. Holomorphy of `F = deriv g / g` on `Metric.ball (0 : ℂ) 1`.
  4. Cauchy coefficient estimates via `DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul`
     yielding `Summable (fun n => ‖iteratedDeriv n F 0 / (n.factorial : ℂ)‖ * r ^ n)` for all
     `0 < r < 1`.
-/

namespace OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1

open Complex Filter Metric MeasureTheory
open scoped BigOperators Topology

/-- Hypothesis 1 (unconditional complex analysis): If `G` is holomorphic on the open unit disk
with `G 0 ≠ 0` and every Maclaurin coefficient of `deriv G / G` at `0` has nonnegative real part,
then `G` has no zeros on the open unit disk. -/
def H1 : Prop :=
  ∀ G : ℂ → ℂ,
    DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) →
    G 0 ≠ 0 →
    (∀ n : ℕ, 0 ≤ (iteratedDeriv n (fun w => deriv G w / G w) 0 / (n.factorial : ℂ)).re) →
    ∀ w : ℂ, ‖w‖ < 1 → G w ≠ 0

/-- Hypothesis 2 (Generalized Li positivity criterion): For every primitive even Dirichlet
character `χ` of conductor `d ≥ 2` with `d % 4 ≠ 2`, every Maclaurin coefficient at `0` of the
logarithmic derivative of the symmetrized Cayley completed L-function
`G(w) = (d : ℂ) ^ ((1 - w)⁻¹ / 2) * χ.completedLFunction (1 - w)⁻¹` has nonnegative real part. -/
def H2 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → d % 4 ≠ 2 →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ.Even →
      let G : ℂ → ℂ := fun w =>
        ((d : ℂ) ^ ((1 - w)⁻¹ / 2)) * χ.completedLFunction (1 - w)⁻¹
      let Φ : ℂ → ℂ := fun w => deriv G w / G w
      ∀ n : ℕ, 0 ≤ (iteratedDeriv n Φ 0 / (n.factorial : ℂ)).re

section Helpers

private theorem primitive_ne_one {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro heq
  have hc : χ.conductor = 1 :=
    DirichletCharacter.eq_one_iff_conductor_eq_one.mp heq
  have hp : χ.conductor = d := hχ
  omega

private theorem one_sub_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (1 : ℂ) - w ≠ 0 := by
  have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  intro h0
  have hw1 : w = 1 := by linear_combination -h0
  rw [hw1, norm_one] at hw_lt
  exact lt_irrefl (1 : ℝ) hw_lt

private theorem cayley_differentiableOn_ball {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) :
    DifferentiableOn ℂ (fun w : ℂ => χ.completedLFunction (1 - w)⁻¹) (Metric.ball (0 : ℂ) 1) := by
  have hne : χ ≠ 1 := primitive_ne_one hd hχ
  have hcomp : Differentiable ℂ (DirichletCharacter.completedLFunction χ) :=
    DirichletCharacter.differentiable_completedLFunction hne
  intro w hw
  have hsub_ne : (1 : ℂ) - w ≠ 0 := one_sub_ne_zero_of_mem_ball hw
  have hinv : DifferentiableAt ℂ (fun z : ℂ => (1 - z)⁻¹) w :=
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv hsub_ne
  exact (hcomp ((1 - w)⁻¹)).comp w hinv |>.differentiableWithinAt

private theorem cpow_factor_differentiableOn_ball {d : ℕ} (hd : 2 ≤ d) :
    DifferentiableOn ℂ (fun w : ℂ => (d : ℂ) ^ ((1 - w)⁻¹ / 2)) (Metric.ball (0 : ℂ) 1) := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have heq : (fun w : ℂ => (d : ℂ) ^ ((1 - w)⁻¹ / 2)) =
      fun w : ℂ => Complex.exp (Complex.log (d : ℂ) * ((1 - w)⁻¹ / 2)) :=
    funext fun w => Complex.cpow_def_of_ne_zero hd_ne _
  rw [heq]
  intro w hw
  have hsub_ne : (1 : ℂ) - w ≠ 0 := one_sub_ne_zero_of_mem_ball hw
  have hinv : DifferentiableAt ℂ (fun z : ℂ => (1 - z)⁻¹) w :=
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv hsub_ne
  have hdiv : DifferentiableAt ℂ (fun z : ℂ => (1 - z)⁻¹ / 2) w :=
    hinv.div_const (2 : ℂ)
  have hmul : DifferentiableAt ℂ (fun z : ℂ => Complex.log (d : ℂ) * ((1 - z)⁻¹ / 2)) w :=
    (differentiableAt_const _).mul hdiv
  exact hmul.cexp.differentiableWithinAt

private theorem symm_cayley_differentiableOn_ball {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) :
    DifferentiableOn ℂ
      (fun w : ℂ => ((d : ℂ) ^ ((1 - w)⁻¹ / 2)) * χ.completedLFunction (1 - w)⁻¹)
      (Metric.ball (0 : ℂ) 1) :=
  (cpow_factor_differentiableOn_ball hd).mul (cayley_differentiableOn_ball hd hχ)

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

private theorem cpow_factor_ne_zero {d : ℕ} (hd : 2 ≤ d) (w : ℂ) :
    (d : ℂ) ^ ((1 - w)⁻¹ / 2) ≠ 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hd_ne]
  exact Complex.exp_ne_zero _

private theorem cauchy_taylor_coeff_le {f : ℂ → ℂ} {R M : ℝ}
    (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) R))
    (hbound : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ M / R ^ n := by
  have hci := hf.circleIntegral_one_div_sub_center_pow_smul hR n
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcoeff :
      iteratedDeriv n f 0 / (n.factorial : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ∮ z in C((0 : ℂ), R), (1 / (z - 0) ^ (n + 1)) • f z := by
    rw [hci, smul_smul]
    have hmul :
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) =
          ((n.factorial : ℂ))⁻¹ := by
      field_simp [h2pi_ne]
    rw [hmul, smul_eq_mul, div_eq_inv_mul]
  rw [hcoeff]
  have hpt : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      ‖(1 / (z - 0) ^ (n + 1)) • f z‖ ≤ M / R ^ (n + 1) := by
    intro z hz
    have hznorm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    rw [smul_eq_mul, sub_zero, norm_mul, norm_div, norm_one, norm_pow, hznorm, one_div]
    have hfz : ‖f z‖ ≤ M := hbound z hz
    calc (R ^ (n + 1))⁻¹ * ‖f z‖
        ≤ (R ^ (n + 1))⁻¹ * M := mul_le_mul_of_nonneg_left hfz (by positivity)
      _ = M / R ^ (n + 1) := by ring
  have hle := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hpt
  calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ∮ z in C((0 : ℂ), R), (1 / (z - 0) ^ (n + 1)) • f z‖
      ≤ R * (M / R ^ (n + 1)) := hle
    _ = M / R ^ n := by
        rw [pow_succ']
        field_simp [hR.ne']

private theorem summable_taylor_of_differentiableOn_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ * r ^ n) := by
  set R : ℝ := (r + 1) / 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hr_lt_R : r < R := by dsimp only [R]; linarith
  have hR_lt_1 : R < 1 := by dsimp only [R]; linarith
  have hcb_sub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hR_lt_1
  have hf_cb : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) R) := hf.mono hcb_sub
  have hcomp_sph : IsCompact (Metric.sphere (0 : ℂ) R) := isCompact_sphere (0 : ℂ) R
  obtain ⟨M₀, hM₀⟩ := hcomp_sph.exists_bound_of_continuousOn
    (hf_cb.continuousOn.mono Metric.sphere_subset_closedBall)
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M := fun z hz =>
    le_trans (hM₀ z hz) (le_max_left M₀ 0)
  have hgeom : Summable (fun n : ℕ => M * (r / R) ^ n) := by
    refine Summable.mul_left M ?_
    exact summable_geometric_of_lt_one (by positivity) ((div_lt_one hR_pos).mpr hr_lt_R)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  have hc := cauchy_taylor_coeff_le hR_pos hf_cb hbound n
  calc ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ * r ^ n
      ≤ (M / R ^ n) * r ^ n := mul_le_mul_of_nonneg_right hc (pow_nonneg hr0.le n)
    _ = M * (r ^ n / R ^ n) := by ring
    _ = M * (r / R) ^ n := by congr 1; exact (div_pow r R n).symm

end Helpers

theorem main : H1 → H2 →
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 d _ hd hdmod χ hχ hEven g F r hr0 hr1
  set G : ℂ → ℂ := fun w => ((d : ℂ) ^ ((1 - w)⁻¹ / 2)) * g w
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) :=
    symm_cayley_differentiableOn_ball hd hχ
  have hG0 : G 0 ≠ 0 :=
    mul_ne_zero (cpow_factor_ne_zero hd 0) (cayley_zero_ne_zero hd hχ hEven)
  have hG_pos : ∀ n : ℕ, 0 ≤ (iteratedDeriv n (fun w => deriv G w / G w) 0 / (n.factorial : ℂ)).re :=
    h2 d hd hdmod χ hχ hEven
  have hG_ne : ∀ w : ℂ, ‖w‖ < 1 → G w ≠ 0 := h1 G hG_diff hG0 hG_pos
  have hg_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ 0 := by
    intro w hw hgw
    have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hGw : G w = 0 := by simp [G, hgw]
    exact hG_ne w hw_lt hGw
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    cayley_differentiableOn_ball hd hχ
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    (hg_diff.deriv Metric.isOpen_ball).div hg_diff hg_ne
  exact summable_taylor_of_differentiableOn_ball hF_diff hr0 hr1

end OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
