import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Self-contained proof of the Landau-Page zero-free region for primitive Dirichlet L-functions.
Uses the Jensen + Borel-Caratheodory Landau lemma, Abel-summation continuation of Dirichlet
L-functions and (s - 1) zeta(s) (adapted from OpenAI OAI.NumberTheory.PrimeGaps under Apache 2.0),
3-4-1 Mertens positivity, conjugate-zero repulsion for real characters, and Landau two-character
real-zero repulsion.
-/
section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RA
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
        -(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
          C * Real.log ((d : ℝ) * (|t| + 2))

-- Landau bound with the term of one zero ρ = β + i γ, 7/8 < β < 1, at s = σ + i γ.
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ ρ : ℂ, 7 / 8 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 →
        ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
          -(logDeriv χ.LFunction ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)).re ≤
            C * Real.log ((d : ℝ) * (|ρ.im| + 2)) - 1 / (σ - ρ.re)

-- Pole bound: -ζ'/ζ (σ) ≤ 1 / (σ - 1) + C for 1 < σ ≤ 2.
def H3 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C

-- 3-4-1 positivity: 3 + 4 cos θ + cos 2θ ≥ 0 applied to the von Mangoldt series.
def H4 : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (σ t : ℝ), 1 < σ →
    0 ≤ -3 * (logDeriv riemannZeta (σ : ℂ)).re
      - 4 * (logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re
      - (logDeriv (χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re
end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RA
end

section
-- Credit: @bigdegenenergy

/-
Landau bound for -Re L'/L without the Hadamard product.
H1: Landau's lemma (Jensen + Borel-Caratheodory), a statement about any
holomorphic function on a closed disc: if |f| ≤ M |f s₀| on the disc of radius
3/2 and every zero in the disc of radius 5/4 lies to the left of z, then
-Re f'/f (z) ≤ A log M + A for |z - s₀| ≤ 1.
H2: convexity-free growth bound |L(w, χ)| ≤ B d (|Im w| + 2) for 1/2 ≤ Re w ≤ 4
(Abel summation with the trivial character-sum bound).
H3: the lower bound |L(2 + i t, χ)| ≥ c (Möbius inverse series).
The main theorem applies H1 with s₀ = 2 + i t, z = σ + i t, using the Mathlib
nonvanishing of L on Re s ≥ 1 to place all zeros to the left of z.
-/

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB

open Filter Real Complex
open scoped Topology BigOperators

-- Landau's lemma on a fixed configuration of discs.
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ), 1 ≤ M →
      DifferentiableOn ℂ f (Metric.closedBall s₀ (3 / 2)) → f s₀ ≠ 0 →
      (∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖f w‖ ≤ M * ‖f s₀‖) →
      ∀ z ∈ Metric.closedBall s₀ 1,
        (∀ ρ ∈ Metric.closedBall s₀ (5 / 4), f ρ = 0 → ρ.re < z.re) →
        -(logDeriv f z).re ≤ A * Real.log M + A

-- Polynomial growth of nonprincipal L-functions in 1/2 ≤ Re w ≤ 4.
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 4 →
        ‖χ.LFunction w‖ ≤ B * ((d : ℝ) * (|w.im| + 2))

-- Uniform lower bound on the line Re s = 2.
def H3 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ),
      c ≤ ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖

lemma re_im_of_mem {t r : ℝ} {w : ℂ}
    (hw : w ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) r) :
    |w.re - 2| ≤ r ∧ |w.im - t| ≤ r := by
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  have h1 := Complex.abs_re_le_norm (w - ((2 : ℂ) + (t : ℂ) * Complex.I))
  have h2 := Complex.abs_im_le_norm (w - ((2 : ℂ) + (t : ℂ) * Complex.I))
  simp at h1 h2
  exact ⟨by linarith, by linarith⟩

theorem main : H1 → H2 → H3 →
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RA.H1 := by
  rintro ⟨A, hA, hL⟩ ⟨B, hB, hG⟩ ⟨c, hc, hlow⟩
  set K : ℝ := 2 * B / c + 1 with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * B / c := by positivity
    linarith
  refine ⟨A * (Real.log K + 2), by
    have := Real.log_nonneg hK1
    positivity, ?_⟩
  intro d _ hd χ hχ σ t hσ1 hσ2
  set s₀ : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs₀
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
  set Lg : ℝ := Real.log ((d : ℝ) * (|t| + 2)) with hLg
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN4 : (4 : ℝ) ≤ (d : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t]
  have hLg1 : 1 ≤ Lg := by
    rw [hLg, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set M : ℝ := K * ((d : ℝ) * (|t| + 2)) with hM
  have hM1 : 1 ≤ M := by nlinarith
  have hdiff : DifferentiableOn ℂ χ.LFunction (Metric.closedBall s₀ (3 / 2)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hc0 : c ≤ ‖χ.LFunction s₀‖ := hlow d χ t
  have hs₀ne : χ.LFunction s₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc0
    linarith
  have hbound : ∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖χ.LFunction w‖ ≤ M * ‖χ.LFunction s₀‖ := by
    intro w hw
    obtain ⟨hre, him⟩ := re_im_of_mem hw
    rw [abs_le] at hre him
    have hwre1 : 1 / 2 ≤ w.re := by linarith
    have hwre2 : w.re ≤ 4 := by linarith
    have hg := hG d hd χ hχ w hwre1 hwre2
    have hwim : |w.im| + 2 ≤ 2 * (|t| + 2) := by
      have : |w.im| ≤ |t| + 3 / 2 := by
        rw [abs_le]
        constructor <;> cases abs_cases t <;> linarith
      linarith [abs_nonneg t]
    have hstep : B * ((d : ℝ) * (|w.im| + 2)) ≤ 2 * B * ((d : ℝ) * (|t| + 2)) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
      have h := mul_le_mul_of_nonneg_left hwim (mul_nonneg hB.le hd0)
      linarith [h]
    have hKc : 2 * B ≤ K * c := by
      rw [hKdef, add_mul, div_mul_cancel₀ _ hc.ne']
      linarith
    have hN0 : 0 ≤ (d : ℝ) * (|t| + 2) := by linarith
    have hM' : 2 * B * ((d : ℝ) * (|t| + 2)) ≤ M * ‖χ.LFunction s₀‖ := by
      rw [hM]
      have h1 : 2 * B * ((d : ℝ) * (|t| + 2)) ≤ K * c * ((d : ℝ) * (|t| + 2)) :=
        mul_le_mul_of_nonneg_right hKc hN0
      have h2 : K * c * ((d : ℝ) * (|t| + 2)) ≤ K * ((d : ℝ) * (|t| + 2)) * ‖χ.LFunction s₀‖ := by
        have hKN : 0 ≤ K * ((d : ℝ) * (|t| + 2)) := by positivity
        nlinarith
      linarith
    linarith
  have hzmem : z ∈ Metric.closedBall s₀ 1 := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have : z - s₀ = ((σ - 2 : ℝ) : ℂ) := by
      rw [hz, hs₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hzeros : ∀ ρ ∈ Metric.closedBall s₀ (5 / 4), χ.LFunction ρ = 0 → ρ.re < z.re := by
    intro ρ _ hρ
    have hzre : z.re = σ := by rw [hz]; simp
    rw [hzre]
    by_contra hge
    push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
      (by linarith) hρ
  have key := hL χ.LFunction s₀ M hM1 hdiff hs₀ne hbound z hzmem hzeros
  have hlogM : Real.log M = Real.log K + Lg := by
    rw [hM, Real.log_mul (by linarith) (by linarith)]
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  calc -(logDeriv χ.LFunction z).re ≤ A * Real.log M + A := key
    _ = A * (Real.log K + 1) + A * Lg := by rw [hlogM]; ring
    _ ≤ A * (Real.log K + 1) * Lg + A * Lg := by
        have : 0 ≤ A * (Real.log K + 1) := by positivity
        nlinarith
    _ = A * (Real.log K + 2) * Lg := by ring

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB
end

section
-- Credit: @bigdegenenergy

/-
Landau's lemma on the discs 3/2, 5/4, 1, proved directly (no Hadamard product).
1. Jensen (Mathlib `AnalyticOnNhd.sum_divisor_le`, radii 5/4 and 7/5) bounds the number n of
   zeros of f in the closed disc of radius 5/4 by log M / log (28/25).
2. Local factorization: the zeros in that disc are finite (identity theorem). Strong induction on
   the total analytic order divides them out with dslope. On the circle of radius 3/2 each linear
   factor has size at least 1/4, so each step costs a factor 5 in the growth bound.
3. Zero-free case: a primitive F of g'/g on the disc of radius 5/4 has Re F <= K. Borel-Caratheodory
   gives |F| <= 18 K on radius 9/8, and the Cauchy estimate on radius 1/8 gives |g'/g| <= 144 K.
4. f'/f = sum 1/(z - rho) + g'/g, and Re 1/(z - rho) >= 0 because rho.re < z.re.
-/

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B1

open Complex Metric

lemma cb_sub {s₀ : ℂ} {a b : ℝ} (h : a < b) : closedBall s₀ a ⊆ ball s₀ b :=
  closedBall_subset_ball h

lemma mem_cb {s₀ z : ℂ} {r : ℝ} : z ∈ closedBall s₀ r ↔ ‖z - s₀‖ ≤ r := by
  rw [mem_closedBall, dist_eq_norm]

lemma an_of (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2))) :
    AnalyticOnNhd ℂ f (ball s₀ (3 / 2)) :=
  (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball

theorem landau_zero_free : ∀ (g : ℂ → ℂ) (s₀ : ℂ) (K : ℝ), 0 < K →
    DifferentiableOn ℂ g (closedBall s₀ (3 / 2)) →
    (∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0) →
    (∀ z ∈ closedBall s₀ (5 / 4), ‖g z‖ ≤ Real.exp K * ‖g s₀‖) →
    ∀ s ∈ closedBall s₀ 1, (-(deriv g s / g s)).re ≤ 144 * K := by
  intro g s₀ M hM0 hgd hne hbd s hs
  rw [mem_cb] at hs
  have hmemU : ∀ z ∈ ball s₀ (5 / 4), ‖z - s₀‖ < 5 / 4 := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    exact hz
  have hgU : ∀ z ∈ ball s₀ (5 / 4), g z ≠ 0 := fun z hz => hne z (mem_cb.mpr (hmemU z hz).le)
  have han := an_of g s₀ hgd
  have hsub : ball s₀ (5 / 4) ⊆ ball s₀ (3 / 2) := ball_subset_ball (by norm_num)
  have hgdA : ∀ z ∈ ball s₀ (5 / 4), DifferentiableAt ℂ g z := fun z hz =>
    (han z (hsub hz)).differentiableAt
  have hqd : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball s₀ (5 / 4)) := fun z hz =>
    (((han z (hsub hz)).deriv).differentiableAt.div (hgdA z hz) (hgU z hz)).differentiableWithinAt
  obtain ⟨F, hF0, hF⟩ := (hqd.isExactOn_ball).with_val_at s₀ 0
  have hu : ∀ z ∈ ball s₀ (5 / 4), HasDerivAt (fun w => g w * Complex.exp (-F w)) 0 z := by
    intro z hz
    have hgz := hgU z hz
    have h1 := (hgdA z hz).hasDerivAt
    have h2 := ((hF z hz).neg).cexp
    have h3 := h1.mul h2
    have h4 : HasDerivAt (fun w => g w * Complex.exp (-F w))
        (deriv g z * Complex.exp (-F z) +
          g z * (Complex.exp (-F z) * -(deriv g z / g z))) z :=
      h3.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun w => rfl))
    have hv : deriv g z * Complex.exp (-F z) +
        g z * (Complex.exp (-F z) * -(deriv g z / g z)) = 0 := by
      field_simp
      ring
    rw [hv] at h4
    exact h4
  have hs0U : s₀ ∈ ball s₀ (5 / 4) := mem_ball_self (by norm_num)
  have hconst : ∀ z ∈ ball s₀ (5 / 4), g z * Complex.exp (-F z) = g s₀ := by
    intro z hz
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s₀ (5 / 4)).isPreconnected
      (fun w hw => (hu w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by simpa using (hu w hw).deriv) hz hs0U
    simpa [hF0] using this
  have hre : ∀ z ∈ ball s₀ (5 / 4), (F z).re ≤ M := by
    intro z hz
    have hgz : g z = g s₀ * Complex.exp (F z) := by
      rw [← hconst z hz, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hb := hbd z (mem_cb.mpr (hmemU z hz).le)
    have hg0 : 0 < ‖g s₀‖ := norm_pos_iff.mpr (hne s₀ (mem_closedBall_self (by norm_num)))
    rw [hgz, norm_mul, Complex.norm_exp] at hb
    have hexp : Real.exp (F z).re ≤ Real.exp M := by nlinarith
    exact Real.exp_le_exp.mp hexp
  have hBC : ∀ z, ‖z - s₀‖ ≤ 9 / 8 → ‖F z‖ ≤ 18 * M := by
    intro z hz
    have hin : ∀ w ∈ ball (0 : ℂ) (5 / 4), s₀ + w ∈ ball s₀ (5 / 4) := by
      intro w hw
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [mem_ball, dist_zero_right] at hw
      exact hw
    have hhd : DifferentiableOn ℂ (fun w => F (s₀ + w)) (ball 0 (5 / 4)) := by
      intro w hw
      exact ((hF _ (hin w hw)).differentiableAt.comp w
        (differentiableAt_id.const_add s₀)).differentiableWithinAt
    have hmaps : Set.MapsTo (fun w => F (s₀ + w)) (ball 0 (5 / 4)) {z | z.re ≤ M} := by
      intro w hw
      exact hre _ (hin w hw)
    have hw : z - s₀ ∈ ball (0 : ℂ) (5 / 4) := by
      rw [mem_ball, dist_zero_right]
      linarith
    have h0 : (fun w => F (s₀ + w)) 0 = 0 := by simp [hF0]
    have key := Complex.borelCaratheodory_zero hM0 hhd hmaps (by norm_num) hw h0
    have e : s₀ + (z - s₀) = z := by ring
    simp only [e] at key
    have ht := norm_nonneg (z - s₀)
    calc ‖F z‖ ≤ 2 * M * ‖z - s₀‖ / (5 / 4 - ‖z - s₀‖) := key
      _ ≤ 18 * M := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hz hM0.le]
  have hsU : closedBall s (1 / 8) ⊆ ball s₀ (5 / 4) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm, ← sub_add_sub_cancel z s s₀]
    calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
      _ < 5 / 4 := by linarith
  have hFd : DifferentiableOn ℂ F (ball s₀ (5 / 4)) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1 / 8)
    (hFd.diffContOnCl_ball hsU) (C := 18 * M) (fun z hz => hBC z (by
      rw [mem_sphere, dist_eq_norm] at hz
      rw [← sub_add_sub_cancel z s s₀]
      calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
        _ ≤ 9 / 8 := by linarith))
  have hsU' : s ∈ ball s₀ (5 / 4) := hsU (mem_closedBall_self (by norm_num))
  rw [(hF s hsU').deriv] at hcauchy
  have e6 : 18 * M / (1 / 8) = 144 * M := by ring
  rw [e6] at hcauchy
  rw [Complex.neg_re]
  linarith [neg_abs_le ((deriv g s / g s).re), Complex.abs_re_le_norm (deriv g s / g s)]

lemma factor' (f : ℂ → ℂ) (ρ : ℂ) (h : f ρ = 0) (z : ℂ) : f z = (z - ρ) * dslope f ρ z := by
  have := sub_smul_dslope f ρ z
  rw [h, sub_zero, smul_eq_mul] at this
  exact this.symm

lemma diff_dslope' (f : ℂ → ℂ) (s₀ ρ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hρ : ‖ρ - s₀‖ ≤ 5 / 4) :
    DifferentiableOn ℂ (dslope f ρ) (closedBall s₀ (3 / 2)) := by
  have hn : closedBall s₀ (3 / 2) ∈ nhds ρ :=
    closedBall_mem_nhds_of_mem (by rw [mem_ball, dist_eq_norm]; linarith)
  exact (Complex.differentiableOn_dslope hn).mpr hf

lemma maxmod (f : ℂ → ℂ) (s₀ ρ : ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hbd : ∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖)
    (hρ0 : f ρ = 0) (hρ2 : ‖ρ - s₀‖ ≤ 5 / 4) :
    ∀ z ∈ closedBall s₀ (3 / 2), ‖dslope f ρ z‖ ≤ (E * 5) * ‖dslope f ρ s₀‖ := by
  intro z hz
  have hfg := factor' f ρ hρ0
  have hgd := diff_dslope' f s₀ ρ hf hρ2
  have hs₀f := hfg s₀
  have hn0 : ‖f s₀‖ = ‖s₀ - ρ‖ * ‖dslope f ρ s₀‖ := by rw [hs₀f, norm_mul]
  have hsr : ‖s₀ - ρ‖ ≤ 5 / 4 := by rw [norm_sub_rev]; exact hρ2
  have h3 : ‖f s₀‖ ≤ 5 / 4 * ‖dslope f ρ s₀‖ := by
    rw [hn0]; exact mul_le_mul_of_nonneg_right hsr (norm_nonneg _)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball s₀ (3 / 2))
    Metric.isBounded_ball (hgd.diffContOnCl_ball subset_rfl) ?_ ?_
  · rw [frontier_ball s₀ (by norm_num)]
    intro w hw
    have hw' : w ∈ closedBall s₀ (3 / 2) := sphere_subset_closedBall hw
    rw [mem_sphere_iff_norm] at hw
    have htri := norm_sub_le_norm_sub_add_norm_sub w ρ s₀
    have h2 : 1 / 4 ≤ ‖w - ρ‖ := by linarith
    have h1 : ‖w - ρ‖ * ‖dslope f ρ w‖ ≤ E * ‖f s₀‖ := by
      rw [← norm_mul, ← hfg w]; exact hbd w hw'
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (dslope f ρ w)),
      mul_le_mul_of_nonneg_left h3 hE, norm_nonneg (dslope f ρ s₀)]
  · rw [closure_ball s₀ (by norm_num)]
    exact hz

lemma ord_ne_top (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) (x : ℂ) (hx : ‖x - s₀‖ ≤ 5 / 4) :
    analyticOrderAt f x ≠ ⊤ := by
  have han := an_of f s₀ hf
  have h0 : analyticOrderAt f s₀ ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hf0)]
    exact ENat.zero_ne_top
  exact han.analyticOrderAt_ne_top_of_isPreconnected (convex_ball s₀ (3 / 2)).isPreconnected
    (mem_ball_self (by norm_num)) (by rw [mem_ball, dist_eq_norm]; linarith) h0

lemma zeros_finite (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) :
    {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0}.Finite := by
  by_contra hinf
  have hK : IsCompact (Metric.closedBall s₀ (5 / 4)) := isCompact_closedBall s₀ _
  have hsub : {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0} ⊆ Metric.closedBall s₀ (5 / 4) := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hz.1
  obtain ⟨x, hxK, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK hsub
  have hfr : ∃ᶠ z in nhdsWithin x {x}ᶜ, f z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hx
    exact hx.mono fun z hz => hz.2
  have han := an_of f s₀ hf
  have hxU : x ∈ ball s₀ (3 / 2) := cb_sub (by norm_num) hxK
  have := han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball s₀ (3 / 2)).isPreconnected
    hxU hfr
  exact hf0 (this (mem_ball_self (by norm_num)))

lemma main_ind (s₀ : ℂ) (Z : Finset ℂ) (hZs : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) : ∀ n : ℕ, ∀ f : ℂ → ℂ,
    ∀ E : ℝ, 0 ≤ E →
    DifferentiableOn ℂ f (closedBall s₀ (3 / 2)) → f s₀ ≠ 0 →
    (∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖) →
    (∀ z : ℂ, ‖z - s₀‖ ≤ 5 / 4 → f z = 0 → z ∈ Z) →
    ∑ x ∈ Z, analyticOrderNatAt f x = n →
    ∃ (L : List ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (closedBall s₀ (3 / 2)) ∧
      (∀ z : ℂ, f z = (L.map (fun ρ => z - ρ)).prod * g z) ∧
      (∀ ρ ∈ L, ‖ρ - s₀‖ ≤ 5 / 4) ∧
      (∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0) ∧
      (∀ z ∈ closedBall s₀ (3 / 2), ‖g z‖ ≤ (E * 5 ^ n) * ‖g s₀‖) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f E hE hf hf0 hbd hZ hn
  by_cases hex : ∃ ρ, ‖ρ - s₀‖ ≤ 5 / 4 ∧ f ρ = 0
  · obtain ⟨ρ, hρ2, hρ0⟩ := hex
    have hfg := factor' f ρ hρ0
    have hgd := diff_dslope' f s₀ ρ hf hρ2
    have hg0 : dslope f ρ s₀ ≠ 0 := by
      intro h; apply hf0; rw [hfg, h, mul_zero]
    have hgb := maxmod f s₀ ρ E hE hf hbd hρ0 hρ2
    have hgZ : ∀ z, ‖z - s₀‖ ≤ 5 / 4 → dslope f ρ z = 0 → z ∈ Z := fun z hz h0 =>
      hZ z hz (by rw [hfg, h0, mul_zero])
    have hρZ : ρ ∈ Z := hZ ρ hρ2 hρ0
    have hfun : f = (fun z => z - ρ) * dslope f ρ := funext fun z => hfg z
    have hlin_top : ∀ x, analyticOrderAt (fun z => z - ρ) x ≠ ⊤ := by
      intro x
      by_cases h : x = ρ
      · subst h; simp
      · simp [h]
    have hanG := an_of (dslope f ρ) s₀ hgd
    have hord : ∀ x ∈ Z, analyticOrderNatAt f x =
        analyticOrderNatAt (fun z => z - ρ) x + analyticOrderNatAt (dslope f ρ) x := by
      intro x hx
      have hxs := hZs x hx
      have h := analyticOrderNatAt_mul (by fun_prop)
        (hanG x (by rw [mem_ball, dist_eq_norm]; linarith)) (hlin_top x)
        (ord_ne_top _ s₀ hgd hg0 x hxs)
      rw [← hfun] at h
      exact h
    have hlin : ∀ x, analyticOrderNatAt (fun z => z - ρ) x = if x = ρ then 1 else 0 := by
      intro x
      split_ifs with h
      · subst h; simp [analyticOrderNatAt]
      · simp [analyticOrderNatAt, h]
    have hsum : ∑ x ∈ Z, analyticOrderNatAt f x =
        1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by
      rw [Finset.sum_congr rfl hord, Finset.sum_add_distrib,
        Finset.sum_congr rfl (fun x _ => hlin x), Finset.sum_ite_eq' Z ρ (fun _ => 1)]
      simp [hρZ]
    obtain ⟨L, g', hg'd, hfg', hL, hne', hb'⟩ :=
      ih _ (by omega) (dslope f ρ) (E * 5) (by positivity) hgd hg0 hgb hgZ rfl
    refine ⟨ρ :: L, g', hg'd, ?_, ?_, hne', ?_⟩
    · intro z
      rw [hfg z, hfg' z]
      simp only [List.map_cons, List.prod_cons, mul_assoc]
    · intro r hr
      rcases List.mem_cons.mp hr with h | h
      · rw [h]; exact hρ2
      · exact hL r h
    · have hn' : n = 1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by rw [← hn, hsum]
      intro z hz
      have := hb' z hz
      calc ‖g' z‖ ≤ E * 5 * 5 ^ (∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x) * ‖g' s₀‖ := this
        _ = E * 5 ^ n * ‖g' s₀‖ := by rw [hn', pow_add]; ring
  · simp only [not_exists, not_and] at hex
    refine ⟨[], f, hf, fun z => by simp, fun r hr => by simp at hr,
      fun z hz => hex z (mem_cb.mp hz), ?_⟩
    have : n = 0 := by
      rw [← hn]
      apply Finset.sum_eq_zero
      intro x hx
      have hxs := hZs x hx
      have hfx : f x ≠ 0 := hex x hxs
      simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hfx)]
    subst this
    simpa using hbd

lemma jensen (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ) (hM : 1 ≤ M)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2))) (hfs : f s₀ ≠ 0)
    (hb : ∀ w ∈ closedBall s₀ (3 / 2), ‖f w‖ ≤ M * ‖f s₀‖)
    (Z : Finset ℂ) (hZ : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) :
    ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤ Real.log M / Real.log ((7 / 5 : ℝ) / (5 / 4)) := by
  set a : ℂ := (f s₀)⁻¹ with ha
  set g : ℂ → ℂ := fun z => a * f z with hg
  have hfa := an_of f s₀ hf
  have hab : |(7 / 5 : ℝ)| = 7 / 5 := abs_of_pos (by norm_num)
  have hrb : |(5 / 4 : ℝ)| = 5 / 4 := abs_of_pos (by norm_num)
  have hga : AnalyticOnNhd ℂ g (Metric.closedBall s₀ |(7 / 5 : ℝ)|) := by
    intro z hz
    rw [hab, Metric.mem_closedBall] at hz
    exact analyticAt_const.mul (hfa z (by rw [Metric.mem_ball]; linarith))
  have hg1 : g s₀ = 1 := inv_mul_cancel₀ hfs
  have hgc : g s₀ ≠ 0 := by rw [hg1]; exact one_ne_zero
  have hgb : ∀ z ∈ Metric.sphere s₀ |(7 / 5 : ℝ)|, ‖g z‖ ≤ M := by
    intro z hz
    rw [hab, mem_sphere_iff_norm] at hz
    have hz3 : z ∈ Metric.closedBall s₀ (3 / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hz]; norm_num
    have h := hb z hz3
    have hpos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hfs
    simp only [hg, ha, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ hpos]
    linarith [mul_comm M ‖f s₀‖]
  have J := hga.sum_divisor_le (r := 5 / 4) (by rw [hrb]; norm_num) (by rw [hrb, hab]; norm_num)
    hM hgc hgb
  rw [hg1, norm_one, div_one, hrb] at J
  set D := MeromorphicOn.divisor g (Metric.closedBall s₀ (5 / 4)) with hD
  have hgaU : AnalyticOnNhd ℂ g (Metric.closedBall s₀ (5 / 4)) :=
    hga.mono (Metric.closedBall_subset_closedBall (by rw [hab]; norm_num))
  have hcount : ∀ u ∈ Z, ((analyticOrderNatAt f u : ℕ) : ℤ) ≤ D u := by
    intro u hu
    have huU : u ∈ Metric.closedBall s₀ (5 / 4) := mem_cb.mpr (hZ u hu)
    have hfu : AnalyticAt ℂ f u := hfa u (by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at huU; linarith)
    have hord : analyticOrderAt g u = analyticOrderAt f u := by
      change analyticOrderAt ((fun _ : ℂ => a) • f) u = _
      rw [analyticOrderAt_smul analyticAt_const hfu]
      rw [(analyticAt_const (v := a)).analyticOrderAt_eq_zero.mpr (by simp [ha, hfs]), zero_add]
    have hne : analyticOrderAt g u ≠ ⊤ :=
      AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hgaU (convex_closedBall _ _).isPreconnected
        (Metric.mem_closedBall_self (by norm_num)) huU
        (by rw [(hgaU s₀ (Metric.mem_closedBall_self (by norm_num))).analyticOrderAt_eq_zero.mpr hgc];
            exact ENat.zero_ne_top)
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hgaU huU]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have hnat : analyticOrderNatAt f u = n := by
      simp only [analyticOrderNatAt]
      rw [← hord, ← hn, ENat.toNat_natCast]
    rw [hnat, ← hn]
    simp only [ENat.map_natCast, WithTop.untop₀_coe]
    exact le_rfl
  have hfin := D.finiteSupport (isCompact_closedBall s₀ (5 / 4))
  have hnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hgaU u
  have hsum : ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℤ) ≤ ∑ᶠ u, D u := by
    rw [finsum_eq_sum_of_support_subset (s := Z ∪ hfin.toFinset)]
    · push_cast
      refine le_trans (Finset.sum_le_sum hcount) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun u _ _ => hnn u)
    · intro u hu
      simp only [Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
      exact Or.inr hu
  have hR : ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by
    exact_mod_cast hsum
  exact le_trans hR J

lemma one_div_re_pos {s ρ : ℂ} (h : ρ.re < s.re) : 0 ≤ (1 / (s - ρ)).re := by
  rw [one_div, Complex.inv_re]
  apply div_nonneg
  · rw [Complex.sub_re]; linarith
  · exact Complex.normSq_nonneg _

lemma key (g : ℂ → ℂ) (s : ℂ) (hg : DifferentiableAt ℂ g s) (hgs : g s ≠ 0) :
    ∀ L : List ℂ, (∀ ρ ∈ L, ρ.re < s.re) →
      DifferentiableAt ℂ (fun z => (L.map (fun ρ => z - ρ)).prod * g z) s ∧
      (L.map (fun ρ => s - ρ)).prod * g s ≠ 0 ∧
      (-(deriv (fun z => (L.map (fun ρ => z - ρ)).prod * g z) s /
          ((L.map (fun ρ => s - ρ)).prod * g s))).re ≤ (-(deriv g s / g s)).re := by
  intro L
  induction L with
  | nil =>
    intro _
    simp only [List.map_nil, List.prod_nil, one_mul]
    exact ⟨hg, hgs, le_rfl⟩
  | cons ρ L ih =>
    intro h
    have hρ : ρ.re < s.re := h ρ List.mem_cons_self
    obtain ⟨hd, hne, hle⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    set F : ℂ → ℂ := fun z => (L.map (fun ρ => z - ρ)).prod * g z with hF
    have hfun : (fun z => ((ρ :: L).map (fun ρ => z - ρ)).prod * g z) =
        fun z => (z - ρ) * F z := by
      funext z
      simp only [List.map_cons, List.prod_cons, hF, mul_assoc]
    have hval : ((ρ :: L).map (fun ρ => s - ρ)).prod * g s = (s - ρ) * F s := by
      simp only [List.map_cons, List.prod_cons, hF, mul_assoc]
    rw [hfun, hval]
    have hsρ : s - ρ ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      rw [Complex.sub_re, Complex.zero_re] at this
      linarith
    have hFs : F s ≠ 0 := hne
    have hD : HasDerivAt (fun z => (z - ρ) * F z) (1 * F s + (s - ρ) * deriv F s) s := by
      have := ((hasDerivAt_id s).sub_const ρ).mul hd.hasDerivAt
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => by
        simp only [Pi.mul_apply, id]))
    refine ⟨hD.differentiableAt, mul_ne_zero hsρ hFs, ?_⟩
    rw [hD.deriv]
    have hsplit : (1 * F s + (s - ρ) * deriv F s) / ((s - ρ) * F s) =
        1 / (s - ρ) + deriv F s / F s := by
      field_simp
    rw [hsplit]
    have h1 := one_div_re_pos hρ
    have hle' : (-(deriv F s / F s)).re ≤ (-(deriv g s / g s)).re := hle
    simp only [neg_add, Complex.add_re, Complex.neg_re] at hle' ⊢
    linarith

theorem landau : OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB.H1 := by
  have hc0 : 0 < Real.log ((7 / 5 : ℝ) / (5 / 4)) := Real.log_pos (by norm_num)
  set c0 := Real.log ((7 / 5 : ℝ) / (5 / 4)) with hc0def
  have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine ⟨144 * (1 + Real.log 5 / c0) + 144, by positivity, ?_⟩
  intro f s₀ M hM hf hf0 hbd z hz hleft
  have hlM := Real.log_nonneg hM
  have hz54 : ‖z - s₀‖ ≤ 5 / 4 := by have := mem_cb.mp hz; linarith
  have hfz : f z ≠ 0 := by
    intro h0
    have := hleft z (mem_cb.mpr hz54) h0
    exact lt_irrefl _ this
  have hfin := zeros_finite f s₀ hf hf0
  have hZs : ∀ x ∈ hfin.toFinset, ‖x - s₀‖ ≤ 5 / 4 := fun x hx =>
    (hfin.mem_toFinset.mp hx).1
  obtain ⟨L, g, hg, hfg, hL2, hgne, hgb⟩ := main_ind s₀ hfin.toFinset hZs _ f M (by linarith) hf hf0
    hbd (fun z hz h0 => hfin.mem_toFinset.mpr ⟨hz, h0⟩) rfl
  set n := ∑ x ∈ hfin.toFinset, analyticOrderNatAt f x with hn
  have hJ := jensen f s₀ M hM hf hf0 hbd hfin.toFinset hZs
  rw [← hn] at hJ
  have hfeq : f = fun z => (L.map (fun ρ => z - ρ)).prod * g z := funext hfg
  have hzero : ∀ ρ ∈ L, f ρ = 0 := by
    intro ρ hρ
    rw [hfg]
    apply mul_eq_zero_of_left
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨ρ, hρ, sub_self ρ⟩
  have hre : ∀ ρ ∈ L, ρ.re < z.re := fun ρ hρ => hleft ρ (mem_cb.mpr (hL2 ρ hρ)) (hzero ρ hρ)
  have hgs : g z ≠ 0 := by
    intro h
    apply hfz
    rw [hfg, h, mul_zero]
  have hgz : DifferentiableAt ℂ g z :=
    hg.differentiableAt (closedBall_mem_nhds_of_mem (cb_sub (by norm_num) (mem_cb.mpr hz54)))
  obtain ⟨-, -, hle⟩ := key g z hgz hgs L hre
  set K := Real.log M + n * Real.log 5 + 1 with hK
  have hK0 : 0 < K := by positivity
  have hEK : M * 5 ^ n ≤ Real.exp K := by
    rw [hK, Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
    have h5 : Real.exp (n * Real.log 5) = 5 ^ n := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    rw [h5]
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hp : 0 ≤ M * 5 ^ n := by positivity
    nlinarith
  have hgb' : ∀ w ∈ closedBall s₀ (5 / 4), ‖g w‖ ≤ Real.exp K * ‖g s₀‖ := by
    intro w hw
    have := hgb w (closedBall_subset_closedBall (by norm_num) hw)
    exact le_trans this (mul_le_mul_of_nonneg_right hEK (norm_nonneg _))
  have hg' := landau_zero_free g s₀ K hK0 hg hgne hgb' z hz
  have hfin2 : -(logDeriv f z).re ≤ 144 * K := by
    rw [logDeriv_apply, ← Complex.neg_re]
    rw [hfeq]
    exact le_trans hle hg'
  have hn' : (n : ℝ) * Real.log 5 ≤ Real.log M / c0 * Real.log 5 :=
    mul_le_mul_of_nonneg_right hJ hl5.le
  have hdiv : Real.log M / c0 * Real.log 5 = Real.log M * (Real.log 5 / c0) := by ring
  calc -(logDeriv f z).re ≤ 144 * K := hfin2
    _ = 144 * (Real.log M + n * Real.log 5) + 144 := by rw [hK]; ring
    _ ≤ 144 * (Real.log M + Real.log M * (Real.log 5 / c0)) + 144 := by nlinarith
    _ = (144 * (1 + Real.log 5 / c0) + 144) * Real.log M + 144 -
          144 * Real.log M := by ring
    _ ≤ (144 * (1 + Real.log 5 / c0) + 144) * Real.log M + (144 * (1 + Real.log 5 / c0) + 144) := by
        have : 0 ≤ Real.log 5 / c0 := by positivity
        nlinarith

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B1

theorem OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b1sol : OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB.H1 :=
  OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B1.landau
end

section
-- Credit: @bigdegenenergy
-- The Abel-summation continuation of Dirichlet L-functions below is reused from
-- the merged proof proofs/Erdos997.erdos_997.variants.irrational.lean (@Kay0k1),
-- adapted from OpenAI OAI.NumberTheory.PrimeGaps under Apache 2.0.

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2
open Finset (mem_filter sum_congr sum_le_sum mul_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_filter sum_const prod_congr mem_sigma sum_comm sum_add_distrib mem_map prod_nonneg sum_sub_distrib sum_eq_zero sum_image mul_prod_erase prod_filter card_univ filter_subset prod_eq_zero prod_pos prod_insert sum_subset prod_const prod_mul_distrib prod_pow prod_le_prod mem_powerset prod_map sum_div abs_sum_le_sum_abs sum_range_succ card_range sum_eq_single sum_union sum_nbij' erase_eq_of_notMem sum_insert prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_univ → mem_univF, mem_range → mem_rangeF, mem_erase → mem_eraseF, mem_image → mem_imageF, card_le_card → card_le_cardF, mem_Ico → mem_IcoF, mem_insert → mem_insertF, disjoint_left → disjoint_leftF, Ico → IcoF, mem_union → mem_unionF, mem_insert_self → mem_insert_selfF, nonempty_iff_ne_empty → nonempty_iff_ne_emptyF, mem_product → mem_productF, mem_insert_of_mem → mem_insert_of_memF, mem_singleton → mem_singletonF, Icc → IccF, Ioc → IocF, range → rangeF, univ → univF, mem_Icc → memIccF, mem_Ioc → memIocF
open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_nonneg rpow_one log_le_log sq_sqrt rpow_neg sqrt_nonneg one_le_rpow mul_rpow rpow_pos_of_pos rpow_natCast sqrt_eq_rpow rpow_le_rpow sqrt_le_sqrt rpow_mul_natCast log_natCast_nonneg pi_pos rpow_mul rpow_le_rpow_of_nonpos rpow_def_of_pos rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming norm_eq_abs → norm_eq_absR, log_nonneg → log_nonnegR, log_pos → log_posR, log_pow → log_powR, log → realLog, sqrt → sqrtR
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg LSeriesSummable_mul mul_apply pmul_apply LSeries_mul')
open ArithmeticFunction renaming vonMangoldt → mangoldt, zeta → arithZeta
open Complex (norm_real re_le_norm ofReal_re ofReal_im mul_im sub_re mul_re I_re I_im abs_im_le_norm ofReal_natCast add_im ofReal_one norm_cpow_eq_rpow_re_of_pos ofReal_sub add_re real_smul neg_re continuous_ofReal ofReal_ne_zero)
open DirichletCharacter (differentiable_LFunction zetaMul_nonneg LFunctionTrivChar₁ LFunctionTrivChar LFunction_modOne_eq isMultiplicative_toArithmeticFunction zetaMul LFunction_apply_one_ne_zero)
open DirichletCharacter renaming LFunction → charL
open Nat (cast_nonneg floor_le mem_divisors totient_pos cast_mul nth cast_one cast_le lt_floor_add_one floor_mono ceil modEq_zero_iff_dvd cast_ne_zero cast_prod floor_natCast cast_zero mem_divisorsAntidiagonal le_ceil ModEq prime_of_mem_primeFactors totient primeFactors_prod cast_pow le_floor mem_primeFactors pos_of_dvd_of_pos le_floor_iff)
open Nat renaming cast_pos → cast_posN, pos_of_ne_zero → pos_of_ne_zeroN, zero_le → zero_leN, le_of_dvd → le_of_dvdN, add_le_add_right → add_le_add_rightN, div_le_self → div_le_selfN, le_succ → le_succN, mul_pos → mul_posN, cast_sub → cast_subN, mod_lt → mod_ltN, div_mul_cancel → div_mul_cancelN, one_le_iff_ne_zero → one_le_iff_ne_zeroN, sub_le → sub_leN, le_div_iff_mul_le → le_div_iff_mul_leN, add_sub_cancel → add_sub_cancelN, div_add_mod → div_add_modN
open Fintype (sum_prod_type)
open Fintype renaming prod_sum → prod_sumT, sum_equiv → sum_equivT
open Function (update Injective update_of_ne)
open Metric (closedBall mem_closedBall ball closedBall_subset_closedBall)
open _root_ renaming mul_le_mul_of_nonneg_left → mulLeft_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulRight_le
open _root_ renaming div_le_div_of_nonneg_right → divRight_le
open _root_ renaming div_le_div_of_nonneg_left → divLeft_le
abbrev DCh (q : ℕ) := DirichletCharacter ℂ q
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped ComplexConjugate
open Complex Filter Topology Set MeasureTheory Asymptotics
noncomputable def discrTail (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ :=
 ∫ t in Ioi u, A t*(t:ℂ)^(-(s+1))
lemma discrTail_integrable {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   IntegrableOn (fun t => A t*(t:ℂ)^(-(s+1))) (Ioi u):= by
 have hp:(-(s+1)).re < -1:= by simp only [neg_re,add_re,one_re]; linarith
 have hi:= (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:= (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul, norm_eq_absR, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
 exact mulRight_le (hbound t ht) (norm_nonneg _)
lemma discrTail_norm_le {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (_hD:0 ≤ D)
   (_hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖discrTail A u s‖ ≤ D*u^(-s.re)/s.re:= by
 have hi:= (integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu).const_mul D
 calc
   _ ≤ ∫ t in Ioi u, D*t^(-s.re-1):= by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
     simp only [neg_re,add_re,one_re,neg_add_rev]
     have he:-1+-s.re = -s.re-1:= by ring
     rw [he]
     exact mulRight_le (hbound t ht) (rpow_nonneg (hu.trans ht).le _)
   _ = _:= by
     rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu]
     ring_nf
lemma discrTail_eq_mellin {A:ℝ → ℂ} {u:ℝ} (hu:0 ≤ u) (s:ℂ) :
   discrTail A u s = mellin ((Ioi u).indicator A) (-s):= by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u ∩ Ioi 0 = Ioi u:= Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
 rw [he]
 unfold discrTail
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [mul_comm]
 congr 2
 ring
lemma discrTail_diffAt {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (discrTail A u) s:= by
 let B:= (Ioi u).indicator A
 have hm:Measurable B:= hA.indicator measurableSet_Ioi
 have hb:∀ t, ‖B t‖ ≤ D:= by
   intro t
   by_cases ht:u < t
   · simpa [B,ht] using hbound t ht
   · simpa [B,ht] using hD
 have hloc:LocallyIntegrableOn B (Ioi 0) :=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have htop:B =O[atTop] (fun t:ℝ => t^(-(0:ℝ))):= by
   refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
   intro t
   simpa using hb t
 have hbot:B =O[𝓝[>] 0] (fun t:ℝ => t^(-(-s.re-1))):= by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:= mellin_differentiableAt_of_isBigO_rpow hloc htop
   (by simpa using hs:(-s).re < 0) hbot (by simp:-s.re-1 < (-s).re)
 have he:discrTail A u = fun z => mellin B (-z):= funext (discrTail_eq_mellin hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma periodic_sum_norm_le {f:ℕ → ℂ} {q:ℕ} (hq:0 < q)
   (hp:∀ n, f (q+n) = f n) (hz:∑ n ∈ range q, f n = 0)
   (hb:∀ n, ‖f n‖ ≤ 1) (N:ℕ):‖∑ n ∈ range N, f n‖ ≤ q:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N < q
   · calc
       _ ≤ ∑ n ∈ range N, ‖f n‖:= norm_sum_le _ _
       _ ≤ ∑ _n ∈ range N, (1:ℝ):= sum_le_sum (fun n _ => hb n)
       _ = N:= by simp
       _ ≤ q:= by exact_mod_cast hN.le
   · have he:q+(N-q) = N:= Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he, sum_range_add, hz, zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma char_sum_range_zero {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1):∑ n ∈ range q, χ (n:ZMod q) = 0:= by
 rw [←Fin.sum_univ_eq_sum_range]
 have he:= (ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero => exact (NeZero.ne 0 rfl).elim
 | succ q =>
   have hz:= he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
   change (∑ i:Fin (q+1), χ i) = 0 at hz
   calc
     _ = ∑ i:Fin (q+1), χ (i:Fin (q+1)):= by
       apply sum_congr rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _ = 0:= hz
lemma char_sum_Icc_norm_le {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1) (N:ℕ):‖∑ n ∈ Icc 1 N, χ (n:ZMod q)‖ ≤ q+1:= by
 have hr:= periodic_sum_norm_le (NeZero.pos q)
   (f:= fun n => χ (n:ZMod q)) (by intro n; simp)
   (char_sum_range_zero hχ) (fun n => χ.norm_le_one _) (N+1)
 have he:∑ n ∈ range (N+1), χ (n:ZMod q) =
     χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q):= by
   rw [Nat.range_succ_eq_Icc_zero, ←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
   simp
 rw [he] at hr
 calc
   _ = ‖(χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q))-χ 0‖:= by congr 1; ring
   _ ≤ ‖χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q)‖+‖χ 0‖:= norm_sub_le _ _
   _ ≤ q+1:= add_le_add hr (χ.norm_le_one _)
noncomputable def discr (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ :=
 (∑ n ∈ Icc 1 ⌊t⌋₊, f n)-c*t
lemma measurable_seriesDiscr (f:ℕ → ℂ) (c:ℂ) :
   Measurable (discr f c):= by
 exact ((measurable_of_countable (fun N:ℕ => ∑ n ∈ Icc 1 N, f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)
noncomputable def regSeries (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ :=
 c+s*discrTail (discr f c) 1 s
lemma regularSeries_diffAt {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖discr f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (regSeries f c) s:= by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (discrTail_diffAt zero_lt_one hD (measurable_seriesDiscr f c) hb hs))
lemma regularSeries_eq_LSeries_sub {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n, ‖f n‖ ≤ 1) (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖discr f c t‖ ≤ D) {s:ℂ} (hs:1 < s.re) :
   regSeries f c s = LSeries f s-c/(s-1):= by
 have hO:(fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)):= by
   refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
   simp only [rpow_one, one_mul, norm_eq_absR]
   rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
   calc
     _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ):= sum_le_sum (fun n _ => hf n)
     _ ≤ |(n:ℝ)|:= by simp
 rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
 have hiA:= discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb
   (zero_lt_one.trans hs)
 have hi:= integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1 < t) :
     (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) =
     discr f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):= by
   have ht0:(t:ℂ) ≠ 0:= by exact_mod_cast (zero_lt_one.trans ht).ne'
   have ht1:(t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):= by
     nth_rw 1 [←Complex.cpow_one (t:ℂ)]
     rw [←Complex.cpow_add _ _ ht0]
     congr 1
     ring
   dsimp [discr]
   rw [sub_mul, mul_assoc c, ht1]
   ring
 have hs0:s-1 ≠ 0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hv:∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1):= by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
   simp only [ofReal_one, one_cpow]
   have he:-s+1 = -(s-1):= by ring
   rw [he, neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add hiA (hi.const_mul c), integral_const_mul, hv]
 dsimp [regSeries,discrTail]
 field_simp [hs0]
 ring
noncomputable def posCoeffs (f:ℕ → ℂ) (n:ℕ):ℂ:= if n = 0 then 0 else f n
lemma positiveCoeffs_zero (f:ℕ → ℂ):posCoeffs f 0 = 0:= by simp [posCoeffs]
lemma positiveCoeffs_norm_le {f:ℕ → ℂ} (hf:∀ n, ‖f n‖ ≤ 1) (n:ℕ) :
   ‖posCoeffs f n‖ ≤ 1:= by
 by_cases hn:n=0 <;> simp [posCoeffs,hn,hf]
lemma sum_positiveCoeffs (f:ℕ → ℂ) (N:ℕ) :
   ∑ n ∈ Icc 1 N, posCoeffs f n = ∑ n ∈ Icc 1 N, f n:= by
 apply sum_congr rfl
 intro n hn
 simp [posCoeffs,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma LSeries_positiveCoeffs (f:ℕ → ℂ) (s:ℂ) :
   LSeries (posCoeffs f) s = LSeries f s:= by
 apply LSeries_congr
 intro n hn
 simp [posCoeffs,hn]
lemma discr_char_bound {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1) (t:ℝ) :
   ‖discr (posCoeffs (fun n => χ (n:ZMod q))) 0 t‖ ≤ q+1:= by
 simpa [discr,sum_positiveCoeffs] using char_sum_Icc_norm_le hχ ⌊t⌋₊
lemma discr_const_bound {t:ℝ} (ht:1 ≤ t) :
   ‖discr (posCoeffs (fun _ => 1)) 1 t‖ ≤ 1:= by
 simp only [discr,sum_positiveCoeffs,sum_const,nsmul_eq_mul,
   mul_one,Nat.card_Icc,add_sub_cancelN,one_mul]
 rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR]
 have ht0:= (show (0:ℝ) ≤ t by linarith)
 rw [abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
 have:= lt_floor_add_one t
 linarith
lemma regularSeries_char_eq {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1) {s:ℂ} (hs:0 < s.re) :
   regSeries (posCoeffs (fun n => χ (n:ZMod q))) 0 s = χ.LFunction s:= by
 let f:= posCoeffs (fun n => χ (n:ZMod q))
 have hfrac:AnalyticOnNhd ℂ (regSeries f 0) {s:ℂ | 0 < s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (regularSeries_diffAt (by positivity:(0:ℝ) ≤ q+1)
     (fun t _ => discr_char_bound hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0 < s.re} :=
   fun s _ => (differentiable_LFunction hχ).analyticAt s
 have he:regSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   rw [regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (fun n => χ.norm_le_one _))
     (by positivity:(0:ℝ) ≤ q+1) (fun t _ => discr_char_bound hχ t) hz]
   simp only [zero_div,sub_zero]
   rw [LSeries_positiveCoeffs,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma regularSeries_norm_simple {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖discr f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖regSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re:= by
 have h:= discrTail_norm_le zero_lt_one hD (measurable_seriesDiscr f c) hb hs
 simp only [Real.one_rpow,mul_one] at h
 calc
   _ ≤ ‖c‖+‖s*discrTail (discr f c) 1 s‖:= norm_add_le _ _
   _ ≤ ‖c‖+‖s‖*(D/s.re):= by rw [norm_mul]; gcongr
   _ = _:= by ring
end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2

open OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2 in
theorem OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b2sol : OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB.H2 := by
  refine ⟨8, by norm_num, ?_⟩
  intro d _ hd χ hχ w hw1 hw2
  have hp : 0 < w.re := by linarith
  have hb := regularSeries_norm_simple (f := posCoeffs (fun n => χ (n : ZMod d))) (c := 0)
    (D := (d : ℝ) + 1) (by positivity) (fun t _ => discr_char_bound hχ t) hp
  rw [regularSeries_char_eq hχ hp] at hb
  simp only [norm_zero, zero_add] at hb
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_pos hp] at hn
  have hi : 0 ≤ |w.im| := abs_nonneg _
  refine hb.trans ?_
  rw [div_le_iff₀ hp]
  have h1 : ‖w‖ * ((d : ℝ) + 1) ≤ (4 + |w.im|) * ((d : ℝ) + 1) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have h2 : (4 + |w.im|) * ((d : ℝ) + 1) ≤ 4 * ((d : ℝ) * (|w.im| + 2)) := by
    nlinarith
  have h3 : 4 * ((d : ℝ) * (|w.im| + 2)) ≤ 8 * ((d : ℝ) * (|w.im| + 2)) * w.re := by
    have : 0 ≤ (d : ℝ) * (|w.im| + 2) := by positivity
    nlinarith
  linarith
end

section
-- Credit: @bigdegenenergy

-- Lower bound |L(2 + i t, χ)| ≥ 1/2 from L(s, χ) · L(s, χ μ) = 1 and
-- |L(s, χ μ)| ≤ ζ(2) = π² / 6 < 2.

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B3

open Complex LSeries

lemma norm_LSeries_le_zeta_two (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (s : ℂ) (hs : s.re = 2) :
    ‖LSeries f s‖ ≤ Real.pi ^ 2 / 6 := by
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  have hsum : Summable (fun n => ‖LSeries.term f s n‖) :=
    (LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => hf n) hs1).norm
  have hterm : ∀ n : ℕ, ‖LSeries.term f s n‖ ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    rw [LSeries.norm_term_eq, hs]
    split_ifs with hn
    · subst hn; simp
    · have hpos : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ) := by
        have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        positivity
      rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 by exact_mod_cast Real.rpow_natCast (n : ℝ) 2] at hpos ⊢
      exact div_le_div_of_nonneg_right (hf n) hpos.le
  calc ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := hsum.tsum_le_tsum hterm hasSum_zeta_two.summable
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq

lemma half_le_of_mul_eq_one {a b : ℂ} (h : a * b = 1) (hb : ‖b‖ ≤ Real.pi ^ 2 / 6) :
    1 / 2 ≤ ‖a‖ := by
  have hn := congrArg norm h
  rw [norm_mul, norm_one] at hn
  have hpi : Real.pi ^ 2 / 6 < 2 := by
    have := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  by_contra hlt
  push Not at hlt
  have : ‖a‖ * ‖b‖ < 1 := by
    calc ‖a‖ * ‖b‖ ≤ ‖a‖ * 2 := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < 1 := by linarith
  linarith

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B3

open Complex LSeries

theorem OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b3sol : OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB.H3 := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro d _ χ t
  have hre : ((2 : ℂ) + (t : ℂ) * Complex.I).re = 2 := by simp
  have hs : 1 < ((2 : ℂ) + (t : ℂ) * Complex.I).re := by rw [hre]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  refine OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B3.half_le_of_mul_eq_one
    (DirichletCharacter.LSeries.mul_mu_eq_one χ hs)
    (OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B3.norm_LSeries_le_zeta_two _ (fun n => ?_) _ hre)
  simp only [Pi.mul_apply, norm_mul]
  refine mul_le_one₀ (χ.norm_le_one n) (norm_nonneg _) ?_
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one
end

section
-- Credit: @bigdegenenergy

/-
Landau bound with the term of one zero, from the zero-free Landau lemma.
H1, H2, H3 are the same three statements as in the sibling reduction of the
zero-free bound: H1 is Landau's lemma (Jensen + Borel-Caratheodory) for any
holomorphic function on a closed disc, H2 is the growth bound
|L(w, χ)| ≤ B d (|Im w| + 2) for 1/2 ≤ Re w ≤ 4, and H3 is the lower bound
|L(2 + i t, χ)| ≥ c. The main theorem divides out the zero: it applies H1 to
g = dslope L ρ = L(w) / (w - ρ), with the maximum modulus principle on the
disc of radius 1/4 around ρ. Then -Re L'/L = -Re 1/(z - ρ) - Re g'/g.
-/

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RC

open Filter Real Complex
open scoped Topology BigOperators

-- Landau's lemma on a fixed configuration of discs.
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ), 1 ≤ M →
      DifferentiableOn ℂ f (Metric.closedBall s₀ (3 / 2)) → f s₀ ≠ 0 →
      (∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖f w‖ ≤ M * ‖f s₀‖) →
      ∀ z ∈ Metric.closedBall s₀ 1,
        (∀ ρ ∈ Metric.closedBall s₀ (5 / 4), f ρ = 0 → ρ.re < z.re) →
        -(logDeriv f z).re ≤ A * Real.log M + A

-- Polynomial growth of nonprincipal L-functions in 1/2 ≤ Re w ≤ 4.
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 4 →
        ‖χ.LFunction w‖ ≤ B * ((d : ℝ) * (|w.im| + 2))

-- Uniform lower bound on the line Re s = 2.
def H3 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ),
      c ≤ ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖

lemma re_im_of_mem {t r : ℝ} {w : ℂ}
    (hw : w ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) r) :
    |w.re - 2| ≤ r ∧ |w.im - t| ≤ r := by
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  have h1 := Complex.abs_re_le_norm (w - ((2 : ℂ) + (t : ℂ) * Complex.I))
  have h2 := Complex.abs_im_le_norm (w - ((2 : ℂ) + (t : ℂ) * Complex.I))
  simp at h1 h2
  exact ⟨by linarith, by linarith⟩

theorem main : H1 → H2 → H3 →
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RA.H2 := by
  rintro ⟨A, hA, hL⟩ ⟨B, hB, hG⟩ ⟨c, hc, hlow⟩
  set K : ℝ := 2 * B / c + 1 with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * B / c := by positivity
    linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine ⟨A * (Real.log 5 + Real.log K + 2), by positivity, ?_⟩
  intro d _ hd χ hχ ρ hβ1 hβ2 hρ σ hσ1 hσ2
  have hρeq : ρ = (ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I := (Complex.re_add_im ρ).symm
  set t : ℝ := ρ.im with ht
  set s₀ : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs₀
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
  set Lg : ℝ := Real.log ((d : ℝ) * (|t| + 2)) with hLg
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN4 : (4 : ℝ) ≤ (d : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t]
  have hLg1 : 1 ≤ Lg := by
    rw [hLg, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set M : ℝ := K * ((d : ℝ) * (|t| + 2)) with hM
  have hM1 : 1 ≤ M := by nlinarith
  have hfdiff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  have hc0 : c ≤ ‖χ.LFunction s₀‖ := hlow d χ t
  have hs₀ne : χ.LFunction s₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc0
    linarith
  -- growth of L on the disc of radius 3/2 (as in the zero-free case)
  have hbound : ∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖χ.LFunction w‖ ≤ M * ‖χ.LFunction s₀‖ := by
    intro w hw
    obtain ⟨hre, him⟩ := re_im_of_mem hw
    rw [abs_le] at hre him
    have hwre1 : 1 / 2 ≤ w.re := by linarith
    have hwre2 : w.re ≤ 4 := by linarith
    have hg := hG d hd χ hχ w hwre1 hwre2
    have hwim : |w.im| + 2 ≤ 2 * (|t| + 2) := by
      have : |w.im| ≤ |t| + 3 / 2 := by
        rw [abs_le]
        constructor <;> cases abs_cases t <;> linarith
      linarith [abs_nonneg t]
    have hstep : B * ((d : ℝ) * (|w.im| + 2)) ≤ 2 * B * ((d : ℝ) * (|t| + 2)) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
      have h := mul_le_mul_of_nonneg_left hwim (mul_nonneg hB.le hd0)
      linarith [h]
    have hKc : 2 * B ≤ K * c := by
      rw [hKdef, add_mul, div_mul_cancel₀ _ hc.ne']
      linarith
    have hN0 : 0 ≤ (d : ℝ) * (|t| + 2) := by linarith
    have hM' : 2 * B * ((d : ℝ) * (|t| + 2)) ≤ M * ‖χ.LFunction s₀‖ := by
      rw [hM]
      have h1 : 2 * B * ((d : ℝ) * (|t| + 2)) ≤ K * c * ((d : ℝ) * (|t| + 2)) :=
        mul_le_mul_of_nonneg_right hKc hN0
      have h2 : K * c * ((d : ℝ) * (|t| + 2)) ≤ K * ((d : ℝ) * (|t| + 2)) * ‖χ.LFunction s₀‖ := by
        have hKN : 0 ≤ K * ((d : ℝ) * (|t| + 2)) := by positivity
        nlinarith
      linarith
    linarith
  -- divide out the zero ρ
  set g : ℂ → ℂ := dslope χ.LFunction ρ with hgdef
  have hgdiff : Differentiable ℂ g := by
    have h := (differentiableOn_dslope (c := ρ) (f := χ.LFunction) Filter.univ_mem).2
      hfdiff.differentiableOn
    exact differentiableOn_univ.1 h
  have hfg : ∀ w, χ.LFunction w = (w - ρ) * g w := by
    intro w
    have h := sub_smul_dslope χ.LFunction ρ w
    rw [smul_eq_mul, hρ, sub_zero] at h
    exact h.symm
  have hs0r : s₀ - ρ = ((2 - ρ.re : ℝ) : ℂ) := by
    rw [hs₀]
    conv_lhs => rw [hρeq]
    push_cast
    ring
  have hzr : z - ρ = ((σ - ρ.re : ℝ) : ℂ) := by
    rw [hz]
    conv_lhs => rw [hρeq]
    push_cast
    ring
  have hzre : z.re = σ := by rw [hz]; simp
  have hns0 : ‖s₀ - ρ‖ = 2 - ρ.re := by
    rw [hs0r, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hfs0 : ‖χ.LFunction s₀‖ = (2 - ρ.re) * ‖g s₀‖ := by
    rw [hfg s₀, norm_mul, hns0]
  have hgs0ne : g s₀ ≠ 0 := by
    intro h
    apply hs₀ne
    rw [hfg s₀, h, mul_zero]
  have hgs0pos : 0 < ‖g s₀‖ := norm_pos_iff.2 hgs0ne
  have hfar : ∀ w ∈ Metric.closedBall s₀ (3 / 2), 1 / 4 ≤ ‖w - ρ‖ →
      ‖g w‖ ≤ (5 * M) * ‖g s₀‖ := by
    intro w hw hwρ
    have h1 := hbound w hw
    rw [hfg w, norm_mul, hfs0] at h1
    have hgw0 : 0 ≤ ‖g w‖ := norm_nonneg _
    have h2 : (1 / 4) * ‖g w‖ ≤ M * ((2 - ρ.re) * ‖g s₀‖) := by
      have := mul_le_mul_of_nonneg_right hwρ hgw0
      linarith
    have h3 : M * ((2 - ρ.re) * ‖g s₀‖) ≤ M * ((9 / 8) * ‖g s₀‖) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply mul_le_mul_of_nonneg_right _ hgs0pos.le
      linarith
    nlinarith
  have hgbound : ∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖g w‖ ≤ (5 * M) * ‖g s₀‖ := by
    intro w hw
    by_cases hwρ : 1 / 4 ≤ ‖w - ρ‖
    · exact hfar w hw hwρ
    · push Not at hwρ
      have hwb : w ∈ closure (Metric.ball ρ (1 / 4)) := by
        apply subset_closure
        rw [Metric.mem_ball, dist_eq_norm]
        exact hwρ
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        hgdiff.diffContOnCl ?_ hwb
      intro x hx
      rw [frontier_ball ρ (by norm_num : (1 / 4 : ℝ) ≠ 0), mem_sphere_iff_norm] at hx
      apply hfar x _ hx.ge
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖x - s₀‖ = ‖(x - ρ) - (s₀ - ρ)‖ := by ring_nf
        _ ≤ ‖x - ρ‖ + ‖s₀ - ρ‖ := norm_sub_le _ _
        _ ≤ 3 / 2 := by rw [hx, hns0]; linarith
  have h5M1 : 1 ≤ 5 * M := by linarith
  have hzmem : z ∈ Metric.closedBall s₀ 1 := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have : z - s₀ = ((σ - 2 : ℝ) : ℂ) := by
      rw [hz, hs₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hzeros : ∀ w ∈ Metric.closedBall s₀ (5 / 4), g w = 0 → w.re < z.re := by
    intro w _ hw
    rw [hzre]
    by_cases hwρ : w = ρ
    · rw [hwρ]; linarith
    · have hfw : χ.LFunction w = 0 := by rw [hfg w, hw, mul_zero]
      by_contra hge
      push Not at hge
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
        (by linarith) hfw
  have key := hL g s₀ (5 * M) h5M1 hgdiff.differentiableOn hgs0ne hgbound z hzmem hzeros
  -- logarithmic derivative of L = (w - ρ) * g
  have hzρ : z - ρ ≠ 0 := by
    rw [hzr]
    exact_mod_cast (by linarith : σ - ρ.re ≠ 0)
  have hfz : χ.LFunction z ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by rw [hzre]; linarith)
  have hgz : g z ≠ 0 := by
    intro h
    apply hfz
    rw [hfg z, h, mul_zero]
  have hfeq : χ.LFunction = fun w => (w - ρ) * g w := funext hfg
  have hld : logDeriv χ.LFunction z = 1 / (z - ρ) + logDeriv g z := by
    rw [hfeq, logDeriv_mul (f := fun w => w - ρ) z hzρ hgz
      ((differentiableAt_id).sub_const ρ) (hgdiff z)]
    congr 1
    rw [logDeriv_apply]
    simp
  have hre1 : (1 / (z - ρ)).re = 1 / (σ - ρ.re) := by
    rw [hzr, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have hlogM : Real.log (5 * M) = Real.log 5 + Real.log K + Lg := by
    rw [hM, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by linarith) (by linarith)]
    ring
  rw [hld, Complex.add_re, hre1]
  have hfin : A * Real.log (5 * M) + A ≤ A * (Real.log 5 + Real.log K + 2) * Lg := by
    rw [hlogM]
    have : 0 ≤ A * (Real.log 5 + Real.log K + 1) := by positivity
    nlinarith
  linarith

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RC
end
section
-- Credit: @bigdegenenergy

-- Pole bound for the log derivative of zeta via the entire function (s - 1) zeta (s).

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Z

open Complex Filter Set
open scoped Topology

lemma zetaReg_eq {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
  simp [DirichletCharacter.LFunctionTrivChar₁, hs, DirichletCharacter.LFunction_modOne_eq]

lemma logDeriv_zetaReg {s : ℂ} (hs : 1 < s.re) :
    logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) s = (s - 1)⁻¹ + logDeriv riemannZeta s := by
  have hne : s ≠ 1 := by intro h; simp [h] at hs
  have he : (DirichletCharacter.LFunctionTrivChar₁ 1) =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z :=
    (eventually_ne_nhds hne).mono fun _ hz => zetaReg_eq hz
  rw [logDeriv_apply, he.deriv_eq, he.eq_of_nhds, ← logDeriv_apply, logDeriv_mul]
  · simp [logDeriv_apply, one_div]
  · exact sub_ne_zero.mpr hne
  · exact riemannZeta_ne_zero_of_one_lt_re hs
  · fun_prop
  · exact differentiableAt_riemannZeta hne

lemma zetaReg_ne_zero (x : ℝ) (hx : 1 ≤ x) :
    DirichletCharacter.LFunctionTrivChar₁ 1 (x : ℂ) ≠ 0 := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h]; simp
  · have hne : (x : ℂ) ≠ 1 := by
      intro h'; have := congrArg Complex.re h'; simp at this; linarith
    rw [zetaReg_eq hne]
    refine mul_ne_zero (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_lt_re ?_)
    simpa using h

theorem h3_proof : OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RA.H3 := by
  set g := DirichletCharacter.LFunctionTrivChar₁ 1 with hg
  have hgd : Differentiable ℂ g := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hga : AnalyticOnNhd ℂ g univ := hgd.differentiableOn.analyticOnNhd isOpen_univ
  have hgd' : Continuous (deriv g) := by
    have := hga.deriv
    exact continuous_iff_continuousAt.mpr fun z => (this z (mem_univ z)).continuousAt
  have hcont : ContinuousOn (fun x : ℝ => (logDeriv g (x : ℂ)).re) (Icc 1 2) := by
    intro x hx
    have hx1 : 1 ≤ x := hx.1
    apply ContinuousAt.continuousWithinAt
    apply Complex.continuous_re.continuousAt.comp
    simp only [logDeriv_apply]
    apply ContinuousAt.div
    · exact (hgd'.comp Complex.continuous_ofReal).continuousAt
    · exact (hgd.continuous.comp Complex.continuous_ofReal).continuousAt
    · exact zetaReg_ne_zero x hx1
  obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro σ hσ1 hσ2
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ1
  have hL := logDeriv_zetaReg hs
  have hb := hC σ ⟨hσ1.le, hσ2⟩
  rw [Real.norm_eq_abs] at hb
  have hz : logDeriv riemannZeta (σ : ℂ) = logDeriv g (σ : ℂ) - ((σ : ℂ) - 1)⁻¹ := by
    rw [hL]; ring
  rw [hz, Complex.sub_re]
  have hinv : (((σ : ℂ) - 1)⁻¹).re = 1 / (σ - 1) := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_inv,
      Complex.ofReal_re, one_div]
  rw [hinv]
  have := neg_abs_le ((logDeriv g (σ : ℂ)).re)
  have := le_max_left C 0
  linarith

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Z

theorem OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.zsol : OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RA.H3 :=
  OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Z.h3_proof
end

section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Mertens

open Complex LSeries

lemma neg_logDeriv_L {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv χ.LFunction s) = LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have heq : χ.LFunction =ᶠ[nhds s] LSeries (fun n => χ n) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z | 1 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs, fun z hz => ?_⟩
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds, ← neg_div, ← h]
  rfl

lemma neg_logDeriv_zeta {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv riemannZeta s) = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  rw [logDeriv_apply, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

lemma quad_nonneg (z : ℂ) (hz : ‖z‖ ≤ 1) : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have h1 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    have : ‖z‖ ^ 2 ≤ 1 := by
      have := norm_nonneg z
      nlinarith
    nlinarith
  have h2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [pow_two, Complex.mul_re]; ring
  rw [h2]
  nlinarith [sq_nonneg (1 + z.re)]

lemma term_nonneg {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + 4 * (term (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I) n).re
      + (term (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [term_zero]
  have hn0 : n ≠ 0 := hn.ne'
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [term_of_ne_zero hn0, term_of_ne_zero hn0, term_of_ne_zero hn0]
  set lam : ℝ := ArithmeticFunction.vonMangoldt n with hlam
  have hlam0 : 0 ≤ lam := ArithmeticFunction.vonMangoldt_nonneg
  set E : ℂ := (n : ℂ) ^ ((t : ℂ) * Complex.I) with hE
  have hEn : ‖E‖ = 1 := by
    rw [hE, norm_natCast_cpow_of_pos hn]; simp
  have hE0 : E ≠ 0 := by intro h; rw [h] at hEn; simp at hEn
  set p : ℝ := (n : ℝ) ^ σ with hp
  have hppos : 0 < p := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) σ
  have hP : (n : ℂ) ^ (σ : ℂ) = (p : ℂ) := by
    rw [hp, Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp
  have h1 : (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) = (p : ℂ) * E := by
    rw [Complex.cpow_add _ _ hnc, hP]
  have h2 : (n : ℂ) ^ ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) = (p : ℂ) * E ^ 2 := by
    rw [Complex.cpow_add _ _ hnc, hP, hE, ← Complex.cpow_nat_mul]
    congr 2
    push_cast; ring
  rw [h1, h2, hP, MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0)]
  set z : ℂ := χ n * E⁻¹ with hz
  have hzn : ‖z‖ ≤ 1 := by
    rw [hz, norm_mul, norm_inv, hEn, inv_one, mul_one]
    exact DirichletCharacter.norm_le_one χ _
  have hq := quad_nonneg z hzn
  have hk : (lam : ℂ) / (p : ℂ) = ((lam / p : ℝ) : ℂ) := by push_cast; ring
  have e1 : χ n * (lam : ℂ) / ((p : ℂ) * E) = ((lam / p : ℝ) : ℂ) * z := by
    rw [hz, ← hk]; field_simp
  have e2 : χ n ^ 2 * (lam : ℂ) / ((p : ℂ) * E ^ 2) = ((lam / p : ℝ) : ℂ) * z ^ 2 := by
    rw [hz, ← hk]; field_simp
  rw [e1, e2, ← hk.symm.trans rfl]
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hlp : 0 ≤ lam / p := div_nonneg hlam0 hppos.le
  nlinarith

theorem h4_proof : OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RA.H4 := by
  intro d _ χ σ t hσ
  have hs0 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hσ
  have hs2 : 1 < ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I).re := by simpa using hσ
  have eZ := neg_logDeriv_zeta hs0
  have e1 := neg_logDeriv_L χ hs1
  have e2 := neg_logDeriv_L (χ ^ 2) hs2
  have sZ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs0
  have s1 : LSeriesSummable (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
      ((σ : ℂ) + (t : ℂ) * Complex.I) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1
  have s2 : LSeriesSummable (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
      ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ ^ 2) hs2
  have rZ : -(logDeriv riemannZeta (σ : ℂ)).re =
      ∑' n, (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    rw [← Complex.neg_re, eZ, LSeries, Complex.re_tsum sZ]
  have r1 : -(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re =
      ∑' n, (term (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) n).re := by
    rw [← Complex.neg_re, e1, LSeries, Complex.re_tsum s1]
  have r2 : -(logDeriv (χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re =
      ∑' n, (term (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re := by
    rw [← Complex.neg_re, e2, LSeries, Complex.re_tsum s2]
  have sZr := (Complex.reCLM.summable sZ)
  have s1r := (Complex.reCLM.summable s1)
  have s2r := (Complex.reCLM.summable s2)
  simp only [Complex.reCLM_apply] at sZr s1r s2r
  have hsum : 0 ≤ ∑' n, (3 * (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + 4 * (term (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I) n).re
      + (term (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
          ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) n).re) :=
    tsum_nonneg (fun n => term_nonneg χ σ t n)
  rw [Summable.tsum_add ((sZr.mul_left 3).add (s1r.mul_left 4)) s2r,
    Summable.tsum_add (sZr.mul_left 3) (s1r.mul_left 4), tsum_mul_left, tsum_mul_left,
    ← rZ, ← r1, ← r2] at hsum
  linarith

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Mertens

end

section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.PrincipalPole

open Filter Real Complex LSeries Set
open scoped Topology BigOperators

lemma zetaReg_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Z.zetaReg_eq h1]
    refine mul_ne_zero (sub_ne_zero.mpr h1) ?_
    have hmod : (1 : DirichletCharacter ℂ 1).LFunction s = riemannZeta s := by
      simp [DirichletCharacter.LFunction_modOne_eq]
    rw [← hmod]
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ 1)
      (Or.inr h1) hs

lemma zetaReg_eq_one_add_regSeries {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s =
      1 + (s - 1) * OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regSeries (OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.posCoeffs (fun _ => 1)) 1 s := by
  let f := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.posCoeffs (fun _ => (1 : ℂ))
  have hdiff1 : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {z : ℂ | 0 < z.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hdiff2 : AnalyticOnNhd ℂ (fun z => 1 + (z - 1) * OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regSeries f 1 z) {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro z hz
    have hr := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regularSeries_diffAt (f := f) (c := 1) (D := 1) (by norm_num)
      (fun t ht => OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.discr_const_bound ht.le) hz
    exact ((differentiableAt_const 1).add
      ((differentiableAt_id.sub (differentiableAt_const 1)).mul hr)).differentiableWithinAt
  have heq : (DirichletCharacter.LFunctionTrivChar₁ 1) =ᶠ[𝓝 (2 : ℂ)]
      (fun z => 1 + (z - 1) * OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regSeries f 1 z) := by
    filter_upwards [(Complex.continuous_re.tendsto (2 : ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))] with z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
    have hzm1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Z.zetaReg_eq hz1, OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regularSeries_eq_LSeries_sub
      (OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.positiveCoeffs_norm_le (fun _ => by simp)) (by norm_num)
      (fun t ht => OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.discr_const_bound ht.le) hz,
      OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.LSeries_positiveCoeffs]
    have hL : LSeries (fun _ : ℕ => (1 : ℂ)) z = riemannZeta z := by
      have hmod : (1 : DirichletCharacter ℂ 1).LFunction z = riemannZeta z := by
        simp [DirichletCharacter.LFunction_modOne_eq]
      rw [← hmod, DirichletCharacter.LFunction_eq_LSeries _ hz]
      apply LSeries_congr
      intro n _
      exact (MulChar.one_apply (isUnit_of_subsingleton (n : ZMod 1))).symm
    rw [hL]
    field_simp [hzm1]
    ring
  exact hdiff1.eqOn_of_preconnected_of_eventuallyEq hdiff2 (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num) heq hs

lemma zeta_pole_bound :
    ∃ Cζ : ℝ, 0 < Cζ ∧ ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
      -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
        (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + Cζ * Real.log (|t| + 2) := by
  obtain ⟨A, hA, hL⟩ := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b1sol
  obtain ⟨c, hc, hlow⟩ := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b3sol
  set K : ℝ := 32 / c + 1 with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 32 / c := by positivity
    linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  refine ⟨A * (2 * Real.log K + 4), by positivity, ?_⟩
  intro σ t hσ1 hσ2
  set f := DirichletCharacter.LFunctionTrivChar₁ 1 with hfdef
  set s₀ : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs₀
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
  have hs₀ne1 : s₀ ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hs₀] at this
    simp at this
  have hmod : (1 : DirichletCharacter ℂ 1).LFunction s₀ = riemannZeta s₀ := by
    simp [DirichletCharacter.LFunction_modOne_eq]
  have hlow0 : c ≤ ‖riemannZeta s₀‖ := by
    rw [← hmod]
    exact hlow 1 1 t
  have hs₀sub : 1 ≤ ‖s₀ - 1‖ := by
    have h1 := Complex.abs_re_le_norm (s₀ - 1)
    have hre : (s₀ - 1).re = 1 := by rw [hs₀]; simp; norm_num
    rw [hre, abs_one] at h1
    exact h1
  have hfs₀_lb : c ≤ ‖f s₀‖ := by
    rw [hfdef, OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Z.zetaReg_eq hs₀ne1, norm_mul]
    calc c = 1 * c := (one_mul c).symm
      _ ≤ ‖s₀ - 1‖ * ‖riemannZeta s₀‖ := mul_le_mul hs₀sub hlow0 hc.le (norm_nonneg _)
  have hfs₀_ne : f s₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hfs₀_lb
    linarith
  set M : ℝ := K * (|t| + 2) ^ 2 with hMdef
  have ht2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hM1 : 1 ≤ M := by
    rw [hMdef]
    nlinarith
  have hbound : ∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖f w‖ ≤ M * ‖f s₀‖ := by
    intro w hw
    obtain ⟨hre, him⟩ := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB.re_im_of_mem hw
    rw [abs_le] at hre him
    have hwre_lo : 1 / 2 ≤ w.re := by linarith
    have hwre_hi : w.re ≤ 7 / 2 := by linarith
    have hwpos : 0 < w.re := by linarith
    have hwim : |w.im| ≤ |t| + 3 / 2 := by
      rw [abs_le]
      constructor <;> cases abs_cases t <;> linarith
    have hwnorm : ‖w‖ ≤ 3 * (|t| + 2) := by
      have h1 := Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_pos hwpos] at h1
      linarith
    have hreg := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regularSeries_norm_simple
      (f := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.posCoeffs (fun _ => 1)) (c := 1) (D := 1) (by norm_num)
      (fun u hu => OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.discr_const_bound hu.le) hwpos
    simp only [norm_one, mul_one] at hreg
    have hdiv : ‖w‖ / w.re ≤ 2 * ‖w‖ := by
      rw [div_le_iff₀ hwpos]
      nlinarith [norm_nonneg w]
    have hreg2 : ‖OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regSeries (OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.posCoeffs (fun _ => 1)) 1 w‖ ≤ 1 + 2 * ‖w‖ := by
      linarith
    have hw1 : ‖w - 1‖ ≤ ‖w‖ + 1 := by
      calc ‖w - 1‖ = ‖w + (-1)‖ := by ring_nf
        _ ≤ ‖w‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
        _ = ‖w‖ + 1 := by simp
    have hfw : ‖f w‖ ≤ 32 * (|t| + 2) ^ 2 := by
      rw [hfdef, zetaReg_eq_one_add_regSeries hwpos]
      calc ‖1 + (w - 1) * OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regSeries (OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.posCoeffs (fun _ => 1)) 1 w‖
          ≤ ‖(1 : ℂ)‖ + ‖(w - 1) * OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regSeries (OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.posCoeffs (fun _ => 1)) 1 w‖ :=
            norm_add_le _ _
        _ = 1 + ‖w - 1‖ * ‖OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.regSeries (OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.B2.posCoeffs (fun _ => 1)) 1 w‖ := by
            rw [norm_one, norm_mul]
        _ ≤ 1 + (‖w‖ + 1) * (1 + 2 * ‖w‖) := by
            gcongr
        _ ≤ 32 * (|t| + 2) ^ 2 := by
            nlinarith [norm_nonneg w]
    have hKc : 32 ≤ K * c := by
      rw [hKdef, add_mul, div_mul_cancel₀ _ hc.ne']
      linarith
    calc ‖f w‖ ≤ 32 * (|t| + 2) ^ 2 := hfw
      _ ≤ (K * c) * (|t| + 2) ^ 2 := mul_le_mul_of_nonneg_right hKc (by positivity)
      _ = M * c := by rw [hMdef]; ring
      _ ≤ M * ‖f s₀‖ := mul_le_mul_of_nonneg_left hfs₀_lb (by linarith)
  have hdiff : DifferentiableOn ℂ f (Metric.closedBall s₀ (3 / 2)) :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableOn
  have hzmem : z ∈ Metric.closedBall s₀ 1 := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have : z - s₀ = ((σ - 2 : ℝ) : ℂ) := by rw [hz, hs₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hzre : z.re = σ := by rw [hz]; simp
  have hzeros : ∀ ρ ∈ Metric.closedBall s₀ (5 / 4), f ρ = 0 → ρ.re < z.re := by
    intro ρ _ hρ
    rw [hzre]
    by_contra hge
    push Not at hge
    exact zetaReg_ne_zero_of_one_le_re (by linarith) hρ
  have key := hL f s₀ M hM1 hdiff hfs₀_ne hbound z hzmem hzeros
  have hzre1 : 1 < z.re := by rw [hzre]; exact hσ1
  have hld := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Z.logDeriv_zetaReg hzre1
  have hzeta_ld : logDeriv riemannZeta z = logDeriv f z - (z - 1)⁻¹ := by
    rw [hfdef, hld]; ring
  have hinv_re : ((z - 1)⁻¹).re = (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) := by
    have hz1 : z - 1 = ((σ - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      rw [hz]; push_cast; ring
    rw [hz1, Complex.inv_re, Complex.normSq_apply]
    simp
    ring
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (|t| + 2) := by
    have h1 : Real.log 2 ≤ Real.log (|t| + 2) := Real.log_le_log (by norm_num) ht2
    have h2 := Real.log_two_gt_d9
    linarith
  have hlogM : Real.log M = Real.log K + 2 * Real.log (|t| + 2) := by
    rw [hMdef, Real.log_mul (by linarith) (by positivity), Real.log_pow]
    push_cast; ring
  have hfin : A * Real.log M + A ≤ A * (2 * Real.log K + 4) * Real.log (|t| + 2) := by
    rw [hlogM]
    have h1 : Real.log K + 1 ≤ (2 * Real.log K + 2) * Real.log (|t| + 2) := by nlinarith
    have h2 : A * (Real.log K + 1) ≤ A * ((2 * Real.log K + 2) * Real.log (|t| + 2)) :=
      mul_le_mul_of_nonneg_left h1 hA.le
    linarith
  rw [hzeta_ld, Complex.sub_re, hinv_re]
  linarith

lemma sum_half_pow (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma neg_logDeriv_L_one {d : ℕ} [NeZero d] {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv (1 : DirichletCharacter ℂ d).LFunction s) =
      LSeries (fun n => (1 : DirichletCharacter ℂ d) n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have heq : (1 : DirichletCharacter ℂ d).LFunction =ᶠ[nhds s]
      LSeries (fun n => (1 : DirichletCharacter ℂ d) n) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z | 1 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs, fun z hz => ?_⟩
    exact DirichletCharacter.LFunction_eq_LSeries _ hz
  have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq (1 : DirichletCharacter ℂ d) hs
  rw [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds, ← neg_div, ← h]
  rfl

lemma principal_sub_zeta_le (d : ℕ) [NeZero d] (σ t : ℝ) (hσ : 1 < σ) :
    -(logDeriv (1 : DirichletCharacter ℂ d).LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
      -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re + Real.log (d : ℝ) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hs : 1 < s.re := by simp [hsdef, hσ]
  have sZ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have s1 : LSeriesSummable
      (fun n => (1 : DirichletCharacter ℂ d) n * (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt _ hs
  have sZr := Complex.reCLM.summable sZ
  have s1r := Complex.reCLM.summable s1
  simp only [Complex.reCLM_apply] at sZr s1r
  have rZ : -(logDeriv riemannZeta s).re =
      ∑' n, (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n).re := by
    rw [← Complex.neg_re, logDeriv_apply, ← neg_div,
      ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
      LSeries, Complex.re_tsum sZ]
  have r1 : -(logDeriv (1 : DirichletCharacter ℂ d).LFunction s).re =
      ∑' n, (term (fun n => (1 : DirichletCharacter ℂ d) n * (ArithmeticFunction.vonMangoldt n : ℂ)) s n).re := by
    rw [← Complex.neg_re, neg_logDeriv_L_one hs, LSeries, Complex.re_tsum s1]
  let a : ℕ → ℝ := fun n =>
    (term (fun n => (1 : DirichletCharacter ℂ d) n * (ArithmeticFunction.vonMangoldt n : ℂ)) s n).re -
    (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n).re
  have ha_sum : Summable a := s1r.sub sZr
  have hdiff : -(logDeriv (1 : DirichletCharacter ℂ d).LFunction s).re -
      (-(logDeriv riemannZeta s).re) = ∑' n, a n := by
    rw [r1, rZ, ← Summable.tsum_sub s1r sZr]
  suffices htsum : ∑' n, a n ≤ Real.log (d : ℝ) by linarith
  refine le_of_tendsto ha_sum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun N => ?_)
  let S := (Finset.range N).filter (fun n => 0 < n ∧ ¬ Nat.Coprime n d ∧ IsPrimePow n)
  have ha_zero : ∀ n, ¬ (0 < n ∧ ¬ Nat.Coprime n d ∧ IsPrimePow n) → a n = 0 := by
    intro n hn
    dsimp only [a]
    by_cases hn0 : n = 0
    · subst hn0; simp [term_zero]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      by_cases hcop : Nat.Coprime n d
      · have hu : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr hcop
        rw [term_of_ne_zero hn0, term_of_ne_zero hn0, MulChar.one_apply hu, one_mul, sub_self]
      · have hnp : ¬ IsPrimePow n := fun hpp => hn ⟨hpos, hcop, hpp⟩
        have hvm : ArithmeticFunction.vonMangoldt n = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp
        simp [term_of_ne_zero hn0, hvm]
  have ha_le : ∀ n ∈ S, a n ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
    intro n hn
    obtain ⟨_, hpos, hncop, _⟩ := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := hpos.ne'
    have hnu : ¬ IsUnit (n : ZMod d) := by rwa [ZMod.isUnit_iff_coprime]
    dsimp only [a]
    rw [term_of_ne_zero hn0, MulChar.map_nonunit _ hnu, zero_mul, zero_div, Complex.zero_re, zero_sub]
    have h1 : -(term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n).re ≤
        ‖term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖ := by
      have := Complex.abs_re_le_norm (term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n)
      linarith [neg_abs_le (term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n).re]
    rw [LSeries.norm_term_eq, if_neg hn0] at h1
    have hvm_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hvm_n : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ = ArithmeticFunction.vonMangoldt n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hvm_nn]
    rw [hvm_n, show s.re = σ by simp [hsdef]] at h1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ σ := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le hn1 hσ.le
    exact h1.trans (div_le_div_of_nonneg_left hvm_nn (by linarith) hpow)
  have hS_sub : S ⊆ (d.primeFactors ×ˢ Finset.range N).image (fun x => x.1 ^ (x.2 + 1)) := by
    intro n hn
    obtain ⟨hnN, _, hncop, hpp⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_range] at hnN
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hp' : p.Prime := hp.nat_prime
    have hpd : p ∣ d := by
      by_contra hndvd
      exact hncop ((hp'.coprime_iff_not_dvd.mpr hndvd).pow_left k)
    have hpmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp', hpd, NeZero.ne d⟩
    have hk_lt : k < N := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp'.two_le k
      omega
    refine Finset.mem_image.mpr ⟨(p, k - 1), Finset.mem_product.mpr ⟨hpmem, Finset.mem_range.mpr (by omega)⟩, ?_⟩
    simp only
    rw [Nat.sub_add_cancel hk]
  have hsum_eq : ∑ n ∈ Finset.range N, a n = ∑ n ∈ S, a n := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun n hn hns => ?_)
    apply ha_zero n
    intro h
    exact hns (Finset.mem_filter.mpr ⟨hn, h⟩)
  have h1 : ∑ n ∈ Finset.range N, a n ≤
      ∑ x ∈ d.primeFactors ×ˢ Finset.range N,
        ArithmeticFunction.vonMangoldt (x.1 ^ (x.2 + 1)) / ((x.1 ^ (x.2 + 1) : ℕ) : ℝ) := by
    rw [hsum_eq]
    calc ∑ n ∈ S, a n
        ≤ ∑ n ∈ S, ArithmeticFunction.vonMangoldt n / (n : ℝ) := Finset.sum_le_sum ha_le
      _ ≤ ∑ n ∈ (d.primeFactors ×ˢ Finset.range N).image (fun x => x.1 ^ (x.2 + 1)),
            ArithmeticFunction.vonMangoldt n / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
      _ ≤ ∑ x ∈ d.primeFactors ×ˢ Finset.range N,
            ArithmeticFunction.vonMangoldt (x.1 ^ (x.2 + 1)) / ((x.1 ^ (x.2 + 1) : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (fun _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
  have h2 : ∑ x ∈ d.primeFactors ×ˢ Finset.range N,
      ArithmeticFunction.vonMangoldt (x.1 ^ (x.2 + 1)) / ((x.1 ^ (x.2 + 1) : ℕ) : ℝ) ≤
      ∑ p ∈ d.primeFactors, Real.log (p : ℝ) := by
    rw [Finset.sum_product]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.two_le
    calc ∑ k ∈ Finset.range N, ArithmeticFunction.vonMangoldt (p ^ (k + 1)) / ((p ^ (k + 1) : ℕ) : ℝ)
        = ∑ k ∈ Finset.range N, Real.log (p : ℝ) * (1 / (p : ℝ)) ^ (k + 1) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
            ArithmeticFunction.vonMangoldt_apply_prime hp', Nat.cast_pow, one_div, inv_pow, div_eq_mul_inv]
      _ ≤ ∑ k ∈ Finset.range N, Real.log (p : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          refine mul_le_mul_of_nonneg_left ?_ hlogp_nn
          exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2) _
      _ = Real.log (p : ℝ) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) := (Finset.mul_sum _ _ _).symm
      _ = Real.log (p : ℝ) * (1 - (1 / 2 : ℝ) ^ N) := by rw [sum_half_pow]
      _ ≤ Real.log (p : ℝ) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hlogp_nn
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
          linarith
      _ = Real.log (p : ℝ) := mul_one _
  have h3 : ∑ p ∈ d.primeFactors, Real.log (p : ℝ) ≤ Real.log (d : ℝ) := by
    have hprod_ne : ∀ p ∈ d.primeFactors, (p : ℝ) ≠ 0 := fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [← Real.log_prod hprod_ne]
    have hdvd : ∏ p ∈ d.primeFactors, p ∣ d := Nat.prod_primeFactors_dvd d
    have hpos : 0 < ∏ p ∈ d.primeFactors, p :=
      Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    have hle : (∏ p ∈ d.primeFactors, p) ≤ d := Nat.le_of_dvd (NeZero.pos d) hdvd
    have hcast : ∏ p ∈ d.primeFactors, (p : ℝ) = ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast]
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
  exact h1.trans (h2.trans h3)

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) [NeZero d], ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
        -(logDeriv (1 : DirichletCharacter ℂ d).LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
          (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + C * Real.log ((d : ℝ) * (|t| + 2)) := by
  obtain ⟨Cζ, hCζ, hζ⟩ := zeta_pole_bound
  refine ⟨Cζ + 1, by linarith, ?_⟩
  intro d _ σ t hσ1 hσ2
  have h1 := principal_sub_zeta_le d σ t hσ1
  have h2 := hζ σ t hσ1 hσ2
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast NeZero.one_le
  have ht2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
  have hlogt : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith)
  have hlogmul : Real.log ((d : ℝ) * (|t| + 2)) = Real.log (d : ℝ) + Real.log (|t| + 2) :=
    Real.log_mul (by linarith) (by linarith)
  rw [hlogmul]
  nlinarith

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.PrincipalPole
end

section SE
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.TwoZero

open Complex

-- Real characters have L-functions symmetric under complex conjugation.
lemma LFunction_conj {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1)
    (hreal : χ⁻¹ = χ) (s : ℂ) :
    χ.LFunction ((starRingEnd ℂ) s) = (starRingEnd ℂ) (χ.LFunction s) := by
  have hdiff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  set g : ℂ → ℂ := (starRingEnd ℂ) ∘ χ.LFunction ∘ (starRingEnd ℂ) with hgdef
  have hg : Differentiable ℂ g := by
    intro z
    have h := (hdiff ((starRingEnd ℂ) z)).conj_conj
    simpa only [Complex.conj_conj] using h
  have hcχ : ∀ a : ZMod d, (starRingEnd ℂ) (χ a) = χ a := by
    intro a
    rw [starRingEnd_apply, MulChar.star_apply', hreal]
  have key : g = χ.LFunction := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hg.analyticAt z)
      (fun z _ => hdiff.analyticAt z) (z₀ := 2) ?_
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by simp)]
      with z hz
    have hz' : 1 < z.re := hz
    have hzc : 1 < ((starRingEnd ℂ) z).re := by rw [Complex.conj_re]; exact hz'
    simp only [hgdef, Function.comp_apply]
    rw [DirichletCharacter.LFunction_eq_LSeries χ hzc, DirichletCharacter.LFunction_eq_LSeries χ hz',
      LSeries, LSeries, Complex.conj_tsum]
    congr 1
    funext n
    rw [LSeries.term_def, LSeries.term_def]
    split_ifs with hn
    · simp
    · have harg : (n : ℂ).arg ≠ Real.pi := by
        rw [Complex.natCast_arg]
        exact Real.pi_pos.ne
      rw [map_div₀, hcχ, Complex.cpow_conj _ _ harg, Complex.conj_conj, Complex.conj_natCast]
  have := congrFun key ((starRingEnd ℂ) s)
  simp only [hgdef, Function.comp_apply, Complex.conj_conj] at this
  exact this.symm

-- The two-zero Landau step for |γ| < 1/8: divide out ρ and conj ρ.
theorem twoZero : OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RC.H1 →
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RC.H2 →
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RC.H3 →
    ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → χ ^ 2 = 1 →
      ∀ ρ : ℂ, 7 / 8 < ρ.re → ρ.re < 1 → ρ.im ≠ 0 → |ρ.im| < 1 / 8 → χ.LFunction ρ = 0 →
        ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
          -(logDeriv χ.LFunction ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)).re ≤
            C * Real.log ((d : ℝ) * (|ρ.im| + 2)) - 1 / (σ - ρ.re)
              - (σ - ρ.re) / ((σ - ρ.re) ^ 2 + (2 * ρ.im) ^ 2) := by
  rintro ⟨A, hA, hL⟩ ⟨B, hB, hG⟩ ⟨c, hc, hlow⟩
  set K : ℝ := 2 * B / c + 1 with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * B / c := by positivity
    linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
  refine ⟨A * (Real.log 32 + Real.log K + 2), by positivity, ?_⟩
  intro d _ hd χ hχ hsq ρ hβ1 hβ2 hγ0 hγ8 hρ σ hσ1 hσ2
  have hinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hsq)
  have hρeq : ρ = (ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I := (Complex.re_add_im ρ).symm
  set β : ℝ := ρ.re with hβ
  set t : ℝ := ρ.im with ht
  set ρ' : ℂ := (starRingEnd ℂ) ρ with hρ'def
  have hρ'eq : ρ' = (β : ℂ) - (t : ℂ) * Complex.I := by
    rw [hρ'def]
    apply Complex.ext <;> simp [hβ, ht]
  have hρ' : χ.LFunction ρ' = 0 := by
    rw [hρ'def, LFunction_conj χ hχ hinv, hρ, map_zero]
  set s₀ : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs₀
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
  set Lg : ℝ := Real.log ((d : ℝ) * (|t| + 2)) with hLg
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN4 : (4 : ℝ) ≤ (d : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t]
  have hLg1 : 1 ≤ Lg := by
    rw [hLg, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set M : ℝ := K * ((d : ℝ) * (|t| + 2)) with hM
  have hM1 : 1 ≤ M := by nlinarith
  have hfdiff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  have hc0 : c ≤ ‖χ.LFunction s₀‖ := hlow d χ t
  have hs₀ne : χ.LFunction s₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc0
    linarith
  have hMpos : 0 < M := by linarith
  -- growth of L on the rectangle 1/2 ≤ Re w ≤ 4, |Im w - t| ≤ 3/2
  have hboundR : ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 4 → |w.im - t| ≤ 3 / 2 →
      ‖χ.LFunction w‖ ≤ M * ‖χ.LFunction s₀‖ := by
    intro w hwre1 hwre2 him
    rw [abs_le] at him
    have hg := hG d hd χ hχ w hwre1 hwre2
    have hwim : |w.im| + 2 ≤ 2 * (|t| + 2) := by
      have : |w.im| ≤ |t| + 3 / 2 := by
        rw [abs_le]
        constructor <;> cases abs_cases t <;> linarith
      linarith [abs_nonneg t]
    have hstep : B * ((d : ℝ) * (|w.im| + 2)) ≤ 2 * B * ((d : ℝ) * (|t| + 2)) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
      have h := mul_le_mul_of_nonneg_left hwim (mul_nonneg hB.le hd0)
      linarith [h]
    have hKc : 2 * B ≤ K * c := by
      rw [hKdef, add_mul, div_mul_cancel₀ _ hc.ne']
      linarith
    have hN0 : 0 ≤ (d : ℝ) * (|t| + 2) := by linarith
    have hM' : 2 * B * ((d : ℝ) * (|t| + 2)) ≤ M * ‖χ.LFunction s₀‖ := by
      rw [hM]
      have h1 : 2 * B * ((d : ℝ) * (|t| + 2)) ≤ K * c * ((d : ℝ) * (|t| + 2)) :=
        mul_le_mul_of_nonneg_right hKc hN0
      have h2 : K * c * ((d : ℝ) * (|t| + 2)) ≤ K * ((d : ℝ) * (|t| + 2)) * ‖χ.LFunction s₀‖ := by
        have hKN : 0 ≤ K * ((d : ℝ) * (|t| + 2)) := by positivity
        nlinarith
      linarith
    linarith
  -- divide out the zeros ρ and ρ'
  have hρρ' : ρ' - ρ ≠ 0 := by
    rw [hρ'eq]
    conv_lhs => rw [hρeq]
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    apply hγ0
    linarith
  set g1 : ℂ → ℂ := dslope χ.LFunction ρ with hg1def
  have hg1diff : Differentiable ℂ g1 := by
    have h := (differentiableOn_dslope (c := ρ) (f := χ.LFunction) Filter.univ_mem).2
      hfdiff.differentiableOn
    exact differentiableOn_univ.1 h
  have hfg1 : ∀ w, χ.LFunction w = (w - ρ) * g1 w := by
    intro w
    have h := sub_smul_dslope χ.LFunction ρ w
    rw [smul_eq_mul, hρ, sub_zero] at h
    exact h.symm
  have hg1ρ' : g1 ρ' = 0 := by
    have h := hfg1 ρ'
    rw [hρ'] at h
    rcases mul_eq_zero.1 h.symm with h1 | h1
    · exact absurd h1 hρρ'
    · exact h1
  set g : ℂ → ℂ := dslope g1 ρ' with hgdef
  have hgdiff : Differentiable ℂ g := by
    have h := (differentiableOn_dslope (c := ρ') (f := g1) Filter.univ_mem).2
      hg1diff.differentiableOn
    exact differentiableOn_univ.1 h
  have hg1g : ∀ w, g1 w = (w - ρ') * g w := by
    intro w
    have h := sub_smul_dslope g1 ρ' w
    rw [smul_eq_mul, hg1ρ', sub_zero] at h
    exact h.symm
  have hfg : ∀ w, χ.LFunction w = (w - ρ) * ((w - ρ') * g w) := by
    intro w
    rw [hfg1 w, hg1g w]
  have hs0r : s₀ - ρ = ((2 - β : ℝ) : ℂ) := by
    rw [hs₀]
    conv_lhs => rw [hρeq]
    push_cast
    ring
  have hs0r' : s₀ - ρ' = ((2 - β : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by
    rw [hs₀, hρ'eq]
    push_cast
    ring
  have hzr : z - ρ = ((σ - β : ℝ) : ℂ) := by
    rw [hz]
    conv_lhs => rw [hρeq]
    push_cast
    ring
  have hzr' : z - ρ' = ((σ - β : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by
    rw [hz, hρ'eq]
    push_cast
    ring
  have hzre : z.re = σ := by rw [hz]; simp
  have hns0 : ‖s₀ - ρ‖ = 2 - β := by
    rw [hs0r, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hns0' : ‖s₀ - ρ'‖ ≤ 3 / 2 := by
    rw [hs0r']
    have h1 := norm_add_le ((2 - β : ℝ) : ℂ) (((2 * t : ℝ) : ℂ) * Complex.I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < 2 - β), abs_mul,
      abs_two] at h1
    linarith
  have hfs0 : ‖χ.LFunction s₀‖ = (2 - β) * (‖s₀ - ρ'‖ * ‖g s₀‖) := by
    rw [hfg s₀, norm_mul, norm_mul, hns0]
  have hgs0ne : g s₀ ≠ 0 := by
    intro h
    apply hs₀ne
    rw [hfg s₀, h, mul_zero, mul_zero]
  have hgs0pos : 0 < ‖g s₀‖ := norm_pos_iff.2 hgs0ne
  have hfs0le : ‖χ.LFunction s₀‖ ≤ 2 * ‖g s₀‖ := by
    rw [hfs0]
    have h1 : ‖s₀ - ρ'‖ * ‖g s₀‖ ≤ 3 / 2 * ‖g s₀‖ :=
      mul_le_mul_of_nonneg_right hns0' hgs0pos.le
    have h2 : 0 ≤ ‖s₀ - ρ'‖ * ‖g s₀‖ := by positivity
    nlinarith
  have hfar : ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 4 → |w.im - t| ≤ 3 / 2 →
      1 / 4 ≤ ‖w - ρ‖ → 1 / 4 ≤ ‖w - ρ'‖ → ‖g w‖ ≤ (32 * M) * ‖g s₀‖ := by
    intro w h1 h2 h3 hwρ hwρ'
    have hb := hboundR w h1 h2 h3
    rw [hfg w, norm_mul, norm_mul] at hb
    have hgw0 : 0 ≤ ‖g w‖ := norm_nonneg _
    have hp : (1 / 4) * ((1 / 4) * ‖g w‖) ≤ ‖w - ρ‖ * (‖w - ρ'‖ * ‖g w‖) := by
      apply mul_le_mul hwρ (mul_le_mul_of_nonneg_right hwρ' hgw0) (by positivity) (norm_nonneg _)
    have hMb : M * ‖χ.LFunction s₀‖ ≤ M * (2 * ‖g s₀‖) :=
      mul_le_mul_of_nonneg_left hfs0le hMpos.le
    nlinarith
  have hβc : ∀ x : ℂ, ‖x - (β : ℂ)‖ ≤ 3 / 8 → 1 / 2 ≤ x.re ∧ x.re ≤ 4 ∧ |x.im - t| ≤ 3 / 2 := by
    intro x hx
    have h1 := Complex.abs_re_le_norm (x - (β : ℂ))
    have h2 := Complex.abs_im_le_norm (x - (β : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      sub_zero] at h1 h2
    rw [abs_le] at h1 h2
    have h8 := abs_lt.1 hγ8
    refine ⟨by linarith, by linarith, ?_⟩
    rw [abs_le]
    constructor <;> linarith
  have hρβ : ‖ρ - (β : ℂ)‖ = |t| := by
    have : ρ - (β : ℂ) = (t : ℂ) * Complex.I := by
      conv_lhs => rw [hρeq]
      ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hρ'β : ‖ρ' - (β : ℂ)‖ = |t| := by
    have : ρ' - (β : ℂ) = -((t : ℂ) * Complex.I) := by
      rw [hρ'eq]
      ring
    rw [this, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hgbound : ∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖g w‖ ≤ (32 * M) * ‖g s₀‖ := by
    intro w hw
    by_cases hnear : 1 / 4 ≤ ‖w - ρ‖ ∧ 1 / 4 ≤ ‖w - ρ'‖
    · obtain ⟨hre, him⟩ := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB.re_im_of_mem hw
      rw [abs_le] at hre
      exact hfar w (by linarith) (by linarith) him hnear.1 hnear.2
    · have hwb : w ∈ closure (Metric.ball (β : ℂ) (3 / 8)) := by
        apply subset_closure
        rw [Metric.mem_ball, dist_eq_norm]
        have ht8 : |t| < 1 / 8 := hγ8
        rcases not_and_or.1 hnear with h | h
        · push Not at h
          calc ‖w - (β : ℂ)‖ = ‖(w - ρ) + (ρ - (β : ℂ))‖ := by ring_nf
            _ ≤ ‖w - ρ‖ + ‖ρ - (β : ℂ)‖ := norm_add_le _ _
            _ < 3 / 8 := by rw [hρβ]; linarith
        · push Not at h
          calc ‖w - (β : ℂ)‖ = ‖(w - ρ') + (ρ' - (β : ℂ))‖ := by ring_nf
            _ ≤ ‖w - ρ'‖ + ‖ρ' - (β : ℂ)‖ := norm_add_le _ _
            _ < 3 / 8 := by rw [hρ'β]; linarith
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        hgdiff.diffContOnCl ?_ hwb
      intro x hx
      rw [frontier_ball (β : ℂ) (by norm_num : (3 / 8 : ℝ) ≠ 0), mem_sphere_iff_norm] at hx
      obtain ⟨h1, h2, h3⟩ := hβc x hx.le
      have ht8 : |t| < 1 / 8 := hγ8
      apply hfar x h1 h2 h3
      · have := norm_sub_norm_le (x - (β : ℂ)) (ρ - (β : ℂ))
        have e : x - (β : ℂ) - (ρ - (β : ℂ)) = x - ρ := by ring
        rw [e, hx, hρβ] at this
        linarith
      · have := norm_sub_norm_le (x - (β : ℂ)) (ρ' - (β : ℂ))
        have e : x - (β : ℂ) - (ρ' - (β : ℂ)) = x - ρ' := by ring
        rw [e, hx, hρ'β] at this
        linarith
  have h32M1 : 1 ≤ 32 * M := by linarith
  have hzmem : z ∈ Metric.closedBall s₀ 1 := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have : z - s₀ = ((σ - 2 : ℝ) : ℂ) := by
      rw [hz, hs₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hρ're : ρ'.re = β := by rw [hρ'eq]; simp
  have hρre : ρ.re = β := rfl
  have hzeros : ∀ w ∈ Metric.closedBall s₀ (5 / 4), g w = 0 → w.re < z.re := by
    intro w _ hw
    rw [hzre]
    by_cases hwρ : w = ρ
    · rw [hwρ, hρre]; linarith
    · by_cases hwρ' : w = ρ'
      · rw [hwρ', hρ're]; linarith
      · have hfw : χ.LFunction w = 0 := by rw [hfg w, hw, mul_zero, mul_zero]
        by_contra hge
        push Not at hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
          (by linarith) hfw
  have key := hL g s₀ (32 * M) h32M1 hgdiff.differentiableOn hgs0ne hgbound z hzmem hzeros
  have hzρ : z - ρ ≠ 0 := by
    rw [hzr]
    exact_mod_cast (by linarith : σ - β ≠ 0)
  have hzρ' : z - ρ' ≠ 0 := by
    intro h
    have h2 := congrArg Complex.re h
    rw [hzr'] at h2
    simp at h2
    linarith
  have hfz : χ.LFunction z ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by rw [hzre]; linarith)
  have hgz : g z ≠ 0 := by
    intro h
    apply hfz
    rw [hfg z, h, mul_zero, mul_zero]
  have hfeq : χ.LFunction = fun w => (w - ρ) * ((w - ρ') * g w) := funext hfg
  have hd1 : DifferentiableAt ℂ (fun w : ℂ => w - ρ') z := (differentiableAt_id).sub_const ρ'
  have hld : logDeriv χ.LFunction z = 1 / (z - ρ) + (1 / (z - ρ') + logDeriv g z) := by
    rw [hfeq, logDeriv_mul (f := fun w => w - ρ) (g := fun w => (w - ρ') * g w) z hzρ
      (mul_ne_zero hzρ' hgz)
      ((differentiableAt_id).sub_const ρ) (hd1.mul (hgdiff z))]
    rw [logDeriv_mul (f := fun w => w - ρ') (g := g) z hzρ' hgz hd1 (hgdiff z)]
    congr 1
    · rw [logDeriv_apply]
      simp
    · congr 1
      rw [logDeriv_apply]
      simp
  have hre1 : (1 / (z - ρ)).re = 1 / (σ - β) := by
    rw [hzr, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have hre2 : (1 / (z - ρ')).re = (σ - β) / ((σ - β) ^ 2 + (2 * t) ^ 2) := by
    rw [hzr', one_div, Complex.inv_re, Complex.normSq_apply]
    simp
    ring
  have hlogM : Real.log (32 * M) = Real.log 32 + Real.log K + Lg := by
    rw [hM, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by linarith) (by linarith)]
    ring
  rw [hld, Complex.add_re, Complex.add_re, hre1, hre2]
  have hfin : A * Real.log (32 * M) + A ≤ A * (Real.log 32 + Real.log K + 2) * Lg := by
    rw [hlogM]
    have h0 : 0 ≤ A * (Real.log 32 + Real.log K + 1) := by positivity
    have h := mul_nonneg h0 (sub_nonneg.2 hLg1)
    have e : A * (Real.log 32 + Real.log K + 2) * Lg - (A * (Real.log 32 + Real.log K + Lg) + A) =
        A * (Real.log 32 + Real.log K + 1) * (Lg - 1) := by ring
    linarith only [h, e]
  linarith only [key, hfin]

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.TwoZero

theorem OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.TwoZero.conjTerm
    {u g : ℝ} (hu : 0 < u) (hu2 : u ≤ 9 / 8) (hg : 1 / 8 ≤ |g|) :
    u / (u ^ 2 + (2 * g) ^ 2) ≤ 18 := by
  have hg2 : 1 / 64 ≤ g ^ 2 := by
    have h0 : (0 : ℝ) ≤ 1 / 8 := by norm_num
    have := mul_le_mul hg hg h0 (abs_nonneg g)
    rw [← abs_mul, abs_mul_self] at this
    nlinarith
  have hden : 0 < u ^ 2 + (2 * g) ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  nlinarith

end SE

theorem OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.twoZeroSol : ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → χ ^ 2 = 1 →
      ∀ ρ : ℂ, 7 / 8 < ρ.re → ρ.re < 1 → ρ.im ≠ 0 → χ.LFunction ρ = 0 →
        ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
          -(logDeriv χ.LFunction ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)).re ≤
            C * Real.log ((d : ℝ) * (|ρ.im| + 2)) - 1 / (σ - ρ.re)
              - (σ - ρ.re) / ((σ - ρ.re) ^ 2 + (2 * ρ.im) ^ 2) := by
  have hA1 := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b1sol
  have hA2 := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b2sol
  have hA3 := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b3sol
  obtain ⟨C1, hC1, h1⟩ := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RC.main hA1 hA2 hA3
  obtain ⟨C2, hC2, h2⟩ := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.TwoZero.twoZero hA1 hA2 hA3
  refine ⟨C1 + C2 + 18, by positivity, ?_⟩
  intro d _ hd χ hχ hsq ρ hβ1 hβ2 hγ hρ σ hσ1 hσ2
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN4 : (4 : ℝ) ≤ (d : ℝ) * (|ρ.im| + 2) := by nlinarith [abs_nonneg ρ.im]
  have hLg1 : 1 ≤ Real.log ((d : ℝ) * (|ρ.im| + 2)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hu : 0 < σ - ρ.re := by linarith
  have hconj0 : 0 ≤ (σ - ρ.re) / ((σ - ρ.re) ^ 2 + (2 * ρ.im) ^ 2) := by positivity
  by_cases hsmall : |ρ.im| < 1 / 8
  · have h := h2 d hd χ hχ hsq ρ hβ1 hβ2 hγ hsmall hρ σ hσ1 hσ2
    have : C2 * Real.log ((d : ℝ) * (|ρ.im| + 2)) ≤
        (C1 + C2 + 18) * Real.log ((d : ℝ) * (|ρ.im| + 2)) := by
      have : 0 ≤ (C1 + 18) * Real.log ((d : ℝ) * (|ρ.im| + 2)) := by positivity
      nlinarith
    linarith
  · push Not at hsmall
    have h := h1 d hd χ hχ ρ hβ1 hβ2 hρ σ hσ1 hσ2
    have hct := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.TwoZero.conjTerm hu (by linarith) hsmall
    have : C1 * Real.log ((d : ℝ) * (|ρ.im| + 2)) + 18 ≤
        (C1 + C2 + 18) * Real.log ((d : ℝ) * (|ρ.im| + 2)) := by
      have : 0 ≤ C2 * Real.log ((d : ℝ) * (|ρ.im| + 2)) := by positivity
      nlinarith
    linarith


section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.SingleChar

open Filter Real Finset
open scoped Topology BigOperators

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) [NeZero d], 1 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ¬ χ ^ 2 = 1 →
        ∀ s : ℂ, 1 - c / Real.log ((d : ℝ) * (|s.im| + 2)) < s.re → s.re < 1 →
          χ.LFunction s ≠ 0

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) [NeZero d], 1 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
        ∀ s : ℂ, 1 - c / Real.log ((d : ℝ) * (|s.im| + 2)) < s.re → s.re < 1 →
          χ.LFunction s = 0 → s.im = 0

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.SingleChar
end

section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.ComplexZF

open Filter Real Finset
open scoped Topology BigOperators

-- Landau bound: -Re L'/L (s, χ) ≤ C log (d (|t| + 2)) for 1 < σ ≤ 2.
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
        -(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
          C * Real.log ((d : ℝ) * (|t| + 2))

-- Landau bound with the term of one zero ρ = β + i γ, 7/8 < β < 1, at s = σ + i γ.
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ ρ : ℂ, 7 / 8 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 →
        ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
          -(logDeriv χ.LFunction ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)).re ≤
            C * Real.log ((d : ℝ) * (|ρ.im| + 2)) - 1 / (σ - ρ.re)

-- Pole bound: -ζ'/ζ (σ) ≤ 1 / (σ - 1) + C for 1 < σ ≤ 2.
def H3 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C

-- 3-4-1 positivity: 3 + 4 cos θ + cos 2θ ≥ 0 applied to the von Mangoldt series.
def H4 : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (σ t : ℝ), 1 < σ →
    0 ≤ -3 * (logDeriv riemannZeta (σ : ℂ)).re
      - 4 * (logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re
      - (logDeriv (χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re


lemma key341 {C1 C2 C3 L β Z A B : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2) (hC3 : 0 ≤ C3)
    (hL1 : 1 ≤ L) (hβ1 : 0 < 1 - β)
    (hgap : (1 - β) * L < (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / 8)
    (hP : 0 ≤ -3 * Z - 4 * A - B)
    (hZ : -Z ≤ 1 / ((1 + (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / L) - 1) + C3)
    (hA : -A ≤ C2 * L - 1 / ((1 + (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / L) - β))
    (hB : -B ≤ 2 * C1 * L) : False := by
  generalize hK : 3 * C3 + 4 * C2 + 2 * C1 + 1 = K at hgap hZ hA
  have hKpos : 1 ≤ K := by rw [← hK]; linarith
  have hLpos : 0 < L := by linarith
  generalize hδ : 1 / (2 * K) = δ at hgap hZ hA
  have hδpos : 0 < δ := by rw [← hδ]; positivity
  have hδK : δ * K = 1 / 2 := by rw [← hδ]; field_simp
  have hσm1 : 1 + δ / L - 1 = δ / L := by ring
  rw [hσm1, one_div_div] at hZ
  have hx : 0 < 1 + δ / L - β := by
    have : 0 < δ / L := by positivity
    linarith
  have hxL : (1 + δ / L - β) * L = δ + (1 - β) * L := by field_simp; ring
  generalize hxd : 1 + δ / L - β = x at hA hx hxL
  have h1x : 1 / x * x = 1 := by field_simp
  have hLδ : L / δ = 2 * K * L := by
    rw [← hδ]; field_simp
  rw [hLδ] at hZ
  -- 4 / x ≤ 6 K L + 3 C3 + 4 C2 L + 2 C1 L ≤ 7 K L
  have hC3L : C3 ≤ C3 * L := by nlinarith
  have hcomb : 4 * (1 / x) ≤ 7 * K * L := by
    rw [← hK] at hZ ⊢
    nlinarith
  have hfin : 4 ≤ 7 * K * L * x := by
    have := mul_le_mul_of_nonneg_right hcomb hx.le
    rw [mul_assoc, h1x] at this
    linarith
  have hxL' : x * L < 9 * δ / 8 := by linarith
  have : K * (x * L) < K * (9 * δ / 8) := mul_lt_mul_of_pos_left hxL' (by linarith)
  nlinarith

lemma log_two_gamma {d : ℕ} (hd : 1 < d) (γ : ℝ) :
    Real.log ((d : ℝ) * (|2 * γ| + 2)) ≤ 2 * Real.log ((d : ℝ) * (|γ| + 2)) ∧
      1 ≤ Real.log ((d : ℝ) * (|γ| + 2)) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hγ0 : 0 ≤ |γ| := abs_nonneg γ
  have hprod : (4 : ℝ) ≤ (d : ℝ) * (|γ| + 2) := by nlinarith
  have hL1 : 1 ≤ Real.log ((d : ℝ) * (|γ| + 2)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨?_, hL1⟩
  have hpos : 0 < (d : ℝ) * (|γ| + 2) := by linarith
  have hle : (d : ℝ) * (|2 * γ| + 2) ≤ 2 * ((d : ℝ) * (|γ| + 2)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hpos2 : 0 < (d : ℝ) * (|2 * γ| + 2) := by positivity
  have h := Real.log_le_log hpos2 hle
  rw [Real.log_mul (by norm_num) hpos.ne'] at h
  have h2 := Real.log_two_lt_d9
  linarith

theorem main : H1 → H2 → H3 → H4 →
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.SingleChar.H1 := by
  rintro ⟨C1, hC1, h1⟩ ⟨C2, hC2, h2⟩ ⟨C3, hC3, h3⟩ h4
  refine ⟨(1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / 8, by positivity, ?_⟩
  intro d _ hd χ _ hsq s hlo hhi hL0
  obtain ⟨hlog2, hL1⟩ := log_two_gamma hd s.im
  have hLpos : 0 < Real.log ((d : ℝ) * (|s.im| + 2)) := by linarith
  have hδpos : 0 < 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) := by positivity
  have hδle : 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hgap : (1 - s.re) * Real.log ((d : ℝ) * (|s.im| + 2)) <
      (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / 8 := by
    have h' : 1 - s.re < (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / 8 /
        Real.log ((d : ℝ) * (|s.im| + 2)) := by linarith
    rwa [lt_div_iff₀ hLpos] at h'
  have hβ1 : 0 < 1 - s.re := by linarith
  have hβ78 : 7 / 8 < s.re := by
    have : (1 - s.re) * 1 ≤ (1 - s.re) * Real.log ((d : ℝ) * (|s.im| + 2)) :=
      mul_le_mul_of_nonneg_left hL1 hβ1.le
    have : (1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1))) / 8 ≤ 1 / 8 := by linarith
    linarith
  have hδL : 0 < 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) / Real.log ((d : ℝ) * (|s.im| + 2)) :=
    by positivity
  have hδL' : 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) / Real.log ((d : ℝ) * (|s.im| + 2)) ≤ 1 := by
    rw [div_le_one hLpos]; linarith
  have hσ1 : 1 < 1 + 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) /
      Real.log ((d : ℝ) * (|s.im| + 2)) := by linarith
  have hσ2 : 1 + 1 / (2 * (3 * C3 + 4 * C2 + 2 * C1 + 1)) /
      Real.log ((d : ℝ) * (|s.im| + 2)) ≤ 2 := by linarith
  have hχ1 : χ ≠ 1 := by
    intro h; apply hsq; rw [h]; exact one_pow 2
  have hA := h2 d hd χ hχ1 s hβ78 hhi hL0 _ hσ1 hσ2
  have hB := h1 d hd (χ ^ 2) hsq _ (2 * s.im) hσ1 hσ2
  have hZ := h3 _ hσ1 hσ2
  have hP := h4 d χ _ s.im hσ1
  have hB' := hB.trans (mul_le_mul_of_nonneg_left hlog2 hC1.le)
  rw [← mul_assoc, mul_comm C1 2] at hB'
  exact key341 hC1 hC2 hC3 hL1 hβ1 hgap hP hZ hA hB'

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.ComplexZF

end

section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RealZF

open Filter Real Finset
open scoped Topology BigOperators

-- Landau bound with the two conjugate zeros ρ and conj ρ of a real character.
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → χ ^ 2 = 1 →
      ∀ ρ : ℂ, 7 / 8 < ρ.re → ρ.re < 1 → ρ.im ≠ 0 → χ.LFunction ρ = 0 →
        ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
          -(logDeriv χ.LFunction ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)).re ≤
            C * Real.log ((d : ℝ) * (|ρ.im| + 2)) - 1 / (σ - ρ.re)
              - (σ - ρ.re) / ((σ - ρ.re) ^ 2 + (2 * ρ.im) ^ 2)

-- Pole bound for the principal character: -Re L'/L ≤ Re 1/(s-1) + C log (d (|t|+2)).
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
      -(logDeriv (1 : DirichletCharacter ℂ d).LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
        (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + C * Real.log ((d : ℝ) * (|t| + 2))

-- Pole bound: -ζ'/ζ (σ) ≤ 1 / (σ - 1) + C for 1 < σ ≤ 2.
def H3 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C

-- 3-4-1 positivity: 3 + 4 cos θ + cos 2θ ≥ 0 applied to the von Mangoldt series.
def H4 : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (σ t : ℝ), 1 < σ →
    0 ≤ -3 * (logDeriv riemannZeta (σ : ℂ)).re
      - 4 * (logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re
      - (logDeriv (χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re

lemma prim_ne_one {d : ℕ} [NeZero d] (hd : 1 < d) (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mp h
  have h2 : χ.conductor = d := hχ
  omega

-- The elementary 3-4-1 combination with the conjugate-zero term.
lemma key {C1 C2 C3 K L u v g Z A B : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2) (hC3 : 0 ≤ C3)
    (hK : K = 3 * C3 + 4 * C1 + 2 * C2 + 1) (hL : 1 ≤ L) (hu : u = 1 / (2 * K * L))
    (hv1 : u ≤ v) (hv2 : v ≤ 9 / 8 * u) (hg : 0 ≤ g)
    (hP : 0 ≤ -3 * Z - 4 * A - B)
    (hZ : -Z ≤ 1 / u + C3)
    (hA : -A ≤ C1 * L - 1 / v - v / (v ^ 2 + g))
    (hB : -B ≤ u / (u ^ 2 + g) + 2 * C2 * L) : False := by
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < L := by linarith
  have hKL : 0 < 2 * K * L := by positivity
  have hupos : 0 < u := by rw [hu]; positivity
  have hvpos : 0 < v := lt_of_lt_of_le hupos hv1
  have hu0 : u ≠ 0 := hupos.ne'
  have h1u : 1 / u = 2 * K * L := by rw [hu, one_div_one_div]
  have hden1 : 0 < u ^ 2 + g := by positivity
  have hden2 : 0 < v ^ 2 + g := by positivity
  have f1 : u / (u ^ 2 + g) ≤ 4 * v / (v ^ 2 + g) := by
    rw [div_le_div_iff₀ hden1 hden2]
    have h4 : v ≤ 4 * u := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (le_of_lt (mul_pos hupos hvpos)),
      mul_le_mul_of_nonneg_left hv1 hg, mul_nonneg hvpos.le hg]
  have f1' : 4 * v / (v ^ 2 + g) = 4 * (v / (v ^ 2 + g)) := by ring
  have f2 : 1 / (9 / 8 * u) ≤ 1 / v :=
    one_div_le_one_div_of_le hvpos hv2
  have f2' : 1 / (9 / 8 * u) = 8 / 9 * (1 / u) := by field_simp
  have hKLe : K * L = 3 * C3 * L + 4 * C1 * L + 2 * C2 * L + L := by rw [hK]; ring
  have hC3L : C3 ≤ C3 * L := by nlinarith
  have p1 : 0 ≤ C1 * L := by positivity
  have p2 : 0 ≤ C2 * L := by positivity
  linarith

theorem main : H1 → H2 → H3 → H4 →
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.SingleChar.H2 := by
  rintro ⟨C1, hC1, hz1⟩ ⟨C2, hC2, hz2⟩ ⟨C3, hC3, hz3⟩ h4
  set K : ℝ := 3 * C3 + 4 * C1 + 2 * C2 + 1 with hKdef
  have hK1 : 1 ≤ K := by rw [hKdef]; linarith
  have hK0 : 0 < K := by linarith
  refine ⟨1 / (16 * K), by positivity, ?_⟩
  intro d _ hd χ hχ hsq s hs hre1 hL0
  by_contra hγ
  set L : ℝ := Real.log ((d : ℝ) * (|s.im| + 2)) with hLdef
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN4 : (4 : ℝ) ≤ (d : ℝ) * (|s.im| + 2) := by nlinarith [abs_nonneg s.im]
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLpos : 0 < L := by linarith
  have hLne : L ≠ 0 := hLpos.ne'
  have hKne : K ≠ 0 := hK0.ne'
  set u : ℝ := 1 / (2 * K * L) with hudef
  have hupos : 0 < u := by rw [hudef]; positivity
  have hule : u ≤ 1 / 2 := by
    rw [hudef, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul hK1 hL1 zero_le_one hK0.le]
  set σ : ℝ := 1 + u with hσdef
  have hσ1 : 1 < σ := by rw [hσdef]; linarith
  have hσ2 : σ ≤ 2 := by rw [hσdef]; linarith
  have hσu : σ - 1 = u := by rw [hσdef]; ring
  -- the zero is close to 1
  have hc : 1 / (16 * K) / L = u / 8 := by
    rw [hudef]; field_simp; ring
  have hβ : 1 - u / 8 < s.re := by rw [← hc]; exact hs
  have hβ78 : 7 / 8 < s.re := by linarith
  set v : ℝ := σ - s.re with hvdef
  have hv1 : u ≤ v := by rw [hvdef, hσdef]; linarith
  have hv2 : v ≤ 9 / 8 * u := by rw [hvdef, hσdef]; linarith
  -- the four bounds
  have hZ := hz3 σ hσ1 hσ2
  rw [hσu] at hZ
  have hχ1 : χ ≠ 1 := prim_ne_one hd χ hχ
  have hA := hz1 d hd χ hχ1 hsq s hβ78 hre1 hγ hL0 σ hσ1 hσ2
  have hB := hz2 d σ (2 * s.im) hσ1 hσ2
  rw [hσu] at hB
  have hP := h4 d χ σ s.im hσ1
  rw [hsq] at hP
  -- log (d (|2γ| + 2)) ≤ 2 L
  have hlog2 : Real.log ((d : ℝ) * (|2 * s.im| + 2)) ≤ 2 * L := by
    have hle : (d : ℝ) * (|2 * s.im| + 2) ≤ 2 * ((d : ℝ) * (|s.im| + 2)) := by
      rw [abs_mul, abs_two]
      nlinarith [abs_nonneg s.im]
    have hpos : 0 < (d : ℝ) * (|2 * s.im| + 2) := by positivity
    have h1 := Real.log_le_log hpos hle
    have hN0 : (d : ℝ) * (|s.im| + 2) ≠ 0 := by positivity
    have e : Real.log (2 * ((d : ℝ) * (|s.im| + 2))) = Real.log 2 + L := by
      rw [Real.log_mul (by norm_num) hN0]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [e] at h1
    linarith
  have hB' : -(logDeriv (1 : DirichletCharacter ℂ d).LFunction
      ((σ : ℂ) + ((2 * s.im : ℝ) : ℂ) * Complex.I)).re ≤
      u / (u ^ 2 + (2 * s.im) ^ 2) + 2 * C2 * L := by
    have := mul_le_mul_of_nonneg_left hlog2 hC2.le
    linarith
  exact key hC1 hC2 hC3 hKdef hL1 hudef hv1 hv2 (by positivity) hP hZ hA hB'

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RealZF

end

section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Final

open Filter Real Finset
open scoped Topology BigOperators

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ Q : ℝ, 3 ≤ Q →
      ∀ (d : ℕ) [NeZero d], 1 < d → (d : ℝ) ≤ Q →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
          ∀ s : ℂ, 1 - c / Real.log (Q * (|s.im| + 2)) < s.re →
            χ.LFunction s = 0 → χ ^ 2 = 1 ∧ s.im = 0 ∧ s.re < 1

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ Q : ℝ, 3 ≤ Q →
      ∀ (d₁ : ℕ) [NeZero d₁] (d₂ : ℕ) [NeZero d₂],
        1 < d₁ → 1 < d₂ → (d₁ : ℝ) ≤ Q → (d₂ : ℝ) ≤ Q →
        ∀ (χ₁ : DirichletCharacter ℂ d₁) (χ₂ : DirichletCharacter ℂ d₂),
          χ₁.IsPrimitive → χ₂.IsPrimitive → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 →
          ∀ β₁ β₂ : ℝ, 1 - c / Real.log (2 * Q) < β₁ → β₁ < 1 →
            1 - c / Real.log (2 * Q) < β₂ → β₂ < 1 →
            χ₁.LFunction (β₁ : ℂ) = 0 → χ₂.LFunction (β₂ : ℂ) = 0 → d₁ = d₂

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Final
end

section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.SingleChar
open Filter Real Finset
open scoped Topology BigOperators
lemma prim_ne_one {d : ℕ} [NeZero d] (hd : 1 < d) (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mp h
  have h2 : χ.conductor = d := hχ
  omega

-- Shrinking the strip: Q ≥ d and c ≤ c₁ give the d-strip with constant c₁.
lemma strip {c c₁ Q : ℝ} (hc₁ : 0 < c₁) (hcc : c ≤ c₁) {d : ℕ} (hd : 1 < d)
    (hdQ : (d : ℝ) ≤ Q) (s : ℂ) (hs : 1 - c / Real.log (Q * (|s.im| + 2)) < s.re) :
    1 - c₁ / Real.log ((d : ℝ) * (|s.im| + 2)) < s.re := by
  have hdpos : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have ht : (2 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
  have hA : 1 < (d : ℝ) * (|s.im| + 2) := by nlinarith
  have hAB : (d : ℝ) * (|s.im| + 2) ≤ Q * (|s.im| + 2) :=
    mul_le_mul_of_nonneg_right hdQ (by linarith)
  have hlA : 0 < Real.log ((d : ℝ) * (|s.im| + 2)) := Real.log_pos hA
  have hlAB : Real.log ((d : ℝ) * (|s.im| + 2)) ≤ Real.log (Q * (|s.im| + 2)) :=
    Real.log_le_log (by linarith) hAB
  have hlQ : 0 < Real.log (Q * (|s.im| + 2)) := lt_of_lt_of_le hlA hlAB
  have hstep : c₁ / Real.log (Q * (|s.im| + 2)) ≤ c₁ / Real.log ((d : ℝ) * (|s.im| + 2)) :=
    div_le_div_of_nonneg_left hc₁.le hlA hlAB
  have hstep2 : c / Real.log (Q * (|s.im| + 2)) ≤ c₁ / Real.log (Q * (|s.im| + 2)) :=
    div_le_div_of_nonneg_right hcc hlQ.le
  linarith

theorem main : H1 → H2 →
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Final.H1 := by
  rintro ⟨c₁, hc₁, hz1⟩ ⟨c₂, hc₂, hz2⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro Q _ d _ hd hdQ χ hχ s hs hL
  have hre1 : s.re < 1 := by
    by_contra hge
    push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (Or.inl (prim_ne_one hd χ hχ)) hge hL
  by_cases hsq : χ ^ 2 = 1
  · exact ⟨hsq, hz2 d hd χ hχ hsq s (strip hc₂ (min_le_right _ _) hd hdQ s hs) hre1 hL, hre1⟩
  · exact absurd hL (hz1 d hd χ hχ hsq s (strip hc₁ (min_le_left _ _) hd hdQ s hs) hre1)

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.SingleChar

end

section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.G

open Complex LSeries

lemma neg_logDeriv_L {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv χ.LFunction s) = LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have heq : χ.LFunction =ᶠ[nhds s] LSeries (fun n => χ n) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z | 1 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs, fun z hz => ?_⟩
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds, ← neg_div, ← h]
  rfl

lemma neg_logDeriv_zeta {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv riemannZeta s) = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  rw [logDeriv_apply, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

-- values of a quadratic character at a unit
lemma sq_val {d : ℕ} (χ : DirichletCharacter ℂ d) (hsq : χ ^ 2 = 1) {a : ZMod d} (ha : IsUnit a) :
    χ a = 1 ∨ χ a = -1 := by
  have h1 : χ a ^ 2 = 1 := by
    rw [← MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0), hsq, MulChar.one_apply ha]
  have h2 : (χ a - 1) * (χ a + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h | h
  · left; linear_combination h
  · right; linear_combination h

lemma re_le_one_abs {d : ℕ} (χ : DirichletCharacter ℂ d) (a : ZMod d) : -1 ≤ (χ a).re := by
  have h1 := DirichletCharacter.norm_le_one χ a
  have h2 := Complex.abs_re_le_norm (χ a)
  have := neg_abs_le (χ a).re
  linarith

lemma coef_nonneg {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (χ₁ : DirichletCharacter ℂ d₁)
    (χ₂ : DirichletCharacter ℂ d₂) (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1) (n : ℕ) :
    0 ≤ (1 + χ₁ n + χ₂ n +
      (χ₁.changeLevel (dvd_mul_right d₁ d₂) * χ₂.changeLevel (dvd_mul_left d₂ d₁)) n).re := by
  rw [MulChar.mul_apply]
  by_cases hc : n.Coprime (d₁ * d₂)
  · have hc1 : n.Coprime d₁ := Nat.Coprime.coprime_dvd_right (dvd_mul_right d₁ d₂) hc
    have hc2 : n.Coprime d₂ := Nat.Coprime.coprime_dvd_right (dvd_mul_left d₂ d₁) hc
    have hi : IsCoprime (n : ℤ) ((d₁ * d₂ : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
    have e1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ (dvd_mul_right d₁ d₂) hi
    have e2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂ (dvd_mul_left d₂ d₁) hi
    simp only [Int.cast_natCast] at e1 e2
    rw [e1, e2]
    rcases sq_val χ₁ h₁ ((ZMod.isUnit_iff_coprime n d₁).mpr hc1) with a | a <;>
    rcases sq_val χ₂ h₂ ((ZMod.isUnit_iff_coprime n d₂).mpr hc2) with b | b <;>
    · rw [a, b]; norm_num
  · have hz : (χ₁.changeLevel (dvd_mul_right d₁ d₂)) n = 0 := by
      apply MulChar.map_nonunit
      rw [ZMod.isUnit_iff_coprime]; exact hc
    rw [hz, zero_mul, add_zero]
    have : ¬ n.Coprime d₁ ∨ ¬ n.Coprime d₂ := by
      by_contra hh
      push Not at hh
      exact hc (Nat.Coprime.mul_right hh.1 hh.2)
    rcases this with h | h
    · have : χ₁ n = 0 := MulChar.map_nonunit _ (by rw [ZMod.isUnit_iff_coprime]; exact h)
      rw [this]
      have := re_le_one_abs χ₂ n
      simp; linarith
    · have : χ₂ n = 0 := MulChar.map_nonunit _ (by rw [ZMod.isUnit_iff_coprime]; exact h)
      rw [this]
      have := re_le_one_abs χ₁ n
      simp; linarith

lemma four_pos {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (χ₁ : DirichletCharacter ℂ d₁)
    (χ₂ : DirichletCharacter ℂ d₂) (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1) (σ : ℝ) (hσ : 1 < σ) :
    0 ≤ -(logDeriv riemannZeta (σ : ℂ)).re - (logDeriv χ₁.LFunction (σ : ℂ)).re
      - (logDeriv χ₂.LFunction (σ : ℂ)).re
      - (logDeriv (χ₁.changeLevel (dvd_mul_right d₁ d₂) *
          χ₂.changeLevel (dvd_mul_left d₂ d₁)).LFunction (σ : ℂ)).re := by
  set ψ := χ₁.changeLevel (dvd_mul_right d₁ d₂) * χ₂.changeLevel (dvd_mul_left d₂ d₁) with hψ
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  have sZ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have s1 : LSeriesSummable (fun n => χ₁ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₁ hs
  have s2 : LSeriesSummable (fun n => χ₂ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₂ hs
  have s3 : LSeriesSummable (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hs
  have rZ : -(logDeriv riemannZeta (σ : ℂ)).re =
      ∑' n, (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    rw [← Complex.neg_re, neg_logDeriv_zeta hs, LSeries, Complex.re_tsum sZ]
  have r1 : -(logDeriv χ₁.LFunction (σ : ℂ)).re =
      ∑' n, (term (fun n => χ₁ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    rw [← Complex.neg_re, neg_logDeriv_L χ₁ hs, LSeries, Complex.re_tsum s1]
  have r2 : -(logDeriv χ₂.LFunction (σ : ℂ)).re =
      ∑' n, (term (fun n => χ₂ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    rw [← Complex.neg_re, neg_logDeriv_L χ₂ hs, LSeries, Complex.re_tsum s2]
  have r3 : -(logDeriv ψ.LFunction (σ : ℂ)).re =
      ∑' n, (term (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    rw [← Complex.neg_re, neg_logDeriv_L ψ hs, LSeries, Complex.re_tsum s3]
  have sZr := (Complex.reCLM.summable sZ)
  have s1r := (Complex.reCLM.summable s1)
  have s2r := (Complex.reCLM.summable s2)
  have s3r := (Complex.reCLM.summable s3)
  simp only [Complex.reCLM_apply] at sZr s1r s2r s3r
  have hterm : ∀ n : ℕ, 0 ≤ (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => χ₁ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => χ₂ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [term_zero]
    have hn0 : n ≠ 0 := hn.ne'
    rw [term_of_ne_zero hn0, term_of_ne_zero hn0, term_of_ne_zero hn0, term_of_ne_zero hn0]
    set lam : ℝ := ArithmeticFunction.vonMangoldt n with hlam
    have hlam0 : 0 ≤ lam := ArithmeticFunction.vonMangoldt_nonneg
    set p : ℝ := (n : ℝ) ^ σ with hp
    have hppos : 0 < p := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) σ
    have hP : (n : ℂ) ^ (σ : ℂ) = (p : ℂ) := by
      rw [hp, Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp
    rw [hP]
    have hk : ∀ z : ℂ, z * (lam : ℂ) / (p : ℂ) = ((lam / p : ℝ) : ℂ) * z := by
      intro z; push_cast; ring
    have hk1 : (lam : ℂ) / (p : ℂ) = ((lam / p : ℝ) : ℂ) * 1 := by push_cast; ring
    rw [hk1, hk, hk, hk, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    have hc := coef_nonneg χ₁ χ₂ h₁ h₂ n
    simp only [Complex.add_re] at hc
    have hlp : 0 ≤ lam / p := div_nonneg hlam0 hppos.le
    have : 0 ≤ lam / p * ((1 : ℂ).re + (χ₁ n).re + (χ₂ n).re + (ψ n).re) := mul_nonneg hlp hc
    linarith
  have hsum : 0 ≤ ∑' n, ((term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => χ₁ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => χ₂ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re) :=
    tsum_nonneg hterm
  rw [Summable.tsum_add ((sZr.add s1r).add s2r) s3r, Summable.tsum_add (sZr.add s1r) s2r,
    Summable.tsum_add sZr s1r, ← rZ, ← r1, ← r2, ← r3] at hsum
  linarith

lemma psi_ne_one {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (χ₁ : DirichletCharacter ℂ d₁)
    (χ₂ : DirichletCharacter ℂ d₂) (hp₁ : χ₁.IsPrimitive) (hp₂ : χ₂.IsPrimitive)
    (h₂ : χ₂ ^ 2 = 1) (hne : d₁ ≠ d₂) :
    χ₁.changeLevel (dvd_mul_right d₁ d₂) * χ₂.changeLevel (dvd_mul_left d₂ d₁) ≠ 1 := by
  intro h
  have hsq : (χ₂.changeLevel (dvd_mul_left d₂ d₁)) ^ 2 = 1 := by
    rw [← map_pow, h₂, map_one]
  have heq : χ₁.changeLevel (dvd_mul_right d₁ d₂) = χ₂.changeLevel (dvd_mul_left d₂ d₁) := by
    have h' := congrArg (· * χ₂.changeLevel (dvd_mul_left d₂ d₁)) h
    simp only [one_mul] at h'
    rw [mul_assoc, ← pow_two, hsq, mul_one] at h'
    exact h'
  have c := congrArg DirichletCharacter.conductor heq
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel] at c
  exact hne ((DirichletCharacter.isPrimitive_def χ₁).mp hp₁ ▸
    (DirichletCharacter.isPrimitive_def χ₂).mp hp₂ ▸ c)

lemma prim_ne_one {d : ℕ} [NeZero d] (hd : 1 < d) (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mp h
  have h2 : χ.conductor = d := hχ
  omega

-- the final inequality
lemma key {K L u v₁ v₂ : ℝ} (hK : 0 ≤ K) (hL : 1 ≤ L) (hu : u = 1 / (2 * (K + 1)) / L)
    (hv₁ : u < v₁) (hv₁' : v₁ < 5 / 4 * u) (hv₂ : u < v₂) (hv₂' : v₂ < 5 / 4 * u)
    (h : 0 ≤ 1 / u + K * L - 1 / v₁ - 1 / v₂) : False := by
  have hLp : 0 < L := by linarith
  have hup : 0 < u := by rw [hu]; positivity
  have hv1p : 0 < v₁ := by linarith
  have hv2p : 0 < v₂ := by linarith
  have f1 : 4 / 5 * (1 / u) < 1 / v₁ := by
    rw [show 4 / 5 * (1 / u) = 1 / (5 / 4 * u) by field_simp]
    exact one_div_lt_one_div_of_lt hv1p hv₁'
  have f2 : 4 / 5 * (1 / u) < 1 / v₂ := by
    rw [show 4 / 5 * (1 / u) = 1 / (5 / 4 * u) by field_simp]
    exact one_div_lt_one_div_of_lt hv2p hv₂'
  have h1u : 1 / u = 2 * (K + 1) * L := by rw [hu]; field_simp
  nlinarith

theorem glue : RA.H1 → RA.H2 → RA.H3 →
    OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Final.H2 := by
  rintro ⟨C1, hC1, hNZ⟩ ⟨C2, hC2, hOZ⟩ ⟨C3, hC3, hZP⟩
  set K : ℝ := C3 + 2 * C2 + 2 * C1 with hKdef
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  set δ : ℝ := 1 / (2 * (K + 1)) with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨δ / 4, by positivity, ?_⟩
  intro Q hQ d₁ _ d₂ _ hd₁ hd₂ hdQ₁ hdQ₂ χ₁ χ₂ hp₁ hp₂ hs₁ hs₂ β₁ β₂ hb₁ hb₁' hb₂ hb₂' hz₁ hz₂
  by_contra hne
  set L : ℝ := Real.log (2 * Q) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLp : 0 < L := by linarith
  set u : ℝ := δ / L with hudef
  have hup : 0 < u := by positivity
  have hule : u ≤ 1 / 2 := by
    rw [hudef, div_le_iff₀ hLp]; nlinarith
  set σ : ℝ := 1 + u with hσdef
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 2 := by linarith
  have hcL : δ / 4 / L = u / 4 := by rw [hudef]; ring
  rw [hcL] at hb₁ hb₂
  have hb78₁ : 7 / 8 < β₁ := by linarith
  have hb78₂ : 7 / 8 < β₂ := by linarith
  have hd1R : (1 : ℝ) < d₁ := by exact_mod_cast hd₁
  have hd2R : (1 : ℝ) < d₂ := by exact_mod_cast hd₂
  have hZ := hZP σ hσ1 hσ2
  have hA₁ := hOZ d₁ hd₁ χ₁ (prim_ne_one hd₁ χ₁ hp₁) (β₁ : ℂ) (by simpa using hb78₁)
    (by simpa using hb₁') hz₁ σ hσ1 hσ2
  have hA₂ := hOZ d₂ hd₂ χ₂ (prim_ne_one hd₂ χ₂ hp₂) (β₂ : ℂ) (by simpa using hb78₂)
    (by simpa using hb₂') hz₂ σ hσ1 hσ2
  simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_zero, zero_mul, add_zero,
    abs_zero, zero_add] at hA₁ hA₂
  have hm : 1 < d₁ * d₂ := by nlinarith
  have hB := hNZ (d₁ * d₂) hm _ (psi_ne_one χ₁ χ₂ hp₁ hp₂ hs₂ hne) σ 0 hσ1 hσ2
  simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] at hB
  have hP := four_pos χ₁ χ₂ hs₁ hs₂ σ hσ1
  have hl₁ : Real.log ((d₁ : ℝ) * 2) ≤ L :=
    Real.log_le_log (by positivity) (by linarith)
  have hl₂ : Real.log ((d₂ : ℝ) * 2) ≤ L :=
    Real.log_le_log (by positivity) (by linarith)
  have hl₃ : Real.log (((d₁ * d₂ : ℕ) : ℝ) * 2) ≤ 2 * L := by
    have h4 : ((d₁ * d₂ : ℕ) : ℝ) * 2 ≤ (2 * Q) ^ 2 := by
      push_cast
      have := mul_le_mul hdQ₁ hdQ₂ (by linarith) (by linarith)
      nlinarith
    calc Real.log (((d₁ * d₂ : ℕ) : ℝ) * 2) ≤ Real.log ((2 * Q) ^ 2) :=
          Real.log_le_log (by positivity) h4
      _ = 2 * L := by rw [Real.log_pow, hLdef]; push_cast; ring
  have hσu : σ - 1 = u := by rw [hσdef]; ring
  rw [hσu] at hZ
  have e1 : 0 ≤ 1 / u + K * L - 1 / (σ - β₁) - 1 / (σ - β₂) := by
    have t1 := mul_le_mul_of_nonneg_left hl₁ hC2.le
    have t2 := mul_le_mul_of_nonneg_left hl₂ hC2.le
    have t3 := mul_le_mul_of_nonneg_left hl₃ hC1.le
    have t4 : C3 ≤ C3 * L := by nlinarith
    have hKL : K * L = C3 * L + 2 * C2 * L + 2 * C1 * L := by rw [hKdef]; ring
    linarith
  exact key hK0 hL1 (by rw [hudef, hδdef]) (by rw [hσdef]; linarith) (by rw [hσdef]; linarith)
    (by rw [hσdef]; linarith) (by rw [hσdef]; linarith) e1

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.G
end



section
namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Final
open Filter Real Finset
open scoped Topology BigOperators
lemma ne_one_of_primitive {d : ℕ} [NeZero d] (hd : 1 < d) (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mp h
  rw [(DirichletCharacter.isPrimitive_def χ).mp hχ] at h1
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2
  obtain ⟨c1, hc1, Z⟩ := h1
  obtain ⟨c2, hc2, L⟩ := h2
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  intro Q hQ
  classical
  set c := min c1 c2 with hcdef
  have hcpos : 0 < c := lt_min hc1 hc2
  have hc1le : c ≤ c1 := min_le_left _ _
  have hc2le : c ≤ c2 := min_le_right _ _
  have hlog2 : 0 < Real.log (2 * Q) := Real.log_pos (by linarith)
  -- E d : d carries an exceptional real primitive character
  let E : ℕ → Prop := fun d => (1 < d ∧ (d : ℝ) ≤ Q) ∧
    ∃ (_ : NeZero d) (χ₀ : DirichletCharacter ℂ d),
      χ₀.IsPrimitive ∧ χ₀ ≠ 1 ∧ χ₀ ^ 2 = 1 ∧
      ∃ β₀ : ℝ, 1 - c / Real.log (2 * Q) < β₀ ∧ β₀ < 1 ∧
        χ₀.LFunction (β₀ : ℂ) = 0
  have key : ∀ (d : ℕ) [NeZero d], 1 < d → (d : ℝ) ≤ Q →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 1 - c / Real.log (Q * (|s.im| + 2)) < s.re →
          χ.LFunction s ≠ 0 ∨ E d := by
    intro d _ hd hdQ χ hχ s hs
    by_cases hL : χ.LFunction s = 0
    · right
      have hlogs : 0 < Real.log (Q * (|s.im| + 2)) :=
        Real.log_pos (by nlinarith [abs_nonneg s.im])
      have hs1 : 1 - c1 / Real.log (Q * (|s.im| + 2)) < s.re := by
        have : c / Real.log (Q * (|s.im| + 2)) ≤ c1 / Real.log (Q * (|s.im| + 2)) :=
          div_le_div_of_nonneg_right hc1le hlogs.le
        linarith
      obtain ⟨hsq, him, hre⟩ := Z Q hQ d hd hdQ χ hχ s hs1 hL
      have hseq : s = ((s.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
      refine ⟨⟨hd, hdQ⟩, inferInstance, χ, hχ, ne_one_of_primitive hd χ hχ, hsq, s.re, ?_, hre, ?_⟩
      · have hQ2 : Q * (|s.im| + 2) = 2 * Q := by rw [him]; simp; ring
        rw [hQ2] at hs
        exact hs
      · rw [← hseq]; exact hL
    · left; exact hL
  have hEL : ∀ d₁ d₂ : ℕ, E d₁ → E d₂ → d₁ = d₂ := by
    rintro d₁ d₂ ⟨⟨hd₁, hdQ₁⟩, hn₁, χ₁, hp₁, -, hs₁, β₁, hb₁, hb₁', hz₁⟩
      ⟨⟨hd₂, hdQ₂⟩, hn₂, χ₂, hp₂, -, hs₂, β₂, hb₂, hb₂', hz₂⟩
    have hle : c / Real.log (2 * Q) ≤ c2 / Real.log (2 * Q) :=
      div_le_div_of_nonneg_right hc2le hlog2.le
    exact @L Q hQ d₁ hn₁ d₂ hn₂ hd₁ hd₂ hdQ₁ hdQ₂ χ₁ χ₂ hp₁ hp₂ hs₁ hs₂ β₁ β₂
      (by linarith) hb₁' (by linarith) hb₂' hz₁ hz₂
  by_cases hE : ∃ d, E d
  · obtain ⟨d₀, hd₀⟩ := hE
    obtain ⟨⟨hd₀1, _⟩, hex⟩ := id hd₀
    refine ⟨d₀, Or.inr hex, ?_⟩
    intro d hNZ hd hdQ hdiv χ hχ s hs
    have : NeZero d := hNZ
    rcases key d hd hdQ χ hχ s hs with h | h
    · exact h
    · exfalso
      have heq := hEL d₀ d hd₀ h
      rcases hdiv with h' | h'
      · omega
      · exact h' (heq ▸ dvd_refl d₀)
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro d hNZ hd hdQ _ χ hχ s hs
    have : NeZero d := hNZ
    rcases key d hd hdQ χ hχ s hs with h | h
    · exact h
    · exact absurd ⟨d, h⟩ hE

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Final

end

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  have h1 := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RB.main OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b1sol OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b2sol OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b3sol
  have h2 := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RC.main OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b1sol OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b2sol OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.b3sol
  have h3 := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.zsol
  have h4 := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Mertens.h4_proof
  have hczf := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.ComplexZF.main h1 h2 h3 h4
  have hrzf := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.RealZF.main OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.twoZeroSol OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.PrincipalPole.main h3 h4
  have hsc := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.SingleChar.main hczf hrzf
  have hrep := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.G.glue h1 h2 h3
  exact OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1.Final.main hsc hrep
