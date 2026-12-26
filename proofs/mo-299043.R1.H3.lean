import OMAReductions.R_mo_299043_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

/-!
Step `mo-299043.R1.H3`: Eigenfunction Nonnegativity and Ultracontractive `L∞` Bound

Proves `OMA.R_mo_299043_R1.H3`: any `L²(speedMeasure 1)`-normalized `C²` solution of
`ψ''(x) - x³ ψ'(x) = -λ ψ(x)` satisfies `λ ≥ 0` and the uniform bound
`|ψ(x)| ≤ (3 + 2 √λ) exp((3/8)(4λ + 1)^(2/3))` for all `x ∈ ℝ`.
-/

namespace OMA.P_mo_299043_R1_H3

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal

noncomputable section

open OMA.S_mo_299043

private lemma speedMeasure_one_integrable_iff {g : ℝ → ℝ} :
    Integrable g (speedMeasure 1) ↔
      Integrable (fun x => Real.exp (-x ^ 4 / 4) * g x) volume := by
  unfold speedMeasure
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-1 * x ^ 4 / 4))) := by fun_prop
  have hlt : ∀ᵐ x ∂volume, ENNReal.ofReal (Real.exp (-1 * x ^ 4 / 4)) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff hm hlt]
  constructor <;> intro h <;> refine h.congr (Eventually.of_forall fun x => ?_)
  · dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]; ring_nf
  · dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]; ring_nf

private lemma hasDerivAt_exp_neg_quartic (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t ^ 4 / 4)) (-x ^ 3 * Real.exp (-x ^ 4 / 4)) x := by
  have h1 : HasDerivAt (fun t : ℝ => -t ^ 4 / 4) (-x ^ 3) x :=
    ((hasDerivAt_pow 4 x).neg.div_const 4).congr_deriv (by push_cast; ring)
  exact h1.exp.congr_deriv (by ring)

private lemma quartic_convex_step {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    x ^ 4 / 4 + x ^ 3 * (t - x) ≤ t ^ 4 / 4 := by
  have h : 0 ≤ (t - x) ^ 2 * (t ^ 2 + 2 * x * t + 3 * x ^ 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  nlinarith

private lemma exp_quartic_ge_pow_six {x : ℝ} (hx : 6 ≤ x) :
    x ^ 6 ≤ Real.exp (x ^ 4 / 4) := by
  have h0 : 0 ≤ x ^ 4 / 4 := by positivity
  have hsum := Real.sum_le_exp_of_nonneg h0 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at hsum
  norm_num [Nat.factorial] at hsum
  have hx2 : 32 ≤ x ^ 2 := by nlinarith
  have hx6 : 0 ≤ x ^ 6 := by positivity
  have h1 : x ^ 6 ≤ (x ^ 4 / 4) ^ 2 / 2 := by
    have : (x ^ 4 / 4) ^ 2 / 2 = x ^ 6 * (x ^ 2 / 32) := by ring
    rw [this]
    have : 1 ≤ x ^ 2 / 32 := by linarith
    nlinarith
  linarith

private lemma not_integrableOn_of_deriv_ge_exp {f f' : ℝ → ℝ} {a δ : ℝ}
    (hδ : 0 < δ) (hfa : 0 ≤ f a)
    (hf : ∀ x, a ≤ x → HasDerivAt f (f' x) x)
    (hderiv : ∀ x, a ≤ x → δ * Real.exp (x ^ 4 / 4) ≤ f' x) :
    ¬ IntegrableOn (fun x => Real.exp (-x ^ 4 / 4) * (f x) ^ 2) (Ici a) volume := by
  intro hint_vol
  have hf_cont : ContinuousOn f (Ici a) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (interior (Ici a)) := fun x hx => by
    rw [interior_Ici] at hx
    exact (hf x (le_of_lt hx)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a) hf_cont hf_diff ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hf x (le_of_lt hx)).deriv]
    exact le_trans (by positivity) (hderiv x (le_of_lt hx))
  set X₀ : ℝ := max (max a 1 + 1) 6
  set c₀ : ℝ := (δ * Real.exp (-1)) ^ 2
  have hc₀ : 0 < c₀ := by positivity
  have haX₀ : a ≤ X₀ := by linarith [le_max_left a 1, le_max_left (max a 1 + 1) 6]
  have hlower : ∀ x ∈ Ici X₀, c₀ ≤ Real.exp (-x ^ 4 / 4) * (f x) ^ 2 := by
    intro x hx
    have hx_ge : X₀ ≤ x := hx
    have hx6 : 6 ≤ x := le_trans (le_max_right _ _) hx_ge
    have hxa1 : max a 1 + 1 ≤ x := le_trans (le_max_left _ _) hx_ge
    have hx1 : 1 ≤ x := by linarith [le_max_right a 1]
    have hxpos : 0 < x := by linarith
    set y : ℝ := x - x⁻¹ ^ 3
    have hinv3_pos : 0 < x⁻¹ ^ 3 := by positivity
    have hinv3_le1 : x⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hxpos.le) (inv_le_one_of_one_le₀ hx1)
    have hay : a ≤ y := by linarith [le_max_left a 1]
    have hy0 : 0 ≤ y := by linarith
    have hyx : y < x := by linarith
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' hyx
      (hf_cont.mono fun z hz => le_trans hay hz.1)
      (fun z hz => hf z (le_trans hay (le_of_lt hz.1)))
    have hξ_ge_a : a ≤ ξ := le_trans hay (le_of_lt hξ_mem.1)
    have hξ_nn : 0 ≤ ξ := le_trans hy0 (le_of_lt hξ_mem.1)
    have hξ_step : x ^ 4 / 4 - 1 ≤ ξ ^ 4 / 4 := by
      have hconv := quartic_convex_step hξ_nn hxpos.le
      have hdx : x - ξ ≤ x⁻¹ ^ 3 := by linarith [hξ_mem.1]
      have hmul : x ^ 3 * (x - ξ) ≤ x ^ 3 * x⁻¹ ^ 3 :=
        mul_le_mul_of_nonneg_left hdx (by positivity)
      have hcancel : x ^ 3 * x⁻¹ ^ 3 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hxpos.ne', one_pow]
      linarith
    have hfy : 0 ≤ f y := le_trans hfa (hmono (Set.mem_Ici.mpr le_rfl) hay hay)
    have hfx_sub : δ * Real.exp (x ^ 4 / 4 - 1) * x⁻¹ ^ 3 ≤ f x - f y := by
      have hsub_eq : x - y = x⁻¹ ^ 3 := by dsimp [y]; ring
      have hd_ge : δ * Real.exp (x ^ 4 / 4 - 1) ≤ f' ξ :=
        le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hξ_step) hδ.le) (hderiv ξ hξ_ge_a)
      have hslope : f x - f y = f' ξ * x⁻¹ ^ 3 := by
        rw [← hsub_eq, hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hyx.ne')]
      rw [hslope]
      exact mul_le_mul_of_nonneg_right hd_ge hinv3_pos.le
    have hfx_ge : δ * Real.exp (-1) * x⁻¹ ^ 3 * Real.exp (x ^ 4 / 4) ≤ f x := by
      have hexp : Real.exp (x ^ 4 / 4 - 1) = Real.exp (-1) * Real.exp (x ^ 4 / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp] at hfx_sub
      linarith
    have hsq : (δ * Real.exp (-1) * x⁻¹ ^ 3 * Real.exp (x ^ 4 / 4)) ^ 2 ≤ (f x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hfx_ge 2
    have hmul_exp : Real.exp (-x ^ 4 / 4) * (δ * Real.exp (-1) * x⁻¹ ^ 3 * Real.exp (x ^ 4 / 4)) ^ 2 =
        c₀ * (x⁻¹ ^ 6 * Real.exp (x ^ 4 / 4)) := by
      have hcan : Real.exp (-x ^ 4 / 4) * Real.exp (x ^ 4 / 4) = 1 := by
        rw [← Real.exp_add, show -x ^ 4 / 4 + x ^ 4 / 4 = 0 by ring, Real.exp_zero]
      calc Real.exp (-x ^ 4 / 4) * (δ * Real.exp (-1) * x⁻¹ ^ 3 * Real.exp (x ^ 4 / 4)) ^ 2
          = c₀ * x⁻¹ ^ 6 * ((Real.exp (-x ^ 4 / 4) * Real.exp (x ^ 4 / 4)) * Real.exp (x ^ 4 / 4)) := by
            dsimp [c₀]; ring
        _ = c₀ * (x⁻¹ ^ 6 * Real.exp (x ^ 4 / 4)) := by rw [hcan, one_mul]; ring
    have hge1 : 1 ≤ x⁻¹ ^ 6 * Real.exp (x ^ 4 / 4) := by
      have h1 := mul_le_mul_of_nonneg_left (exp_quartic_ge_pow_six hx6) (show 0 ≤ x⁻¹ ^ 6 by positivity)
      have h2 : x⁻¹ ^ 6 * x ^ 6 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hxpos.ne', one_pow]
      linarith
    have hstep1 := mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg (-x ^ 4 / 4))
    rw [hmul_exp] at hstep1
    nlinarith
  have hconst_int : IntegrableOn (fun _ : ℝ => c₀) (Ici X₀) volume := by
    refine (hint_vol.mono_set (Ici_subset_Ici.mpr haX₀)).mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [Real.norm_of_nonneg hc₀.le]
    exact hlower x hx
  rw [integrableOn_const_iff] at hconst_int
  rcases hconst_int with hc0 | hfin
  · exact hc₀.ne' (enorm_eq_zero.mp hc0)
  · rw [Real.volume_Ici] at hfin
    exact lt_irrefl ⊤ hfin

/-! Step 1: Nonnegativity of the eigenvalue `lam ≥ 0` -/

private lemma ode_neg_absurd_right {lam : ℝ} (hlam : lam < 0) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ)
    (hode : ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x)
    (hint : Integrable (fun x => (ψ x) ^ 2) (speedMeasure 1))
    {x₀ : ℝ} (hx₀ : 0 < ψ x₀) (hd₀ : 0 ≤ deriv ψ x₀) : False := by
  have hd1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv ψ) := hψ.differentiable_deriv_two
  let K : ℝ → ℝ := fun x => Real.exp (-x ^ 4 / 4) * deriv ψ x
  have hK_deriv : ∀ x, HasDerivAt K (-lam * Real.exp (-x ^ 4 / 4) * ψ x) x := by
    intro x
    exact ((hasDerivAt_exp_neg_quartic x).mul (hd2 x).hasDerivAt).congr_deriv (by
      have ho : deriv (deriv ψ) x = x ^ 3 * deriv ψ x - lam * ψ x := by linarith [hode x]
      rw [ho]; ring)
  have hK_diff : Differentiable ℝ K := fun x => (hK_deriv x).differentiableAt
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hψ.continuous) x₀ hx₀
  set x₁ : ℝ := x₀ + r / 2
  have hx₀₁ : x₀ < x₁ := by dsimp [x₁]; linarith [hr]
  have hψ_pos_seg : ∀ x ∈ Icc x₀ x₁, 0 < ψ x := by
    intro x hx
    exact hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]; constructor <;> [linarith [hx.1, hr]; linarith [hx.2, hr, show x₁ = x₀ + r / 2 from rfl]]))
  have hK_x₁ : 0 < K x₁ := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope K (deriv K) hx₀₁
      hK_diff.continuous.continuousOn (fun z _ => (hK_diff z).hasDerivAt)
    have hK'ξ : deriv K ξ = -lam * Real.exp (-ξ ^ 4 / 4) * ψ ξ := (hK_deriv ξ).deriv
    have hψξ : 0 < ψ ξ := hψ_pos_seg ξ ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
    have hmlam : 0 < -lam := by linarith
    have hK'pos : 0 < deriv K ξ := by rw [hK'ξ]; positivity
    have hKx₀ : 0 ≤ K x₀ := mul_nonneg (Real.exp_nonneg _) hd₀
    have hdiff_pos : 0 < K x₁ - K x₀ := by
      have : K x₁ - K x₀ = deriv K ξ * (x₁ - x₀) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hx₀₁.ne')]
      rw [this]; exact mul_pos hK'pos (by linarith)
    linarith
  have hψ_pos_all : ∀ x, x₁ ≤ x → 0 < ψ x := by
    by_contra hnot; push Not at hnot
    let T : Set ℝ := {x : ℝ | x₁ ≤ x ∧ ψ x ≤ 0}
    have hTne : T.Nonempty := hnot
    have hTbdd : BddBelow T := ⟨x₁, fun _ hx => hx.1⟩
    set b : ℝ := sInf T
    have hx₁b : x₁ ≤ b := le_csInf hTne fun _ hx => hx.1
    have hTclosed : IsClosed T := isClosed_Ici.inter (isClosed_le hψ.continuous continuous_const)
    have hbT : b ∈ T := hTclosed.csInf_mem hTne hTbdd
    have hb_gt : x₁ < b := lt_of_le_of_ne hx₁b (fun heq => by
      have h1 := hψ_pos_seg x₁ ⟨hx₀₁.le, le_rfl⟩
      rw [heq] at h1; linarith [hbT.2])
    have hψ_nn_seg : ∀ x ∈ Icc x₁ b, 0 ≤ ψ x := by
      intro x hx
      by_cases hxb : x = b
      · rw [hxb]
        by_contra hlt; push Not at hlt
        obtain ⟨δ, hδ, hneg⟩ := Metric.isOpen_iff.mp (isOpen_lt hψ.continuous continuous_const) b hlt
        set x' : ℝ := max x₁ (b - δ / 2)
        have hx'T : x' ∈ T := ⟨le_max_left _ _, le_of_lt (hneg (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_lt]
          constructor
          · have : b - δ / 2 ≤ x' := le_max_right _ _; linarith [hδ]
          · have : x' ≤ b := max_le hx₁b (by linarith [hδ]); linarith [hδ])))⟩
        have hb_le : b ≤ x' := csInf_le hTbdd hx'T
        have hx'_lt : x' < b := max_lt hb_gt (by linarith [hδ])
        linarith
      · by_contra hle; push Not at hle
        exact not_lt_of_ge (csInf_le hTbdd ⟨hx.1, le_of_lt hle⟩) (lt_of_le_of_ne hx.2 hxb)
    have hK_mono : MonotoneOn K (Icc x₁ b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x₁ b) hK_diff.continuous.continuousOn
        hK_diff.differentiableOn ?_
      intro x hx; rw [interior_Icc] at hx; rw [(hK_deriv x).deriv]
      have hψx := hψ_nn_seg x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      have hmlam : 0 < -lam := by linarith
      positivity
    have hψ_mono : MonotoneOn ψ (Icc x₁ b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x₁ b) hψ.continuous.continuousOn
        hd1.differentiableOn ?_
      intro x hx; rw [interior_Icc] at hx
      have hKx : 0 < K x := lt_of_lt_of_le hK_x₁ (hK_mono (left_mem_Icc.mpr hx₁b)
        ⟨le_of_lt hx.1, le_of_lt hx.2⟩ (le_of_lt hx.1))
      have heq : deriv ψ x = K x * Real.exp (x ^ 4 / 4) := by
        dsimp [K]
        rw [mul_comm, ← mul_assoc, ← Real.exp_add,
          show x ^ 4 / 4 + -x ^ 4 / 4 = 0 by ring, Real.exp_zero, one_mul]
      rw [heq]; positivity
    linarith [hψ_mono (left_mem_Icc.mpr hx₁b) (right_mem_Icc.mpr hx₁b) hx₁b,
      hψ_pos_seg x₁ ⟨hx₀₁.le, le_rfl⟩, hbT.2]
  have hK_mono_all : MonotoneOn K (Ici x₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x₁) hK_diff.continuous.continuousOn
      hK_diff.differentiableOn ?_
    intro x hx; rw [interior_Ici] at hx; rw [(hK_deriv x).deriv]
    have hψx := hψ_pos_all x (le_of_lt hx)
    have hmlam : 0 < -lam := by linarith
    positivity
  have hderiv_ge : ∀ x, x₁ ≤ x → K x₁ * Real.exp (x ^ 4 / 4) ≤ deriv ψ x := by
    intro x hx
    have hKx : K x₁ ≤ K x := hK_mono_all (Set.mem_Ici.mpr le_rfl) hx hx
    have heq : deriv ψ x = K x * Real.exp (x ^ 4 / 4) := by
      dsimp [K]
      rw [mul_comm, ← mul_assoc, ← Real.exp_add,
        show x ^ 4 / 4 + -x ^ 4 / 4 = 0 by ring, Real.exp_zero, one_mul]
    rw [heq]
    exact mul_le_mul_of_nonneg_right hKx (Real.exp_nonneg _)
  exact not_integrableOn_of_deriv_ge_exp hK_x₁ (le_of_lt (hψ_pos_seg x₁ ⟨hx₀₁.le, le_rfl⟩))
    (fun x _ => (hd1 x).hasDerivAt) hderiv_ge (speedMeasure_one_integrable_iff.mp hint).integrableOn

private lemma speedMeasure_one_integrable_comp_neg {g : ℝ → ℝ}
    (hg : Integrable g (speedMeasure 1)) :
    Integrable (fun x => g (-x)) (speedMeasure 1) := by
  rw [speedMeasure_one_integrable_iff] at hg ⊢
  refine hg.comp_neg.congr (Eventually.of_forall fun x => ?_)
  have : -(-x) ^ 4 / 4 = -x ^ 4 / 4 := by ring
  simp [this]

private lemma ode_comp_neg {lam : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hode : ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x) :
    ContDiff ℝ 2 (fun x => ψ (-x)) ∧
      (∀ x, deriv (fun t => ψ (-t)) x = -deriv ψ (-x)) ∧
      (∀ x, deriv (deriv (fun t => ψ (-t))) x - x ^ 3 * deriv (fun t => ψ (-t)) x =
        -lam * ψ (-x)) := by
  have hc : ContDiff ℝ 2 (fun x => ψ (-x)) := hψ.comp contDiff_neg
  have hd1 : ∀ x, deriv (fun t => ψ (-t)) x = -deriv ψ (-x) := by
    intro x
    have h := (hψ.differentiable (by norm_num) (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
    have heq : (ψ ∘ Neg.neg) = fun t => ψ (-t) := rfl
    rw [heq] at h
    simpa using h.deriv
  have hd2 : ∀ x, deriv (deriv (fun t => ψ (-t))) x = deriv (deriv ψ) (-x) := by
    intro x
    have h1 := ((hψ.differentiable_deriv_two (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg
    have heq : (-(deriv ψ ∘ Neg.neg)) = deriv (fun t => ψ (-t)) := by
      ext t; exact (hd1 t).symm
    rw [heq] at h1
    simpa using h1.deriv
  refine ⟨hc, hd1, fun x => ?_⟩
  rw [hd2 x, hd1 x]
  have h := hode (-x)
  have hx3 : (-x) ^ 3 = -x ^ 3 := by ring
  rw [hx3] at h
  linarith

private lemma eigenvalue_nonneg {lam : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hode : ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x)
    (hint : Integrable (fun x => (ψ x) ^ 2) (speedMeasure 1))
    (hnorm : ∫ x, (ψ x) ^ 2 ∂(speedMeasure 1) = 1) : 0 ≤ lam := by
  by_contra hlt; push Not at hlt
  have hne : ∃ x₀, ψ x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have : ∫ x, (ψ x) ^ 2 ∂(speedMeasure 1) = 0 := by simp [hall]
    linarith
  rcases hne with ⟨x₀, hx₀⟩
  have hpos_case : ∀ (φ : ℝ → ℝ), ContDiff ℝ 2 φ →
      (∀ x, deriv (deriv φ) x - x ^ 3 * deriv φ x = -lam * φ x) →
      Integrable (fun x => (φ x) ^ 2) (speedMeasure 1) →
      ∀ y₀, 0 < φ y₀ → False := by
    intro φ hφ hode_φ hint_φ y₀ hy₀
    by_cases hd : 0 ≤ deriv φ y₀
    · exact ode_neg_absurd_right hlt hφ hode_φ hint_φ hy₀ hd
    · push Not at hd
      obtain ⟨hφc, hφd1, hφode⟩ := ode_comp_neg hφ hode_φ
      have hint_neg : Integrable (fun x => (φ (-x)) ^ 2) (speedMeasure 1) :=
        speedMeasure_one_integrable_comp_neg (g := fun x => (φ x) ^ 2) hint_φ
      have hd_pos : 0 ≤ deriv (fun t => φ (-t)) (-y₀) := by rw [hφd1 (-y₀), neg_neg]; linarith
      exact ode_neg_absurd_right hlt hφc hφode hint_neg (by simpa using hy₀) hd_pos
  rcases lt_or_gt_of_ne hx₀ with hneg | hpos
  · refine hpos_case (fun x => -ψ x) hψ.neg ?_ (by simpa using hint) x₀ (by linarith)
    intro x
    have hd1 : deriv (fun t => -ψ t) = fun t => -deriv ψ t := by
      ext t; exact ((hψ.differentiable (by norm_num) t).hasDerivAt.neg).deriv
    have hd2 : deriv (deriv (fun t => -ψ t)) x = -deriv (deriv ψ) x := by
      rw [hd1]; exact ((hψ.differentiable_deriv_two x).hasDerivAt.neg).deriv
    rw [hd2, hd1]; linarith [hode x]
  · exact hpos_case ψ hψ hode hint x₀ hpos

/-! Step 2: Caccioppoli energy bound and 1D Sobolev interior bound on `[-R, R]` -/

private lemma caccioppoli_piece {lam : ℝ} {ψ χ : ℝ → ℝ} {a b m : ℝ}
    (hψ : ContDiff ℝ 2 ψ)
    (hode : ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x)
    (hχ : ∀ x, HasDerivAt χ m x) :
    (∫ x in a..b, Real.exp (-x ^ 4 / 4) * (χ x) ^ 2 * (deriv ψ x) ^ 2) +
    2 * (∫ x in a..b, Real.exp (-x ^ 4 / 4) * (χ x * deriv ψ x) * (m * ψ x)) =
      (Real.exp (-b ^ 4 / 4) * deriv ψ b * (χ b) ^ 2 * ψ b -
       Real.exp (-a ^ 4 / 4) * deriv ψ a * (χ a) ^ 2 * ψ a) +
      lam * ∫ x in a..b, Real.exp (-x ^ 4 / 4) * (χ x) ^ 2 * (ψ x) ^ 2 := by
  have hd1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv ψ) := hψ.differentiable_deriv_two
  have hχ_cont : Continuous χ := Differentiable.continuous fun x => (hχ x).differentiableAt
  have hderiv_F : ∀ x, HasDerivAt
      (fun t => Real.exp (-t ^ 4 / 4) * deriv ψ t * (χ t) ^ 2 * ψ t)
      (Real.exp (-x ^ 4 / 4) * (χ x) ^ 2 * (deriv ψ x) ^ 2 +
       2 * (Real.exp (-x ^ 4 / 4) * (χ x * deriv ψ x) * (m * ψ x)) -
       lam * (Real.exp (-x ^ 4 / 4) * (χ x) ^ 2 * (ψ x) ^ 2)) x := by
    intro x
    have hK : HasDerivAt (fun t => Real.exp (-t ^ 4 / 4) * deriv ψ t)
        (-lam * Real.exp (-x ^ 4 / 4) * ψ x) x :=
      ((hasDerivAt_exp_neg_quartic x).mul (hd2 x).hasDerivAt).congr_deriv (by
        have ho : deriv (deriv ψ) x = x ^ 3 * deriv ψ x - lam * ψ x := by linarith [hode x]
        rw [ho]; ring)
    have hχ2 : HasDerivAt (fun t => (χ t) ^ 2) (2 * χ x * m) x :=
      ((hχ x).pow 2).congr_deriv (by push_cast; ring)
    exact ((hK.mul hχ2).mul (hd1 x).hasDerivAt).congr_deriv (by simp only [Pi.mul_apply]; ring)
  have hcA : Continuous (fun x => Real.exp (-x ^ 4 / 4) * (χ x) ^ 2 * (deriv ψ x) ^ 2) := by
    have : Continuous (deriv ψ) := hd2.continuous; fun_prop
  have hcB : Continuous (fun x => 2 * (Real.exp (-x ^ 4 / 4) * (χ x * deriv ψ x) * (m * ψ x))) := by
    have : Continuous (deriv ψ) := hd2.continuous
    have : Continuous ψ := hψ.continuous; fun_prop
  have hcC : Continuous (fun x => lam * (Real.exp (-x ^ 4 / 4) * (χ x) ^ 2 * (ψ x) ^ 2)) := by
    have : Continuous ψ := hψ.continuous; fun_prop
  have hiA := hcA.intervalIntegrable (μ := volume) a b
  have hiB := hcB.intervalIntegrable (μ := volume) a b
  have hiC := hcC.intervalIntegrable (μ := volume) a b
  have hiAB : IntervalIntegrable
      (fun x => Real.exp (-x ^ 4 / 4) * (χ x) ^ 2 * (deriv ψ x) ^ 2 +
        2 * (Real.exp (-x ^ 4 / 4) * (χ x * deriv ψ x) * (m * ψ x))) volume a b := hiA.add hiB
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun x _ => hderiv_F x) (hiAB.sub hiC)
  rw [intervalIntegral.integral_sub hiAB hiC, intervalIntegral.integral_add hiA hiB,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma caccioppoli_energy_bound {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 1 ≤ R) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ)
    (hode : ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x)
    (hint : Integrable (fun x => (ψ x) ^ 2) (speedMeasure 1))
    (hnorm : ∫ x, (ψ x) ^ 2 ∂(speedMeasure 1) = 1) :
    (∫ x in (-R)..R, (ψ x) ^ 2 ≤ Real.exp (R ^ 4 / 4)) ∧
    (∫ x in (-R)..R, (deriv ψ x) ^ 2 ≤ (lam + 2) * Real.exp (R ^ 4 / 4)) := by
  have hd1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv ψ) := hψ.differentiable_deriv_two
  have hcψ : Continuous ψ := hψ.continuous
  have hcdψ : Continuous (deriv ψ) := hd2.continuous
  let χ₁ : ℝ → ℝ := fun x => x + R + 1
  let χ₂ : ℝ → ℝ := fun _ => 1
  let χ₃ : ℝ → ℝ := fun x => R + 1 - x
  have h1 := caccioppoli_piece (a := -(R + 1)) (b := -R) (χ := χ₁) (m := 1) hψ hode
    (fun x => ((hasDerivAt_id x).add_const R).add_const 1)
  have h2 := caccioppoli_piece (a := -R) (b := R) (χ := χ₂) (m := 0) hψ hode
    (fun x => hasDerivAt_const x 1)
  have h3 := caccioppoli_piece (a := R) (b := R + 1) (χ := χ₃) (m := -1) hψ hode
    (fun x => (((hasDerivAt_id x).neg.const_add (R + 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by dsimp [χ₃]; ring)))
  have hb1 : χ₁ (-(R + 1)) = 0 := by dsimp [χ₁]; ring
  have hb2 : χ₁ (-R) = 1 := by dsimp [χ₁]; ring
  have hb3 : χ₃ R = 1 := by dsimp [χ₃]; ring
  have hb4 : χ₃ (R + 1) = 0 := by dsimp [χ₃]; ring
  have hpiece_le : ∀ (a b m : ℝ) (χ : ℝ → ℝ), a ≤ b → |m| ≤ 1 → Continuous χ →
      (1 / 2 : ℝ) * (∫ x in a..b, Real.exp (-x ^ 4 / 4) * (χ x) ^ 2 * (deriv ψ x) ^ 2) ≤
      (∫ x in a..b, Real.exp (-x ^ 4 / 4) * (χ x) ^ 2 * (deriv ψ x) ^ 2) +
      2 * (∫ x in a..b, Real.exp (-x ^ 4 / 4) * (χ x * deriv ψ x) * (m * ψ x)) +
      2 * (∫ x in a..b, Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2) := by
    intro a b m χ hab hm hχc
    have hc1 : Continuous (fun x => Real.exp (-x ^ 4 / 4) * (χ x) ^ 2 * (deriv ψ x) ^ 2) := by fun_prop
    have hc2 : Continuous (fun x => Real.exp (-x ^ 4 / 4) * (χ x * deriv ψ x) * (m * ψ x)) := by fun_prop
    have hc3 : Continuous (fun x => Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2) := by fun_prop
    have hnn : 0 ≤ ∫ x in a..b,
        ((1 / 2 : ℝ) * (Real.exp (-x ^ 4 / 4) * (χ x) ^ 2 * (deriv ψ x) ^ 2) +
         2 * (Real.exp (-x ^ 4 / 4) * (χ x * deriv ψ x) * (m * ψ x)) +
         2 * (Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2)) := by
      refine intervalIntegral.integral_nonneg hab fun x _ => ?_
      have he : 0 ≤ Real.exp (-x ^ 4 / 4) := Real.exp_nonneg _
      have hm2 : m ^ 2 ≤ 1 := by nlinarith [sq_abs m, abs_nonneg m]
      have hsq : 0 ≤ (1 / 2 : ℝ) * (χ x * deriv ψ x + 2 * m * ψ x) ^ 2 := by positivity
      have hdiff : (1 / 2 : ℝ) * ((χ x) ^ 2 * (deriv ψ x) ^ 2) +
          2 * ((χ x * deriv ψ x) * (m * ψ x)) + 2 * (ψ x) ^ 2 =
          (1 / 2 : ℝ) * (χ x * deriv ψ x + 2 * m * ψ x) ^ 2 + 2 * (1 - m ^ 2) * (ψ x) ^ 2 := by ring
      have hpos : 0 ≤ (1 / 2 : ℝ) * ((χ x) ^ 2 * (deriv ψ x) ^ 2) +
          2 * ((χ x * deriv ψ x) * (m * ψ x)) + 2 * (ψ x) ^ 2 := by
        rw [hdiff]; nlinarith [sq_nonneg (ψ x)]
      have hfac : (1 / 2 : ℝ) * (Real.exp (-x ^ 4 / 4) * (χ x) ^ 2 * (deriv ψ x) ^ 2) +
          2 * (Real.exp (-x ^ 4 / 4) * (χ x * deriv ψ x) * (m * ψ x)) +
          2 * (Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2) =
          Real.exp (-x ^ 4 / 4) * ((1 / 2 : ℝ) * ((χ x) ^ 2 * (deriv ψ x) ^ 2) +
          2 * ((χ x * deriv ψ x) * (m * ψ x)) + 2 * (ψ x) ^ 2) := by ring
      rw [hfac]; exact mul_nonneg he hpos
    have hi1 : IntervalIntegrable (fun x => (1 / 2 : ℝ) * (Real.exp (-x ^ 4 / 4) * (χ x) ^ 2 * (deriv ψ x) ^ 2)) volume a b :=
      (hc1.const_mul (1 / 2 : ℝ)).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun x => (2 : ℝ) * (Real.exp (-x ^ 4 / 4) * (χ x * deriv ψ x) * (m * ψ x))) volume a b :=
      (hc2.const_mul (2 : ℝ)).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun x => (2 : ℝ) * (Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2)) volume a b :=
      (hc3.const_mul (2 : ℝ)).intervalIntegrable a b
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hnn
    linarith
  have hp1 := hpiece_le (-(R + 1)) (-R) 1 χ₁ (by linarith) (by norm_num) (by fun_prop)
  have hp3 := hpiece_le R (R + 1) (-1) χ₃ (by linarith) (by norm_num) (by fun_prop)
  have h2_simp : (∫ x in (-R)..R, Real.exp (-x ^ 4 / 4) * (deriv ψ x) ^ 2) =
      (Real.exp (-R ^ 4 / 4) * deriv ψ R * ψ R -
       Real.exp (-(-R) ^ 4 / 4) * deriv ψ (-R) * ψ (-R)) +
      lam * ∫ x in (-R)..R, Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2 := by
    simpa [χ₂] using h2
  have h1_bd : Real.exp (-(-R) ^ 4 / 4) * deriv ψ (-R) * (χ₁ (-R)) ^ 2 * ψ (-R) -
      Real.exp (-(-(R + 1)) ^ 4 / 4) * deriv ψ (-(R + 1)) * (χ₁ (-(R + 1))) ^ 2 * ψ (-(R + 1)) =
      Real.exp (-(-R) ^ 4 / 4) * deriv ψ (-R) * ψ (-R) := by rw [hb1, hb2]; ring
  have h3_bd : Real.exp (-(R + 1) ^ 4 / 4) * deriv ψ (R + 1) * (χ₃ (R + 1)) ^ 2 * ψ (R + 1) -
      Real.exp (-R ^ 4 / 4) * deriv ψ R * (χ₃ R) ^ 2 * ψ R =
      -(Real.exp (-R ^ 4 / 4) * deriv ψ R * ψ R) := by rw [hb3, hb4]; ring
  rw [h1_bd] at h1
  rw [h3_bd] at h3
  have hnn1 : 0 ≤ (1 / 2 : ℝ) * ∫ x in (-(R + 1))..(-R), Real.exp (-x ^ 4 / 4) * (χ₁ x) ^ 2 * (deriv ψ x) ^ 2 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity)
  have hnn3 : 0 ≤ (1 / 2 : ℝ) * ∫ x in R..(R + 1), Real.exp (-x ^ 4 / 4) * (χ₃ x) ^ 2 * (deriv ψ x) ^ 2 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity)
  have hχ1_le : ∫ x in (-(R + 1))..(-R), Real.exp (-x ^ 4 / 4) * (χ₁ x) ^ 2 * (ψ x) ^ 2 ≤
      ∫ x in (-(R + 1))..(-R), Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun x => Real.exp (-x ^ 4 / 4) * (χ₁ x) ^ 2 * (ψ x) ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x => Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2).intervalIntegrable _ _) fun x hx => ?_
    have h0 : 0 ≤ χ₁ x := by dsimp [χ₁]; linarith [hx.1]
    have hle1 : χ₁ x ≤ 1 := by dsimp [χ₁]; linarith [hx.2]
    have hsq : (χ₁ x) ^ 2 ≤ 1 := pow_le_one₀ h0 hle1
    have hmul1 : Real.exp (-x ^ 4 / 4) * (χ₁ x) ^ 2 ≤ Real.exp (-x ^ 4 / 4) := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg (-x ^ 4 / 4))
    exact mul_le_mul_of_nonneg_right hmul1 (sq_nonneg (ψ x))
  have hχ3_le : ∫ x in R..(R + 1), Real.exp (-x ^ 4 / 4) * (χ₃ x) ^ 2 * (ψ x) ^ 2 ≤
      ∫ x in R..(R + 1), Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun x => Real.exp (-x ^ 4 / 4) * (χ₃ x) ^ 2 * (ψ x) ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x => Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2).intervalIntegrable _ _) fun x hx => ?_
    have h0 : 0 ≤ χ₃ x := by dsimp [χ₃]; linarith [hx.2]
    have hle1 : χ₃ x ≤ 1 := by dsimp [χ₃]; linarith [hx.1]
    have hsq : (χ₃ x) ^ 2 ≤ 1 := pow_le_one₀ h0 hle1
    have hmul3 : Real.exp (-x ^ 4 / 4) * (χ₃ x) ^ 2 ≤ Real.exp (-x ^ 4 / 4) := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg (-x ^ 4 / 4))
    exact mul_le_mul_of_nonneg_right hmul3 (sq_nonneg (ψ x))
  have htot_ψ : (∫ x in (-(R + 1))..(-R), Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2) +
      (∫ x in (-R)..R, Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2) +
      (∫ x in R..(R + 1), Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2) ≤ 1 := by
    have hcψ2 : Continuous (fun x => Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2) := by fun_prop
    rw [intervalIntegral.integral_add_adjacent_intervals (hcψ2.intervalIntegrable _ _) (hcψ2.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hcψ2.intervalIntegrable _ _) (hcψ2.intervalIntegrable _ _),
      intervalIntegral.integral_of_le (by linarith)]
    have hint_v : Integrable (fun x => Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2) volume :=
      speedMeasure_one_integrable_iff.mp hint
    have hvol_eq : ∫ x, Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2 ∂volume = 1 := by
      rw [← hnorm]; unfold speedMeasure
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; ext x
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]; ring_nf
    rw [← hvol_eq]
    exact setIntegral_le_integral hint_v (Eventually.of_forall fun _ => by positivity)
  have hE_weighted : ∫ x in (-R)..R, Real.exp (-x ^ 4 / 4) * (deriv ψ x) ^ 2 ≤ lam + 2 := by
    have hmid_nn : 0 ≤ ∫ x in (-R)..R, Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
    have hlam1 := mul_le_mul_of_nonneg_left hχ1_le hlam
    have hlam3 := mul_le_mul_of_nonneg_left hχ3_le hlam
    have htot_lam := mul_le_mul_of_nonneg_left htot_ψ hlam
    linarith
  have hψ_L2 : ∫ x in (-R)..R, (ψ x) ^ 2 ≤ Real.exp (R ^ 4 / 4) := by
    have h1' : ∫ x in (-R)..R, Real.exp (-R ^ 4 / 4) * (ψ x) ^ 2 ≤
        ∫ x in (-R)..R, Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((by fun_prop : Continuous fun x => Real.exp (-R ^ 4 / 4) * (ψ x) ^ 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x => Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2).intervalIntegrable _ _)
        fun x hx => ?_
      have hx4 : x ^ 4 ≤ R ^ 4 := by
        have hax : |x| ≤ R := abs_le.mpr hx
        have := pow_le_pow_left₀ (abs_nonneg x) hax 4
        have habs4 : |x| ^ 4 = x ^ 4 := by
          calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
            _ = (x ^ 2) ^ 2 := by rw [sq_abs]
            _ = x ^ 4 := by ring
        rwa [habs4] at this
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at h1'
    have hle1 : ∫ x in (-R)..R, Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2 ≤ 1 := by
      have h1nn : 0 ≤ ∫ x in (-(R + 1))..(-R), Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
      have h3nn : 0 ≤ ∫ x in R..(R + 1), Real.exp (-x ^ 4 / 4) * (ψ x) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left (le_trans h1' hle1) (Real.exp_nonneg (R ^ 4 / 4))
    have hcan : Real.exp (R ^ 4 / 4) * Real.exp (-R ^ 4 / 4) = 1 := by
      rw [← Real.exp_add, show R ^ 4 / 4 + -R ^ 4 / 4 = 0 by ring, Real.exp_zero]
    calc ∫ x in (-R)..R, (ψ x) ^ 2
        = (Real.exp (R ^ 4 / 4) * Real.exp (-R ^ 4 / 4)) * ∫ x in (-R)..R, (ψ x) ^ 2 := by rw [hcan, one_mul]
      _ = Real.exp (R ^ 4 / 4) * (Real.exp (-R ^ 4 / 4) * ∫ x in (-R)..R, (ψ x) ^ 2) := by ring
      _ ≤ Real.exp (R ^ 4 / 4) * 1 := hmul
      _ = Real.exp (R ^ 4 / 4) := mul_one _
  have hdψ_L2 : ∫ x in (-R)..R, (deriv ψ x) ^ 2 ≤ (lam + 2) * Real.exp (R ^ 4 / 4) := by
    have h1' : ∫ x in (-R)..R, Real.exp (-R ^ 4 / 4) * (deriv ψ x) ^ 2 ≤
        ∫ x in (-R)..R, Real.exp (-x ^ 4 / 4) * (deriv ψ x) ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((by fun_prop : Continuous fun x => Real.exp (-R ^ 4 / 4) * (deriv ψ x) ^ 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x => Real.exp (-x ^ 4 / 4) * (deriv ψ x) ^ 2).intervalIntegrable _ _)
        fun x hx => ?_
      have hx4 : x ^ 4 ≤ R ^ 4 := by
        have hax : |x| ≤ R := abs_le.mpr hx
        have := pow_le_pow_left₀ (abs_nonneg x) hax 4
        have habs4 : |x| ^ 4 = x ^ 4 := by
          calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
            _ = (x ^ 2) ^ 2 := by rw [sq_abs]
            _ = x ^ 4 := by ring
        rwa [habs4] at this
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at h1'
    have hmul := mul_le_mul_of_nonneg_left (le_trans h1' hE_weighted) (Real.exp_nonneg (R ^ 4 / 4))
    have hcan : Real.exp (R ^ 4 / 4) * Real.exp (-R ^ 4 / 4) = 1 := by
      rw [← Real.exp_add, show R ^ 4 / 4 + -R ^ 4 / 4 = 0 by ring, Real.exp_zero]
    calc ∫ x in (-R)..R, (deriv ψ x) ^ 2
        = (Real.exp (R ^ 4 / 4) * Real.exp (-R ^ 4 / 4)) * ∫ x in (-R)..R, (deriv ψ x) ^ 2 := by rw [hcan, one_mul]
      _ = Real.exp (R ^ 4 / 4) * (Real.exp (-R ^ 4 / 4) * ∫ x in (-R)..R, (deriv ψ x) ^ 2) := by ring
      _ ≤ Real.exp (R ^ 4 / 4) * (lam + 2) := hmul
      _ = (lam + 2) * Real.exp (R ^ 4 / 4) := by ring
  exact ⟨hψ_L2, hdψ_L2⟩

private lemma interior_bound {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 1 ≤ R) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ)
    (hode : ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x)
    (hint : Integrable (fun x => (ψ x) ^ 2) (speedMeasure 1))
    (hnorm : ∫ x, (ψ x) ^ 2 ∂(speedMeasure 1) = 1) :
    ∀ x ∈ Icc (-R) R, |ψ x| ≤ (3 + 2 * Real.sqrt lam) * Real.exp (R ^ 4 / 8) := by
  have hd1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv ψ) := hψ.differentiable_deriv_two
  have hcψ : Continuous ψ := hψ.continuous
  have hcdψ : Continuous (deriv ψ) := hd2.continuous
  obtain ⟨hψ_L2, hdψ_L2⟩ := caccioppoli_energy_bound hlam hR hψ hode hint hnorm
  set α : ℝ := Real.sqrt (lam + 2)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hα_sq : α ^ 2 = lam + 2 := Real.sq_sqrt (by linarith)
  intro x hx
  have hdiff_le : ∀ y ∈ Icc (-R) R, (ψ x) ^ 2 - (ψ y) ^ 2 ≤ 2 * α * Real.exp (R ^ 4 / 4) := by
    intro y hy
    have hftc : (ψ x) ^ 2 - (ψ y) ^ 2 = ∫ t in y..x, (2 * ψ t * deriv ψ t) := by
      have hd : ∀ t, HasDerivAt (fun s => (ψ s) ^ 2) (2 * ψ t * deriv ψ t) t := fun t =>
        ((hd1 t).hasDerivAt.pow 2).congr_deriv (by push_cast; ring)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((by fun_prop : Continuous fun t => 2 * ψ t * deriv ψ t).intervalIntegrable y x)).symm
    rw [hftc]
    have habs_int : ∫ t in y..x, (2 * ψ t * deriv ψ t) ≤
        ∫ t in (-R)..R, (α * (ψ t) ^ 2 + α⁻¹ * (deriv ψ t) ^ 2) := by
      have h1 : ∫ t in y..x, (2 * ψ t * deriv ψ t) ≤
          |∫ t in y..x, (2 * ψ t * deriv ψ t)| := le_abs_self _
      have h2 : |∫ t in y..x, (2 * ψ t * deriv ψ t)| ≤
          ∫ t in (min y x)..(max y x), |2 * ψ t * deriv ψ t| := by
        rcases le_total y x with hyx | hxy
        · rw [min_eq_left hyx, max_eq_right hyx]
          exact intervalIntegral.abs_integral_le_integral_abs hyx
        · rw [min_eq_right hxy, max_eq_left hxy, intervalIntegral.integral_symm, abs_neg]
          exact intervalIntegral.abs_integral_le_integral_abs hxy
      have h3 : ∫ t in (min y x)..(max y x), |2 * ψ t * deriv ψ t| ≤
          ∫ t in (-R)..R, |2 * ψ t * deriv ψ t| := by
        have hmin_ge : -R ≤ min y x := le_min hy.1 hx.1
        have hmax_le : max y x ≤ R := max_le hy.2 hx.2
        have hc : Continuous (fun t => |2 * ψ t * deriv ψ t|) := by fun_prop
        have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
          (a := -R) (b := min y x) (c := max y x)
          (hc.intervalIntegrable (μ := volume) _ _) (hc.intervalIntegrable (μ := volume) _ _)
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
          (a := -R) (b := max y x) (c := R)
          (hc.intervalIntegrable (μ := volume) _ _) (hc.intervalIntegrable (μ := volume) _ _)
        have hnn_l : 0 ≤ ∫ t in (-R)..(min y x), |2 * ψ t * deriv ψ t| :=
          intervalIntegral.integral_nonneg hmin_ge fun _ _ => abs_nonneg _
        have hnn_r : 0 ≤ ∫ t in (max y x)..R, |2 * ψ t * deriv ψ t| :=
          intervalIntegral.integral_nonneg hmax_le fun _ _ => abs_nonneg _
        linarith
      have h4 : ∫ t in (-R)..R, |2 * ψ t * deriv ψ t| ≤
          ∫ t in (-R)..R, (α * (ψ t) ^ 2 + α⁻¹ * (deriv ψ t) ^ 2) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((by fun_prop : Continuous fun t => |2 * ψ t * deriv ψ t|).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun t => α * (ψ t) ^ 2 + α⁻¹ * (deriv ψ t) ^ 2).intervalIntegrable _ _)
          fun t _ => ?_
        have hsq : 0 ≤ (Real.sqrt α * |ψ t| - (Real.sqrt α)⁻¹ * |deriv ψ t|) ^ 2 := sq_nonneg _
        have hsa : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα_pos.le
        have hcan : Real.sqrt α * (Real.sqrt α)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hα_pos).ne'
        have hexp : (Real.sqrt α * |ψ t| - (Real.sqrt α)⁻¹ * |deriv ψ t|) ^ 2 =
            α * (ψ t) ^ 2 + α⁻¹ * (deriv ψ t) ^ 2 - 2 * |ψ t| * |deriv ψ t| := by
          have h1 : (Real.sqrt α)⁻¹ ^ 2 = α⁻¹ := by rw [inv_pow, hsa]
          calc (Real.sqrt α * |ψ t| - (Real.sqrt α)⁻¹ * |deriv ψ t|) ^ 2
              = (Real.sqrt α ^ 2) * |ψ t| ^ 2 + ((Real.sqrt α)⁻¹ ^ 2) * |deriv ψ t| ^ 2 -
                2 * (Real.sqrt α * (Real.sqrt α)⁻¹) * (|ψ t| * |deriv ψ t|) := by ring
            _ = α * (ψ t) ^ 2 + α⁻¹ * (deriv ψ t) ^ 2 - 2 * |ψ t| * |deriv ψ t| := by
                rw [hsa, h1, hcan, sq_abs, sq_abs]; ring
        have habs2 : |2 * ψ t * deriv ψ t| = 2 * |ψ t| * |deriv ψ t| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t => α * (ψ t) ^ 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t => α⁻¹ * (deriv ψ t) ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at habs_int
    have hmul1 := mul_le_mul_of_nonneg_left hψ_L2 hα_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left hdψ_L2 (inv_nonneg.mpr hα_pos.le)
    have hcan : α⁻¹ * (lam + 2) = α := by
      rw [← hα_sq, sq, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
    have hsum2 : α * Real.exp (R ^ 4 / 4) + α⁻¹ * ((lam + 2) * Real.exp (R ^ 4 / 4)) =
        2 * α * Real.exp (R ^ 4 / 4) := by
      calc α * Real.exp (R ^ 4 / 4) + α⁻¹ * ((lam + 2) * Real.exp (R ^ 4 / 4))
          = α * Real.exp (R ^ 4 / 4) + (α⁻¹ * (lam + 2)) * Real.exp (R ^ 4 / 4) := by ring
        _ = 2 * α * Real.exp (R ^ 4 / 4) := by rw [hcan]; ring
    linarith
  have havg : ∫ y in (-R)..R, (ψ x) ^ 2 ≤
      ∫ y in (-R)..R, ((ψ y) ^ 2 + 2 * α * Real.exp (R ^ 4 / 4)) :=
    intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y => (ψ y) ^ 2 + 2 * α * Real.exp (R ^ 4 / 4)).intervalIntegrable _ _)
      fun y hy => by linarith [hdiff_le y hy]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun y => (ψ y) ^ 2).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul] at havg
  have h2R : (R - -R) = 2 * R := by ring
  rw [h2R] at havg
  have hψx_sq : (ψ x) ^ 2 ≤ (1 / 2 + 2 * α) * Real.exp (R ^ 4 / 4) := by
    have h1 : (2 * R) * (ψ x) ^ 2 ≤ Real.exp (R ^ 4 / 4) + (2 * R) * (2 * α * Real.exp (R ^ 4 / 4)) := by
      linarith
    have h2 : Real.exp (R ^ 4 / 4) ≤ (2 * R) * ((1 / 2 : ℝ) * Real.exp (R ^ 4 / 4)) := by
      have : (2 * R) * ((1 / 2 : ℝ) * Real.exp (R ^ 4 / 4)) = R * Real.exp (R ^ 4 / 4) := by ring
      rw [this]
      exact le_mul_of_one_le_left (Real.exp_nonneg _) hR
    have h3 : (2 * R) * (ψ x) ^ 2 ≤ (2 * R) * ((1 / 2 + 2 * α) * Real.exp (R ^ 4 / 4)) := by linarith
    exact le_of_mul_le_mul_left h3 (by linarith)
  have hcoef : 1 / 2 + 2 * α ≤ (3 + 2 * Real.sqrt lam) ^ 2 := by
    have hα_le : α ≤ Real.sqrt lam + 2 := by
      rw [show α = Real.sqrt (lam + 2) from rfl]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq : (Real.sqrt lam + 2) ^ 2 = lam + 4 * Real.sqrt lam + 4 := by
        calc (Real.sqrt lam + 2) ^ 2 = (Real.sqrt lam) ^ 2 + 4 * Real.sqrt lam + 4 := by ring
          _ = lam + 4 * Real.sqrt lam + 4 := by rw [Real.sq_sqrt hlam]
      linarith [Real.sqrt_nonneg lam]
    have hsq3 : (3 + 2 * Real.sqrt lam) ^ 2 = 9 + 12 * Real.sqrt lam + 4 * lam := by
      calc (3 + 2 * Real.sqrt lam) ^ 2 = 9 + 12 * Real.sqrt lam + 4 * (Real.sqrt lam) ^ 2 := by ring
        _ = 9 + 12 * Real.sqrt lam + 4 * lam := by rw [Real.sq_sqrt hlam]
    linarith [Real.sqrt_nonneg lam]
  have hsq_final : (ψ x) ^ 2 ≤ ((3 + 2 * Real.sqrt lam) * Real.exp (R ^ 4 / 8)) ^ 2 := by
    have hexp : (Real.exp (R ^ 4 / 8)) ^ 2 = Real.exp (R ^ 4 / 4) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [mul_pow, hexp]
    exact le_trans hψx_sq (mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _))
  have hrhs_nn : 0 ≤ (3 + 2 * Real.sqrt lam) * Real.exp (R ^ 4 / 8) := by positivity
  rw [← sq_abs] at hsq_final
  exact le_of_sq_le_sq hsq_final hrhs_nn

/-! Step 3: Barrier maximum principle for `|x| ≥ R` -/

private lemma barrier_bound_right {lam : ℝ} (hlam : 0 ≤ lam) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ)
    (hode : ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x)
    (hint : Integrable (fun x => (ψ x) ^ 2) (speedMeasure 1)) :
    ∀ x, (4 * lam + 1) ^ ((1 : ℝ) / 6) ≤ x →
      ψ x ≤ Real.exp (lam / ((4 * lam + 1) ^ ((1 : ℝ) / 6)) ^ 2) *
        max 0 (ψ ((4 * lam + 1) ^ ((1 : ℝ) / 6))) := by
  set R : ℝ := (4 * lam + 1) ^ ((1 : ℝ) / 6)
  set c : ℝ := lam / R ^ 2
  have hR_ge1 : 1 ≤ R := Real.one_le_rpow (by linarith) (by positivity)
  have hR_pos : 0 < R := by linarith
  have hR6 : R ^ 6 = 4 * lam + 1 := by
    dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have hcR2 : c * R ^ 2 = lam := by dsimp [c]; field_simp
  let w : ℝ → ℝ := fun x => Real.exp (c * (1 - R ^ 2 / x ^ 2))
  have hw_pos : ∀ x, 0 < w x := fun _ => Real.exp_pos _
  have hw_R : w R = 1 := by
    dsimp [w]; rw [div_self (pow_ne_zero 2 hR_pos.ne')]; simp
  have hw_bounds : ∀ x, R ≤ x → 1 ≤ w x ∧ w x ≤ Real.exp c := by
    intro x hx
    have hx_pos : 0 < x := by linarith
    have hR2x2 : R ^ 2 / x ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hx_pos)).mpr (pow_le_pow_left₀ hR_pos.le hx 2)
    have h0 : 0 ≤ c * (1 - R ^ 2 / x ^ 2) := mul_nonneg hc_nn (by linarith)
    have hle : c * (1 - R ^ 2 / x ^ 2) ≤ c := by
      have : 0 ≤ R ^ 2 / x ^ 2 := by positivity
      nlinarith
    exact ⟨Real.one_le_exp h0, Real.exp_le_exp.mpr hle⟩
  have hw_deriv1 : ∀ x, x ≠ 0 → HasDerivAt w ((2 * lam / x ^ 3) * w x) x := by
    intro x hx
    have hf : HasDerivAt (fun t : ℝ => c * (1 - R ^ 2 / t ^ 2)) (2 * lam / x ^ 3) x := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x :=
        (hasDerivAt_pow 2 x).congr_deriv (by push_cast; ring)
      have h2 : HasDerivAt (fun t : ℝ => R ^ 2 / t ^ 2) (-(R ^ 2 * (2 * x)) / (x ^ 2) ^ 2) x :=
        ((hasDerivAt_const x (R ^ 2)).div h1 (pow_ne_zero 2 hx)).congr_deriv (by ring)
      exact (((hasDerivAt_const x (1 : ℝ)).sub h2).const_mul c).congr_deriv (by
        rw [← hcR2]; field_simp; ring)
    exact hf.exp.congr_deriv (by ring)
  have hw_deriv2 : ∀ x, x ≠ 0 →
      HasDerivAt (fun t => (2 * lam / t ^ 3) * w t)
        ((-6 * lam / x ^ 4 + 4 * lam ^ 2 / x ^ 6) * w x) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => 2 * lam / t ^ 3) (-6 * lam / x ^ 4) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x :=
        (hasDerivAt_pow 3 x).congr_deriv (by push_cast; ring)
      exact ((hasDerivAt_const x (2 * lam)).div hp (pow_ne_zero 3 hx)).congr_deriv (by field_simp; ring)
    exact (h1.mul (hw_deriv1 x hx)).congr_deriv (by field_simp; ring)
  have hw_ineq : ∀ x, R ≤ x →
      0 ≤ x ^ 3 * ((2 * lam / x ^ 3) * w x) -
        ((-6 * lam / x ^ 4 + 4 * lam ^ 2 / x ^ 6) * w x) - lam * w x := by
    intro x hx
    have hx_pos : 0 < x := by linarith
    have hx6 : R ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ hR_pos.le hx 6
    have hfac : x ^ 3 * ((2 * lam / x ^ 3) * w x) -
        ((-6 * lam / x ^ 4 + 4 * lam ^ 2 / x ^ 6) * w x) - lam * w x =
        (lam + 6 * lam / x ^ 4 - 4 * lam ^ 2 / x ^ 6) * w x := by
      field_simp; ring
    rw [hfac]
    refine mul_nonneg ?_ (hw_pos x).le
    have h4 : 4 * lam ^ 2 / x ^ 6 ≤ lam := by
      rw [div_le_iff₀ (pow_pos hx_pos 6)]; nlinarith
    have h6 : 0 ≤ 6 * lam / x ^ 4 := by positivity
    linarith
  let q : ℝ → ℝ := fun x => ψ x / w x
  let H : ℝ → ℝ := fun x => Real.exp (-x ^ 4 / 4) * (deriv ψ x * w x - ψ x * ((2 * lam / x ^ 3) * w x))
  have hd1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv ψ) := hψ.differentiable_deriv_two
  have hq_deriv : ∀ x, x ≠ 0 → HasDerivAt q (H x * Real.exp (x ^ 4 / 4) / (w x) ^ 2) x := by
    intro x hx
    refine ((hd1 x).hasDerivAt.div (hw_deriv1 x hx) (hw_pos x).ne').congr_deriv ?_
    dsimp [H]
    have hcan : Real.exp (-x ^ 4 / 4) * Real.exp (x ^ 4 / 4) = 1 := by
      rw [← Real.exp_add, show -x ^ 4 / 4 + x ^ 4 / 4 = 0 by ring, Real.exp_zero]
    calc (deriv ψ x * w x - ψ x * (2 * lam / x ^ 3 * w x)) / w x ^ 2
        = (Real.exp (-x ^ 4 / 4) * Real.exp (x ^ 4 / 4)) *
          (deriv ψ x * w x - ψ x * (2 * lam / x ^ 3 * w x)) / w x ^ 2 := by rw [hcan, one_mul]
      _ = Real.exp (-x ^ 4 / 4) * (deriv ψ x * w x - ψ x * (2 * lam / x ^ 3 * w x)) *
          Real.exp (x ^ 4 / 4) / w x ^ 2 := by ring
  have hH_deriv : ∀ x, x ≠ 0 → HasDerivAt H
      (Real.exp (-x ^ 4 / 4) * (x ^ 3 * ((2 * lam / x ^ 3) * w x) -
        ((-6 * lam / x ^ 4 + 4 * lam ^ 2 / x ^ 6) * w x) - lam * w x) * ψ x) x := by
    intro x hx
    have hbr := ((hd2 x).hasDerivAt.mul (hw_deriv1 x hx)).sub
      ((hd1 x).hasDerivAt.mul (hw_deriv2 x hx))
    exact ((hasDerivAt_exp_neg_quartic x).mul hbr).congr_deriv (by
      simp only [Pi.sub_apply, Pi.mul_apply]
      have ho : deriv (deriv ψ) x = x ^ 3 * deriv ψ x - lam * ψ x := by linarith [hode x]
      rw [ho]; ring)
  have hq_le : ∀ x, R ≤ x → q x ≤ max 0 (ψ R) := by
    intro x₁ hx₁
    by_contra hgt; push Not at hgt
    set M₀ : ℝ := max 0 (ψ R)
    have hqR : q R ≤ M₀ := by dsimp [q]; rw [hw_R, div_one]; exact le_max_right 0 (ψ R)
    have hM₀_nn : 0 ≤ M₀ := le_max_left 0 (ψ R)
    have hq_cont : ContinuousOn q (Ici R) := fun x hx =>
      (hq_deriv x (by linarith [show R ≤ x from hx])).continuousAt.continuousWithinAt
    have hH_cont : ContinuousOn H (Ici R) := fun x hx =>
      (hH_deriv x (by linarith [show R ≤ x from hx])).continuousAt.continuousWithinAt
    let S : Set ℝ := {x : ℝ | R ≤ x ∧ x ≤ x₁ ∧ q x ≤ M₀}
    have hSne : S.Nonempty := ⟨R, le_rfl, hx₁, hqR⟩
    have hSbdd : BddAbove S := ⟨x₁, fun _ hx => hx.2.1⟩
    set a : ℝ := sSup S
    have hRa : R ≤ a := le_csSup hSbdd ⟨le_rfl, hx₁, hqR⟩
    have hax₁ : a ≤ x₁ := csSup_le hSne fun _ hx => hx.2.1
    have hSclosed : IsClosed S := by
      have h1 : S = Icc R x₁ ∩ {x : ℝ | x ∈ Ici R ∧ q x ≤ M₀} := by
        ext x; constructor <;> intro hx
        · exact ⟨⟨hx.1, hx.2.1⟩, hx.1, hx.2.2⟩
        · exact ⟨hx.1.1, hx.1.2, hx.2.2⟩
      rw [h1]
      exact isClosed_Icc.inter (hq_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic)
    have haS : a ∈ S := hSclosed.csSup_mem hSne hSbdd
    have hax₁_lt : a < x₁ := lt_of_le_of_ne hax₁ (fun heq => by rw [heq] at haS; linarith [haS.2.2])
    have hq_gt_M₀ : ∀ x ∈ Ioc a x₁, M₀ < q x := by
      intro x hx; by_contra hle; push Not at hle
      exact not_lt_of_ge (le_csSup hSbdd ⟨le_trans hRa (le_of_lt hx.1), hx.2, hle⟩) hx.1
    obtain ⟨x₂, hx₂_mem, hx₂_slope⟩ := exists_hasDerivAt_eq_slope q
      (fun x => H x * Real.exp (x ^ 4 / 4) / (w x) ^ 2) hax₁_lt
      (hq_cont.mono fun x hx => le_trans hRa hx.1)
      (fun z hz => hq_deriv z (by linarith [hz.1]))
    have hRx₂ : R ≤ x₂ := le_trans hRa (le_of_lt hx₂_mem.1)
    have hqx₂_pos : 0 < q x₂ := lt_of_le_of_lt hM₀_nn (hq_gt_M₀ x₂ ⟨hx₂_mem.1, le_of_lt hx₂_mem.2⟩)
    have hHx₂_pos : 0 < H x₂ := by
      have hdq_pos : 0 < H x₂ * Real.exp (x₂ ^ 4 / 4) / (w x₂) ^ 2 := by
        rw [hx₂_slope]; exact div_pos (by linarith [haS.2.2]) (by linarith)
      have hmul : 0 < H x₂ * Real.exp (x₂ ^ 4 / 4) :=
        (div_pos_iff_of_pos_right (sq_pos_of_pos (hw_pos x₂))).mp hdq_pos
      exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp hmul
    have hq_pos_all : ∀ x, x₂ ≤ x → 0 < q x := by
      by_contra hnot; push Not at hnot
      let T : Set ℝ := {x : ℝ | x₂ ≤ x ∧ q x ≤ 0}
      have hTne : T.Nonempty := hnot
      have hTbdd : BddBelow T := ⟨x₂, fun _ hx => hx.1⟩
      set b : ℝ := sInf T
      have hx₂b : x₂ ≤ b := le_csInf hTne fun _ hx => hx.1
      have hTclosed : IsClosed T := by
        have : T = Ici x₂ ∩ {x : ℝ | x ∈ Ici R ∧ q x ≤ 0} := by
          ext x; constructor <;> intro hx
          · exact ⟨hx.1, le_trans hRx₂ hx.1, hx.2⟩
          · exact ⟨hx.1, hx.2.2⟩
        rw [this]
        exact isClosed_Ici.inter (hq_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic)
      have hbT : b ∈ T := hTclosed.csInf_mem hTne hTbdd
      have hb_gt : x₂ < b := lt_of_le_of_ne hx₂b (fun heq => by rw [← heq] at hbT; linarith [hbT.2])
      have hq_nn_seg : ∀ x ∈ Icc x₂ b, 0 ≤ q x := by
        intro x hx
        by_cases hxb : x = b
        · rw [hxb]
          by_contra hlt; push Not at hlt
          have hqb_cont : ContinuousAt q b := (hq_deriv b (by linarith)).continuousAt
          obtain ⟨r, hr, hr_sub⟩ := Metric.eventually_nhds_iff.mp (hqb_cont.eventually (Iio_mem_nhds hlt))
          set x' : ℝ := max x₂ (b - r / 2)
          have hx'T : x' ∈ T := ⟨le_max_left _ _, le_of_lt (hr_sub (by
            rw [Real.dist_eq, abs_lt]
            constructor
            · have : b - r / 2 ≤ x' := le_max_right _ _; linarith [hr]
            · have : x' ≤ b := max_le hx₂b (by linarith [hr]); linarith [hr]))⟩
          linarith [csInf_le hTbdd hx'T, max_lt hb_gt (show b - r / 2 < b by linarith [hr])]
        · by_contra hlt; push Not at hlt
          exact not_lt_of_ge (csInf_le hTbdd ⟨hx.1, le_of_lt hlt⟩) (lt_of_le_of_ne hx.2 hxb)
      have hH_mono : MonotoneOn H (Icc x₂ b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc x₂ b)
          (hH_cont.mono fun x hx => le_trans hRx₂ hx.1)
          (fun x hx => (hH_deriv x (by rw [interior_Icc] at hx; linarith [hx.1])).differentiableAt.differentiableWithinAt) ?_
        intro x hx; rw [interior_Icc] at hx
        rw [(hH_deriv x (by linarith [hx.1])).deriv]
        have hψx : 0 ≤ ψ x := by
          have := hq_nn_seg x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
          dsimp [q] at this
          exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith [hw_pos x])
        exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hw_ineq x (by linarith [hx.1]))) hψx
      have hq_mono : MonotoneOn q (Icc x₂ b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc x₂ b)
          (hq_cont.mono fun x hx => le_trans hRx₂ hx.1)
          (fun x hx => (hq_deriv x (by rw [interior_Icc] at hx; linarith [hx.1])).differentiableAt.differentiableWithinAt) ?_
        intro x hx; rw [interior_Icc] at hx
        rw [(hq_deriv x (by linarith [hx.1])).deriv]
        have hHx : 0 ≤ H x := le_trans hHx₂_pos.le
          (hH_mono (left_mem_Icc.mpr hx₂b) ⟨le_of_lt hx.1, le_of_lt hx.2⟩ (le_of_lt hx.1))
        positivity
      linarith [hq_mono (left_mem_Icc.mpr hx₂b) (right_mem_Icc.mpr hx₂b) hx₂b, hbT.2]
    have hH_mono_all : MonotoneOn H (Ici x₂) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici x₂)
        (hH_cont.mono fun x hx => le_trans hRx₂ hx)
        (fun x hx => (hH_deriv x (by rw [interior_Ici] at hx; linarith [Set.mem_Ioi.mp hx])).differentiableAt.differentiableWithinAt) ?_
      intro x hx; rw [interior_Ici] at hx
      have hx_gt : x₂ < x := Set.mem_Ioi.mp hx
      rw [(hH_deriv x (by linarith)).deriv]
      have hψx : 0 ≤ ψ x := by
        have := (hq_pos_all x (le_of_lt hx_gt)).le
        dsimp [q] at this
        exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith [hw_pos x])
      exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hw_ineq x (by linarith))) hψx
    have hq_deriv_ge : ∀ x, x₂ ≤ x →
        (H x₂ / (Real.exp c) ^ 2) * Real.exp (x ^ 4 / 4) ≤ H x * Real.exp (x ^ 4 / 4) / (w x) ^ 2 := by
      intro x hx
      have hHx : H x₂ ≤ H x := hH_mono_all (Set.mem_Ici.mpr le_rfl) hx hx
      have hwx : (w x) ^ 2 ≤ (Real.exp c) ^ 2 :=
        pow_le_pow_left₀ (hw_pos x).le (hw_bounds x (le_trans hRx₂ hx)).2 2
      have hdiv : H x₂ / (Real.exp c) ^ 2 ≤ H x / (w x) ^ 2 :=
        le_trans (div_le_div_of_nonneg_left hHx₂_pos.le (sq_pos_of_pos (hw_pos x)) hwx)
          (div_le_div_of_nonneg_right hHx (sq_nonneg _))
      calc H x₂ / (Real.exp c) ^ 2 * Real.exp (x ^ 4 / 4)
          ≤ H x / (w x) ^ 2 * Real.exp (x ^ 4 / 4) :=
            mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg _)
        _ = H x * Real.exp (x ^ 4 / 4) / (w x) ^ 2 := by ring
    have hq_int : IntegrableOn (fun x => Real.exp (-x ^ 4 / 4) * (q x) ^ 2) (Ici x₂) volume := by
      have hint_v := (speedMeasure_one_integrable_iff.mp hint).integrableOn (s := Ici x₂)
      have hq_meas : AEStronglyMeasurable (fun x => Real.exp (-x ^ 4 / 4) * (q x) ^ 2) (volume.restrict (Ici x₂)) :=
        ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 4 / 4)).continuousOn.mul
          ((hq_cont.mono fun x hx => le_trans hRx₂ hx).pow 2)).aestronglyMeasurable measurableSet_Ici
      refine hint_v.mono' hq_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
      have hw1 : 1 ≤ w x := (hw_bounds x (le_trans hRx₂ hx)).1
      have hq2 : (q x) ^ 2 ≤ (ψ x) ^ 2 := by
        dsimp [q]; rw [div_pow]; exact div_le_self (sq_nonneg _) (by nlinarith)
      exact mul_le_mul_of_nonneg_left hq2 (Real.exp_nonneg (-x ^ 4 / 4))
    exact not_integrableOn_of_deriv_ge_exp (div_pos hHx₂_pos (sq_pos_of_pos (Real.exp_pos c)))
      hqx₂_pos.le (fun x hx => hq_deriv x (by linarith)) hq_deriv_ge hq_int
  intro x hx
  have h1 := hq_le x hx
  have hw_le := (hw_bounds x hx).2
  have hψx : ψ x = w x * q x := by dsimp [q]; field_simp [(hw_pos x).ne']
  rw [hψx]
  have h2 : w x * q x ≤ w x * max 0 (ψ R) := mul_le_mul_of_nonneg_left h1 (hw_pos x).le
  have h3 : w x * max 0 (ψ R) ≤ Real.exp c * max 0 (ψ R) :=
    mul_le_mul_of_nonneg_right hw_le (le_max_left 0 (ψ R))
  linarith

private lemma main : OMA.R_mo_299043_R1.H3 := by
  intro lam ψ hψ hode hint hnorm
  have hlam : 0 ≤ lam := eigenvalue_nonneg hψ hode hint hnorm
  refine ⟨hlam, ?_⟩
  set R : ℝ := (4 * lam + 1) ^ ((1 : ℝ) / 6)
  set c : ℝ := lam / R ^ 2
  have hR_ge1 : 1 ≤ R := Real.one_le_rpow (by linarith) (by positivity)
  have hR_pos : 0 < R := by linarith
  have hR4 : R ^ 4 = (4 * lam + 1) ^ ((2 : ℝ) / 3) := by
    dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hR2 : R ^ 2 = (4 * lam + 1) ^ ((1 : ℝ) / 3) := by
    dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hexp_comb : R ^ 4 / 8 + c ≤ (3 / 8 : ℝ) * (4 * lam + 1) ^ ((2 : ℝ) / 3) := by
    have hc_le : c ≤ (1 / 4 : ℝ) * (4 * lam + 1) ^ ((2 : ℝ) / 3) := by
      dsimp [c]
      rw [hR2, div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      have hmul : (4 * lam + 1) ^ ((2 : ℝ) / 3) * (4 * lam + 1) ^ ((1 : ℝ) / 3) = 4 * lam + 1 := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      linarith [show (1 / 4 : ℝ) * (4 * lam + 1) ^ ((2 : ℝ) / 3) * (4 * lam + 1) ^ ((1 : ℝ) / 3) =
        (1 / 4 : ℝ) * (4 * lam + 1) by rw [mul_assoc, hmul]]
    rw [hR4]; linarith
  have hint_bd := interior_bound hlam hR_ge1 hψ hode hint hnorm
  have hψR_bd : |ψ R| ≤ (3 + 2 * Real.sqrt lam) * Real.exp (R ^ 4 / 8) :=
    hint_bd R ⟨by linarith, le_rfl⟩
  have hψnegR_bd : |ψ (-R)| ≤ (3 + 2 * Real.sqrt lam) * Real.exp (R ^ 4 / 8) :=
    hint_bd (-R) ⟨le_rfl, by linarith⟩
  have hright_abs : ∀ x, R ≤ x → |ψ x| ≤ Real.exp c * |ψ R| := by
    intro x hx
    have hpos := barrier_bound_right hlam hψ hode hint x hx
    have hneg_ode : ∀ t, deriv (deriv (fun s => -ψ s)) t - t ^ 3 * deriv (fun s => -ψ s) t =
        -lam * (-ψ t) := by
      intro t
      have hd1 : deriv (fun s => -ψ s) = fun s => -deriv ψ s := by
        ext s; exact ((hψ.differentiable (by norm_num) s).hasDerivAt.neg).deriv
      have hd2 : deriv (deriv (fun s => -ψ s)) t = -deriv (deriv ψ) t := by
        rw [hd1]; exact ((hψ.differentiable_deriv_two t).hasDerivAt.neg).deriv
      rw [hd2, hd1]; linarith [hode t]
    have hneg := barrier_bound_right hlam hψ.neg hneg_ode (by simpa using hint) x hx
    rw [abs_le]
    have hm1 : max 0 (ψ R) ≤ |ψ R| := max_le (abs_nonneg _) (le_abs_self _)
    have hm2 : max 0 (-ψ R) ≤ |ψ R| := max_le (abs_nonneg _) (neg_le_abs _)
    exact ⟨by nlinarith [Real.exp_nonneg c], by nlinarith [Real.exp_nonneg c]⟩
  have hleft_abs : ∀ x, x ≤ -R → |ψ x| ≤ Real.exp c * |ψ (-R)| := by
    intro x hx
    obtain ⟨hψc, _, hψode⟩ := ode_comp_neg hψ hode
    have hint_neg : Integrable (fun t => (ψ (-t)) ^ 2) (speedMeasure 1) :=
      speedMeasure_one_integrable_comp_neg (g := fun t => (ψ t) ^ 2) hint
    have hpos := barrier_bound_right hlam hψc hψode hint_neg (-x) (by linarith)
    have hneg_ode : ∀ t, deriv (deriv (fun s => -ψ (-s))) t - t ^ 3 * deriv (fun s => -ψ (-s)) t =
        -lam * (-ψ (-t)) := by
      intro t
      have hd1 : deriv (fun s => -ψ (-s)) = fun s => -deriv (fun u => ψ (-u)) s := by
        ext s; exact ((hψc.differentiable (by norm_num) s).hasDerivAt.neg).deriv
      have hd2 : deriv (deriv (fun s => -ψ (-s))) t = -deriv (deriv (fun u => ψ (-u))) t := by
        rw [hd1]; exact ((hψc.differentiable_deriv_two t).hasDerivAt.neg).deriv
      rw [hd2, hd1]; linarith [hψode t]
    have hneg := barrier_bound_right hlam hψc.neg hneg_ode (by simpa using hint_neg) (-x) (by linarith)
    simp only [neg_neg] at hpos hneg
    rw [abs_le]
    have hm1 : max 0 (ψ (-R)) ≤ |ψ (-R)| := max_le (abs_nonneg _) (le_abs_self _)
    have hm2 : max 0 (-ψ (-R)) ≤ |ψ (-R)| := max_le (abs_nonneg _) (neg_le_abs _)
    exact ⟨by nlinarith [Real.exp_nonneg c], by nlinarith [Real.exp_nonneg c]⟩
  intro x
  have hcombine : Real.exp c * ((3 + 2 * Real.sqrt lam) * Real.exp (R ^ 4 / 8)) ≤
      (3 + 2 * Real.sqrt lam) * Real.exp ((3 / 8) * (4 * lam + 1) ^ ((2 : ℝ) / 3)) := by
    calc Real.exp c * ((3 + 2 * Real.sqrt lam) * Real.exp (R ^ 4 / 8))
        = (3 + 2 * Real.sqrt lam) * (Real.exp (R ^ 4 / 8) * Real.exp c) := by ring
      _ = (3 + 2 * Real.sqrt lam) * Real.exp (R ^ 4 / 8 + c) := by rw [← Real.exp_add]
      _ ≤ (3 + 2 * Real.sqrt lam) * Real.exp ((3 / 8) * (4 * lam + 1) ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_comb) (by positivity)
  by_cases h1 : x ≤ -R
  · exact le_trans (hleft_abs x h1) (le_trans (mul_le_mul_of_nonneg_left hψnegR_bd (Real.exp_nonneg _)) hcombine)
  · by_cases h2 : R ≤ x
    · exact le_trans (hright_abs x h2) (le_trans (mul_le_mul_of_nonneg_left hψR_bd (Real.exp_nonneg _)) hcombine)
    · push Not at h1 h2
      have h3 := hint_bd x ⟨le_of_lt h1, le_of_lt h2⟩
      have h4 : Real.exp (R ^ 4 / 8) ≤ Real.exp ((3 / 8) * (4 * lam + 1) ^ ((2 : ℝ) / 3)) :=
        Real.exp_le_exp.mpr (by linarith [show 0 ≤ c by dsimp [c]; positivity])
      exact le_trans h3 (mul_le_mul_of_nonneg_left h4 (by positivity))

end

end OMA.P_mo_299043_R1_H3

theorem OMA.solution : OMA.R_mo_299043_R1.H3 := OMA.P_mo_299043_R1_H3.main
