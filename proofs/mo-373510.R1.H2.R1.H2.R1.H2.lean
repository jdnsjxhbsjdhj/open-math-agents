import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1

-- Credit: @PythonProgrammer77 (Codex, GPT-6)
/-!
# Finiteness of critical values for a compact complex surface mapping to a curve

Work locally in a pair of charts. If the map is nonconstant as a germ, a
directional derivative gives an analytic equation containing its critical
locus and regular in the chosen direction. Weierstrass preparation gives a
monic polynomial. After ramification, extract one analytic branch, divide
it out and recurse on the remaining degree. Along each arc through the
origin the composite has isolated stationary points or is locally constant.
Consequently each chart neighborhood can be shrunk to contribute at most one
critical value, and compactness supplies a finite cover.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/659ef23bcdfdd72f7cee59585391cf9111265248/proofs/mo-232728.lean#L12-L1796 (via LTS Wiki)
-- Weierstrass preparation from atlas-lean, revision 035e1808ca0c8983682b74153a02628d616d77ce.
-- The portion below is reproduced from the Apache-2.0 adaptation in mo-232728.
section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


open scoped Topology

open scoped ContDiff ENNReal NNReal

/-!
# Weierstrass preparation theorem in `E × ℂ`
-/

namespace MathlibExt.Analysis.Complex.WeierstrassPreparationWanted

/-- Uniform Cauchy-type bound for a re-centered power series. -/
private theorem wprep_changeOrigin_norm_le {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {W F : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : FormalMultilinearSeries 𝕜 W F) {r₁ r' : ℝ≥0} (hr' : 0 < r')
    (hr : (r₁ : ℝ≥0∞) + (r' : ℝ≥0∞) < p.radius) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : W), ‖y‖ ≤ (r₁ : ℝ) →
      ∀ k : ℕ, ‖p.changeOrigin y k‖ ≤ C / (r' : ℝ) ^ k := by
  have hsumm : Summable (fun s : (Σ k l : ℕ,
      { s : Finset (Fin (k + l)) // s.card = l }) =>
      ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1) :=
    p.changeOriginSeries_summable_aux₁ hr
  refine ⟨((∑' s : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
      ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1 : ℝ≥0) : ℝ),
    NNReal.coe_nonneg _, fun y hy k => ?_⟩
  have hy1 : ‖y‖₊ ≤ r₁ := NNReal.coe_le_coe.mpr hy
  have hylt : (‖y‖₊ : ℝ≥0∞) < p.radius := by
    have h1 : (‖y‖₊ : ℝ≥0∞) ≤ (r₁ : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hy1
    have h2 : (r₁ : ℝ≥0∞) + 0 < (r₁ : ℝ≥0∞) + (r' : ℝ≥0∞) := by
      have h2' : r₁ + 0 < r₁ + r' := add_lt_add_right hr' r₁
      exact_mod_cast h2'
    calc (‖y‖₊ : ℝ≥0∞) ≤ (r₁ : ℝ≥0∞) + 0 := by rwa [add_zero]
      _ < (r₁ : ℝ≥0∞) + (r' : ℝ≥0∞) := h2
      _ < p.radius := hr
  have hfib : Summable (fun s : (Σ l : ℕ,
      { s : Finset (Fin (k + l)) // s.card = l }) =>
      ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1) :=
    p.changeOriginSeries_summable_aux₂ hylt k
  have hfib' : Summable (fun s : (Σ l : ℕ,
      { s : Finset (Fin (k + l)) // s.card = l }) =>
      ‖p (k + s.1)‖₊ * r₁ ^ s.1 * r' ^ k) :=
    (NNReal.summable_sigma.1 hsumm).1 k
  have hle_fib : (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
      ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1 * r' ^ k)
      ≤ (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
        ‖p (k + s.1)‖₊ * r₁ ^ s.1 * r' ^ k) := by
    apply Summable.tsum_le_tsum _ (hfib.mul_right _) hfib'
    intro s
    apply mul_le_mul_left _ _
    apply mul_le_mul_right _ _
    exact pow_le_pow_left₀ zero_le hy1 _
  have hnn := p.nnnorm_changeOrigin_le k hylt
  have hfib_le_total : (∑' s : (Σ l : ℕ,
      { s : Finset (Fin (k + l)) // s.card = l }),
      ‖p (k + s.1)‖₊ * r₁ ^ s.1 * r' ^ k)
      ≤ (∑' s : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
        ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1) := by
    have hinj : Function.Injective (@Sigma.mk ℕ
        (fun k' => Σ l : ℕ, { s : Finset (Fin (k' + l)) // s.card = l }) k) :=
      sigma_mk_injective
    calc (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
          ‖p (k + s.1)‖₊ * r₁ ^ s.1 * r' ^ k)
        = (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
          (fun t : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }) =>
            ‖p (t.1 + t.2.1)‖₊ * r₁ ^ t.2.1 * r' ^ t.1) (Sigma.mk k s)) := rfl
      _ ≤ (∑' t : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
          ‖p (t.1 + t.2.1)‖₊ * r₁ ^ t.2.1 * r' ^ t.1) :=
        NNReal.tsum_comp_le_tsum_of_inj hsumm hinj
  have key : ‖p.changeOrigin y k‖₊ * r' ^ k ≤
      (∑' s : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
        ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1) := by
    calc ‖p.changeOrigin y k‖₊ * r' ^ k
        ≤ (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
            ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1) * r' ^ k :=
          mul_le_mul_left hnn _
      _ = (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
            ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1 * r' ^ k) :=
          (NNReal.tsum_mul_right _ _).symm
      _ ≤ _ := hle_fib.trans hfib_le_total
  have hle : ‖p.changeOrigin y k‖₊ ≤
      (∑' s : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
        ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1) / r' ^ k :=
    (le_div_iff₀ (pow_pos hr' k)).mpr key
  have hleR := NNReal.coe_le_coe.mpr hle
  rw [NNReal.coe_div, NNReal.coe_pow] at hleR
  exact hleR

/-- Term-by-term integration of a re-centered series along an arc. -/
private theorem wprep_hasSum_arc_integral_changeOrigin
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (H : V × ℂ → ℂ) (p : FormalMultilinearSeries ℂ (V × ℂ) ℂ)
    (v₀ : V) (ζ₁ : ℂ) (r : ℝ≥0∞)
    (hH : HasFPowerSeriesOnBall H p (v₀, ζ₁) r)
    (s : ℝ≥0) (hs0 : 0 < s) (hss : ((s + s : ℝ≥0) : ℝ≥0∞) < r)
    (c : ℂ) (R : ℝ) (θ₁ θ₂ : ℝ)
    (hcov : ∀ θ ∈ Set.uIcc θ₁ θ₂, ‖circleMap c R θ - ζ₁‖ ≤ (s : ℝ))
    (h : V) (hh : ‖h‖ < (s : ℝ)) :
    HasSum (fun k : ℕ => ∫ θ in θ₁..θ₂,
        deriv (circleMap c R) θ • ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k)
          fun _ => (h, (0 : ℂ))))
      (∫ θ in θ₁..θ₂, deriv (circleMap c R) θ • H (v₀ + h, circleMap c R θ)) := by
  have hrad : (0:ℝ≥0∞) < p.radius :=
    lt_of_le_of_lt zero_le (lt_of_lt_of_le hss hH.r_le)
  have hs_lt_radius : ((s : ℝ≥0) : ℝ≥0∞) < p.radius := by
    have h1 : ((s : ℝ≥0) : ℝ≥0∞) ≤ (((s + s : ℝ≥0))) := by
      rw [ENNReal.coe_add]
      exact le_add_of_nonneg_right zero_le
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hss hH.r_le)
  have hradius : (s : ℝ≥0∞) + (s : ℝ≥0∞) < p.radius := by
    have h := lt_of_lt_of_le hss hH.r_le
    rwa [ENNReal.coe_add] at h
  obtain ⟨C, hC0, hC⟩ := wprep_changeOrigin_norm_le p hs0 hradius
  have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs0
  have hqs : ‖h‖ / (s:ℝ) < 1 := by
    rw [div_lt_one hsR]
    exact hh
  have hqs0 : 0 ≤ ‖h‖ / (s:ℝ) := div_nonneg (norm_nonneg _) hsR.le
  have hsumable : Summable fun n => |R| * C * (‖h‖ / (s:ℝ)) ^ n :=
    (summable_geometric_of_lt_one hqs0 hqs).mul_left _
  have hderiv_cont : Continuous (fun θ => deriv (circleMap c R) θ) := by
    have hfun : (fun θ => deriv (circleMap c R) θ)
        = (fun θ => circleMap 0 R θ * Complex.I) :=
      funext (fun θ => deriv_circleMap c R θ)
    rw [hfun]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hderiv : ∀ θ : ℝ, ‖deriv (circleMap c R) θ‖ = |R| := by
    intro θ
    rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k θ => |R| * C * (‖h‖ / (s:ℝ)) ^ k) ?_ ?_ ?_ ?_ ?_
  · -- measurability of each summand
    intro n
    have hseries : ContinuousOn (fun y : V × ℂ => p.changeOrigin y n)
        (Metric.eball 0 p.radius) :=
      (p.hasFPowerSeriesOnBall_changeOrigin n hrad).continuousOn
    have hinner : ContinuousOn (fun θ => ((0 : V), circleMap c R θ - ζ₁))
        (Set.uIoc θ₁ θ₂) :=
      (continuous_const.prodMk
        ((continuous_circleMap c R).sub continuous_const)).continuousOn
    have hmaps : Set.MapsTo (fun θ => ((0 : V), circleMap c R θ - ζ₁))
        (Set.uIoc θ₁ θ₂) (Metric.eball (0 : V × ℂ) p.radius) := by
      intro θ hθ
      have hyleR : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s : ℝ) := by
        simpa [Prod.norm_mk] using hcov θ (Set.uIoc_subset_uIcc hθ)
      have g2 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s :=
        NNReal.coe_le_coe.mpr hyleR
      rw [mem_eball_zero_iff, enorm_eq_nnnorm]
      calc ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞)
          ≤ ((s : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr g2
        _ < p.radius := hs_lt_radius
    have hcoeff : ContinuousOn
        (fun θ => (p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ)))
        (Set.uIoc θ₁ θ₂) := by
      have houter : ContinuousOn
          (fun y : V × ℂ => (p.changeOrigin y n) fun _ => (h, (0 : ℂ)))
          (Metric.eball 0 p.radius) :=
        (ContinuousMultilinearMap.apply ℂ _ _ (fun _ => (h, (0 : ℂ)))).continuous.comp_continuousOn
          hseries
      exact houter.comp hinner hmaps
    have hcont : ContinuousOn
        (fun θ => deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ))))
        (Set.uIoc θ₁ θ₂) :=
      hderiv_cont.continuousOn.smul hcoeff
    exact hcont.aestronglyMeasurable measurableSet_uIoc
  · -- pointwise norm bound
    intro n
    apply Filter.Eventually.of_forall
    intro θ hθ
    have hyle : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s:ℝ) := by
      simpa [Prod.norm_mk] using hcov θ (Set.uIoc_subset_uIcc hθ)
    have hN1 := hC ((0 : V), circleMap c R θ - ζ₁) hyle n
    have hop : ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ))‖
        ≤ ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n‖ * ‖h‖ ^ n := by
      have hle := ContinuousMultilinearMap.le_opNorm
        (p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) (fun _ => (h, (0 : ℂ)))
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      have hnorm : (‖(h, (0 : ℂ))‖ : ℝ) = ‖h‖ := by
        rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
      rwa [hnorm] at hle
    have hS : (0:ℝ) < (s:ℝ) ^ n := pow_pos hsR n
    have hMC : ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n‖ * ‖h‖ ^ n
        ≤ C / (s:ℝ) ^ n * ‖h‖ ^ n := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
      exact hN1
    calc ‖deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ)))‖
        = ‖deriv (circleMap c R) θ‖ *
          ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ))‖ :=
          norm_smul _ _
      _ = |R| * ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ))‖ := by
          rw [hderiv]
      _ ≤ |R| * (‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n‖ * ‖h‖ ^ n) := by
          gcongr
      _ ≤ |R| * (C / (s:ℝ) ^ n * ‖h‖ ^ n) :=
          mul_le_mul_of_nonneg_left hMC (abs_nonneg _)
      _ = |R| * C * (‖h‖ / (s:ℝ)) ^ n := by
          rw [div_pow]
          ring
  · -- summability of the bound
    apply Filter.Eventually.of_forall
    intro θ _
    exact hsumable
  · -- integrability of the summed bound
    rw [show (fun t => ∑' n, |R| * C * (‖h‖ / (s:ℝ)) ^ n)
        = fun _ => |R| * C * (1 - ‖h‖ / (s:ℝ))⁻¹ from
      funext (fun t => by rw [tsum_mul_left, tsum_geometric_of_lt_one hqs0 hqs])]
    exact intervalIntegrable_const
  · -- pointwise sums
    apply Filter.Eventually.of_forall
    intro θ hθ
    have hyle : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s:ℝ) := by
      simpa [Prod.norm_mk] using hcov θ (Set.uIoc_subset_uIcc hθ)
    have hylt : ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞) < r := by
      have g2 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s :=
        NNReal.coe_le_coe.mpr hyle
      have g1 : ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞)
          ≤ (((s + s : ℝ≥0)) : ℝ≥0∞) := by
        have g3 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s + s :=
          le_trans g2 (le_add_of_nonneg_right zero_le)
        exact ENNReal.coe_le_coe.mpr g3
      exact lt_of_le_of_lt g1 hss
    have hco := hH.changeOrigin (y := ((0 : V), circleMap c R θ - ζ₁)) hylt
    have h10 : ‖(h, (0 : ℂ))‖ = ‖h‖ := by
      rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    have hmem : (h, (0 : ℂ)) ∈
        Metric.eball (0 : V × ℂ) (r - ‖((0 : V), circleMap c R θ - ζ₁)‖₊) := by
      have g1 : ‖(h, (0 : ℂ))‖₊ < s := by
        rw [← NNReal.coe_lt_coe, coe_nnnorm, h10]
        exact hh
      have g2 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s :=
        NNReal.coe_le_coe.mpr hyle
      have g3 : ‖(h, (0 : ℂ))‖₊ + ‖((0 : V), circleMap c R θ - ζ₁)‖₊ < s + s :=
        add_lt_add_of_lt_of_le g1 g2
      have g4 : ((‖(h, (0 : ℂ))‖₊ + ‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞)
          < (((s + s : ℝ≥0)) : ℝ≥0∞) := by
        exact_mod_cast g3
      rw [ENNReal.coe_add] at g4
      have g5 : ((‖(h, (0 : ℂ))‖₊ : ℝ≥0) : ℝ≥0∞) +
          ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞) < r :=
        lt_of_lt_of_le g4 (le_of_lt hss)
      rw [mem_eball_zero_iff, enorm_eq_nnnorm, lt_tsub_iff_right]
      exact g5
    have hsum := hco.hasSum hmem
    have hcenter : (v₀, ζ₁) + ((0 : V), circleMap c R θ - ζ₁) + (h, 0)
        = (v₀ + h, circleMap c R θ) := by
      ext <;> simp
    rw [hcenter] at hsum
    exact hsum.const_smul _

/-- Analyticity of an arc integral in the parameter. -/
private theorem wprep_analyticAt_arc_integral
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (H : V × ℂ → ℂ) (p : FormalMultilinearSeries ℂ (V × ℂ) ℂ)
    (v₀ : V) (ζ₁ : ℂ) (r : ℝ≥0∞)
    (hH : HasFPowerSeriesOnBall H p (v₀, ζ₁) r)
    (s : ℝ≥0) (hs0 : 0 < s) (hss : ((s + s : ℝ≥0) : ℝ≥0∞) < r)
    (c : ℂ) (R : ℝ) (θ₁ θ₂ : ℝ)
    (hcov : ∀ θ ∈ Set.uIcc θ₁ θ₂, ‖circleMap c R θ - ζ₁‖ ≤ (s : ℝ)) :
    AnalyticAt ℂ (fun v => ∫ θ in θ₁..θ₂,
      deriv (circleMap c R) θ • H (v, circleMap c R θ)) v₀ := by
  have hrad : (0:ℝ≥0∞) < p.radius :=
    lt_of_le_of_lt zero_le (lt_of_lt_of_le hss hH.r_le)
  have hradius : (s : ℝ≥0∞) + (s : ℝ≥0∞) < p.radius := by
    have h := lt_of_lt_of_le hss hH.r_le
    rwa [ENNReal.coe_add] at h
  obtain ⟨C, hC0, hC⟩ := wprep_changeOrigin_norm_le p hs0 hradius
  have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs0
  have hderiv : ∀ θ : ℝ, ‖deriv (circleMap c R) θ‖ = |R| := by
    intro θ
    rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one]
  have hderiv_cont : Continuous (fun θ => deriv (circleMap c R) θ) := by
    have hfun : (fun θ => deriv (circleMap c R) θ)
        = (fun θ => circleMap 0 R θ * Complex.I) :=
      funext (fun θ => deriv_circleMap c R θ)
    rw [hfun]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hinner : ContinuousOn (fun θ => ((0 : V), circleMap c R θ - ζ₁))
      (Set.uIcc θ₁ θ₂) :=
    (continuous_const.prodMk
      ((continuous_circleMap c R).sub continuous_const)).continuousOn
  have hmaps : Set.MapsTo (fun θ => ((0 : V), circleMap c R θ - ζ₁))
      (Set.uIcc θ₁ θ₂) (Metric.eball (0 : V × ℂ) p.radius) := by
    intro θ hθ
    have hyleR : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s : ℝ) := by
      simpa [Prod.norm_mk] using hcov θ hθ
    have g2 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s :=
      NNReal.coe_le_coe.mpr hyleR
    have hs_lt : ((s : ℝ≥0) : ℝ≥0∞) < p.radius := by
      have h1 : ((s : ℝ≥0) : ℝ≥0∞) ≤ (((s + s : ℝ≥0))) := by
        rw [ENNReal.coe_add]
        exact le_add_of_nonneg_right zero_le
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hss hH.r_le)
    rw [mem_eball_zero_iff, enorm_eq_nnnorm]
    calc ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞)
        ≤ ((s : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr g2
      _ < p.radius := hs_lt
  set Q : FormalMultilinearSeries ℂ V ℂ := fun k =>
    ∫ θ in θ₁..θ₂, deriv (circleMap c R) θ •
      ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℂ V ℂ)) with hQdef
  have hseries : ∀ k : ℕ, ContinuousOn (fun y : V × ℂ => p.changeOrigin y k)
      (Metric.eball 0 p.radius) := fun k =>
    (p.hasFPowerSeriesOnBall_changeOrigin k hrad).continuousOn
  have hcontMl : ∀ k : ℕ, ContinuousOn
      (fun θ => deriv (circleMap c R) θ •
        ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ)))
      (Set.uIcc θ₁ θ₂) := by
    intro k
    have hM : ContinuousOn
        (fun θ => (p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ))
        (Set.uIcc θ₁ θ₂) := by
      have hcomp : Continuous (fun M : ContinuousMultilinearMap ℂ
          (fun _ : Fin k => V × ℂ) ℂ => M.compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ)) :=
        ContinuousMultilinearMap.continuous_precomp _
      exact (hcomp.comp_continuousOn (hseries k)).comp hinner hmaps
    exact hderiv_cont.continuousOn.smul hM
  have heval : ∀ (k : ℕ) (hh : V),
      Q k (fun _ => hh) = ∫ θ in θ₁..θ₂, deriv (circleMap c R) θ •
        ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k) fun _ => (hh, (0 : ℂ))) := by
    intro k hh
    have hint : IntervalIntegrable (fun θ => deriv (circleMap c R) θ •
        ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ))) MeasureTheory.volume θ₁ θ₂ :=
      (hcontMl k).intervalIntegrable
    have hcomm := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => V) ℂ
      (fun _ => hh)).intervalIntegral_comp_comm hint
    calc Q k (fun _ => hh)
        = (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => V) ℂ (fun _ => hh)) (Q k) :=
          ContinuousMultilinearMap.apply_apply.symm
      _ = ∫ θ in θ₁..θ₂, (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => V) ℂ
          (fun _ => hh)) (deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inl ℂ V ℂ))) := by
          rw [hQdef]
          exact hcomm.symm
      _ = ∫ θ in θ₁..θ₂, deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k) fun _ => (hh, (0 : ℂ))) := by
          congr 1
  have hQbound : ∀ k : ℕ,
      ‖Q k‖ ≤ |θ₂ - θ₁| * (|R| * (C / (s:ℝ) ^ k)) := by
    intro k
    have hper : ∀ θ ∈ Set.uIoc θ₁ θ₂,
        ‖deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inl ℂ V ℂ))‖
        ≤ |R| * (C / (s:ℝ) ^ k) := by
      intro θ hθ
      have hyleR : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s : ℝ) := by
        simpa [Prod.norm_mk] using hcov θ (Set.uIoc_subset_uIcc hθ)
      have hMk := hC ((0 : V), circleMap c R θ - ζ₁) hyleR k
      have hcomp : ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ)‖ ≤ C / (s:ℝ) ^ k := by
        calc ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inl ℂ V ℂ)‖
            ≤ ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k‖ *
              ∏ _i : Fin k, ‖ContinuousLinearMap.inl ℂ V ℂ‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k‖ * 1 := by
              have hprod : ∏ _i : Fin k, ‖ContinuousLinearMap.inl ℂ V ℂ‖ ≤ 1 := by
                refine Finset.prod_le_one ?_ ?_
                · intro i _
                  exact norm_nonneg _
                · intro i _
                  exact ContinuousLinearMap.norm_inl_le_one ℂ V ℂ
              exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
          _ = ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k‖ := mul_one _
          _ ≤ C / (s:ℝ) ^ k := hMk
      calc ‖deriv (circleMap c R) θ •
            ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inl ℂ V ℂ))‖
          = ‖deriv (circleMap c R) θ‖ *
            ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inl ℂ V ℂ)‖ := norm_smul _ _
        _ = |R| * ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inl ℂ V ℂ)‖ := by rw [hderiv]
        _ ≤ |R| * (C / (s:ℝ) ^ k) := by
            gcongr
    calc ‖Q k‖ ≤ (|R| * (C / (s:ℝ) ^ k)) * |θ₂ - θ₁| := by
            rw [hQdef]
            exact intervalIntegral.norm_integral_le_of_norm_le_const (fun θ hθ => hper θ hθ)
      _ = |θ₂ - θ₁| * (|R| * (C / (s:ℝ) ^ k)) := by ring
  have hrad_Q : ((s : ℝ≥0) : ℝ≥0∞) ≤ Q.radius := by
    refine Q.le_radius_of_bound (|θ₂ - θ₁| * (|R| * C)) fun k => ?_
    have hSk : (s:ℝ) ^ k ≠ 0 := (pow_pos hsR k).ne'
    calc ‖Q k‖ * (s:ℝ) ^ k
        ≤ (|θ₂ - θ₁| * (|R| * (C / (s:ℝ) ^ k))) * (s:ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (hQbound k) (pow_nonneg hsR.le k)
      _ = |θ₂ - θ₁| * (|R| * C) := by
          field_simp
  have hHB : HasFPowerSeriesOnBall (fun v => ∫ θ in θ₁..θ₂,
      deriv (circleMap c R) θ • H (v, circleMap c R θ)) Q v₀ ↑s := by
    refine ⟨hrad_Q, by exact_mod_cast hs0, fun {y} hy => ?_⟩
    rw [mem_eball_zero_iff, enorm_eq_nnnorm] at hy
    have hyR : ‖y‖ < (s:ℝ) := by
      have h2 : ‖y‖₊ < s := by exact_mod_cast hy
      exact_mod_cast h2
    have hN2 := wprep_hasSum_arc_integral_changeOrigin H p v₀ ζ₁ r hH s hs0 hss
      c R θ₁ θ₂ hcov y hyR
    have hterm : ∀ k : ℕ, (∫ θ in θ₁..θ₂, deriv (circleMap c R) θ •
        ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k) fun _ => (y, (0 : ℂ))))
        = Q k (fun _ => y) := fun k => (heval k y).symm
    simpa only [hterm] using hN2
  exact hHB.analyticAt

/-- Analyticity of a parametric circle integral. -/
private theorem wprep_analyticAt_circleIntegral
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (H : V × ℂ → ℂ) (v₀ : V) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hH : ∀ ζ ∈ Metric.sphere c R, AnalyticAt ℂ H (v₀, ζ)) :
    AnalyticAt ℂ (fun v => ∮ ζ in C(c, R), H (v, ζ)) v₀ := by
  have hall : ∀ θ : ℝ, ∃ (p : FormalMultilinearSeries ℂ (V × ℂ) ℂ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall H p (v₀, circleMap c R θ) r ∧ ∃ (s : ℝ≥0),
        0 < s ∧ ((s + s : ℝ≥0) : ℝ≥0∞) < r := by
    intro θ
    have hmem : circleMap c R θ ∈ Metric.sphere c R :=
      circleMap_mem_sphere c hR.le θ
    obtain ⟨p, r, hpr⟩ := hH _ hmem
    obtain ⟨s₀, hs0a, hs0b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpr.r_pos
    have hs0' : (0 : ℝ≥0) < s₀ := by exact_mod_cast hs0a
    refine ⟨p, r, hpr, s₀ / 2, by positivity, ?_⟩
    have hadd : s₀ / 2 + s₀ / 2 = s₀ := add_halves _
    calc (((s₀ / 2 + s₀ / 2 : ℝ≥0)) : ℝ≥0∞) = ((s₀ : ℝ≥0) : ℝ≥0∞) := by
          rw [hadd]
      _ < r := hs0b
  choose p r hpr s hs0 hss using hall
  have hopen : ∀ θ : ℝ, IsOpen
      (circleMap c R ⁻¹' Metric.ball (circleMap c R θ) (s θ)) :=
    fun θ => (continuous_circleMap c R).isOpen_preimage _ Metric.isOpen_ball
  have hcover : Set.Icc (0 : ℝ) (2 * Real.pi) ⊆ ⋃ θ : ℝ,
      circleMap c R ⁻¹' Metric.ball (circleMap c R θ) (s θ) := by
    intro t ht
    rw [Set.mem_iUnion]
    refine ⟨t, Metric.mem_ball_self ?_⟩
    show (0 : ℝ) < ((s t : ℝ≥0) : ℝ)
    exact_mod_cast hs0 t
  obtain ⟨δ, hδ0, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hopen hcover
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.pi / δ)
  have h2pid : (0 : ℝ) < 2 * Real.pi / δ := div_pos (by positivity) hδ0
  have hnR : (0 : ℝ) < (n : ℝ) := lt_trans h2pid hn
  have hnR0 : ((n : ℕ) : ℝ) ≠ 0 := ne_of_gt hnR
  set t : ℕ → ℝ := fun k => 2 * Real.pi * k / n with ht
  have ht0 : t 0 = 0 := by simp [ht]
  have htn : t n = 2 * Real.pi := by
    rw [ht]
    beta_reduce
    exact mul_div_cancel_right₀ _ hnR0
  have hdiff : ∀ k : ℕ, t (k + 1) - t k = 2 * Real.pi / n := by
    intro k
    rw [ht]
    beta_reduce
    rw [← sub_div]
    congr 1
    push_cast
    ring
  have htle : ∀ k : ℕ, t k ≤ t (k + 1) := by
    intro k
    have hnn : (0 : ℝ) ≤ 2 * Real.pi / n := le_of_lt (div_pos (by positivity) hnR)
    linarith [hdiff k]
  have htk0 : ∀ k : ℕ, 0 ≤ t k := by
    intro k
    rw [ht]
    beta_reduce
    exact div_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg k))
      (Nat.cast_nonneg n)
  have htkn : ∀ k : ℕ, k ≤ n → t k ≤ 2 * Real.pi := by
    intro k hk
    rw [ht]
    beta_reduce
    have hkn : (k : ℝ) / n ≤ 1 := by
      rw [div_le_one hnR]
      exact_mod_cast hk
    calc 2 * Real.pi * k / n = (2 * Real.pi) * ((k : ℝ) / n) := by ring
      _ ≤ 2 * Real.pi * 1 :=
          mul_le_mul_of_nonneg_left hkn (by positivity)
      _ = 2 * Real.pi := mul_one _
  have h2pi : 2 * Real.pi / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hnR]
    have h2 := (div_lt_iff₀ hδ0).mp hn
    linarith
  have hder : Continuous fun θ => deriv (circleMap c R) θ := by
    have hfun : (fun θ => deriv (circleMap c R) θ)
        = (fun θ => circleMap 0 R θ * Complex.I) :=
      funext (fun θ => deriv_circleMap c R θ)
    rw [hfun]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hAk : ∀ k ∈ Finset.range n, AnalyticAt ℂ (fun v =>
      ∫ θ in t k..t (k + 1), deriv (circleMap c R) θ • H (v, circleMap c R θ)) v₀ := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hmem : t k ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      Set.mem_Icc.mpr ⟨htk0 k, htkn k (le_of_lt hkn)⟩
    obtain ⟨θk, hθk⟩ := hδ (t k) hmem
    have hcov : ∀ θ ∈ Set.uIcc (t k) (t (k + 1)),
        ‖circleMap c R θ - circleMap c R θk‖ ≤ ((s θk : ℝ≥0) : ℝ) := by
      intro θ hθ
      have hIk : θ ∈ Set.Icc (t k) (t (k + 1)) := by
        rw [← Set.uIcc_of_le (htle k)]
        exact hθ
      have hmem2 : θ ∈ Metric.ball (t k) δ := by
        rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs,
          abs_of_nonneg (show (0 : ℝ) ≤ θ - t k by linarith [hIk.1])]
        have hle : θ - t k ≤ t (k + 1) - t k := by linarith [hIk.2]
        have hlt : t (k + 1) - t k < δ := by
          rw [hdiff k]
          exact h2pi
        linarith
      have hU : circleMap c R θ ∈ Metric.ball (circleMap c R θk) (s θk) :=
        hθk hmem2
      have hball : dist (circleMap c R θ) (circleMap c R θk)
          < ((s θk : ℝ≥0) : ℝ) :=
        Metric.mem_ball.mp hU
      rw [dist_eq_norm] at hball
      exact le_of_lt hball
    exact wprep_analyticAt_arc_integral H (p θk) v₀ (circleMap c R θk) (r θk)
      (hpr θk) (s θk) (hs0 θk) (hss θk) c R (t k) (t (k + 1)) hcov
  have hsumA : AnalyticAt ℂ (fun v => ∑ k ∈ Finset.range n,
      ∫ θ in t k..t (k + 1), deriv (circleMap c R) θ • H (v, circleMap c R θ)) v₀ :=
    Finset.analyticAt_fun_sum _ (fun k hk => hAk k hk)
  have hev : ∀ᶠ v in 𝓝 v₀, ∀ ζ ∈ Metric.sphere c R, AnalyticAt ℂ H (v, ζ) := by
    have hopen2 := isOpen_analyticAt ℂ H
    have hpt : ∀ ζ₀ ∈ Metric.sphere c R,
        ∀ᶠ p in 𝓝 (v₀, ζ₀), AnalyticAt ℂ H (p.1, p.2) := by
      intro ζ₀ hζ₀
      have hmem : (v₀, ζ₀) ∈ {x : V × ℂ | AnalyticAt ℂ H x} := hH ζ₀ hζ₀
      have hev0 : ∀ᶠ p in 𝓝 (v₀, ζ₀), p ∈ {x : V × ℂ | AnalyticAt ℂ H x} :=
        hopen2.mem_nhds hmem
      refine hev0.mono fun p hp => ?_
      rw [Prod.mk.eta]
      exact hp
    exact IsCompact.eventually_forall_of_forall_eventually (isCompact_sphere c R) hpt
  have heq : (fun v => ∑ k ∈ Finset.range n, ∫ θ in t k..t (k + 1),
        deriv (circleMap c R) θ • H (v, circleMap c R θ)) =ᶠ[𝓝 v₀]
      (fun v => ∮ ζ in C(c, R), H (v, ζ)) := by
    filter_upwards [hev] with v hv
    have hcv : ContinuousOn (fun ζ => H (v, ζ)) (Metric.sphere c R) := by
      refine continuousOn_of_forall_continuousAt fun ζ hζ => ?_
      have h1 : ContinuousAt H (v, ζ) := (hv ζ hζ).continuousAt
      have h2 : ContinuousAt (fun ζ' : ℂ => ((v, ζ') : V × ℂ)) ζ :=
        (continuous_const.prodMk continuous_id).continuousAt
      exact h1.comp h2
    have hpiece : ∀ k < n, IntervalIntegrable
        (fun θ => deriv (circleMap c R) θ • H (v, circleMap c R θ))
        MeasureTheory.volume (t k) (t (k + 1)) := by
      intro k hk
      have hFc : ContinuousOn
          (fun θ => deriv (circleMap c R) θ • H (v, circleMap c R θ))
          (Set.uIcc (t k) (t (k + 1))) :=
        hder.continuousOn.smul (hcv.comp (continuous_circleMap c R).continuousOn
          (fun θ _ => circleMap_mem_sphere c hR.le θ))
      exact hFc.intervalIntegrable
    change (∑ k ∈ Finset.range n, ∫ θ in t k..t (k + 1),
        deriv (circleMap c R) θ • H (v, circleMap c R θ))
      = (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap c R) θ • H (v, circleMap c R θ))
    have hbase := intervalIntegral.sum_integral_adjacent_intervals (a := t)
      (f := fun θ => deriv (circleMap c R) θ • H (v, circleMap c R θ)) hpiece
    rw [ht0, htn] at hbase
    exact hbase
  exact hsumA.congr heq

/-- Laurent-coefficient evaluation, vanishing part. -/
private theorem wprep_circleIntegral_pow_ratio_eq_zero
    (g : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 ρ)) (n k : ℕ) (hnk : n ≤ k) :
    (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ k / ζ ^ n) = 0 := by
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  have hF : DifferentiableOn ℂ (fun ζ => g ζ * ζ ^ (k - n))
      (Metric.closedBall 0 ρ) :=
    hg.mul (differentiableOn_pow _)
  have hne : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, ζ ≠ 0 := by
    intro ζ hζ hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
    linarith
  have hEq : Set.EqOn (fun ζ => g ζ * ζ ^ k / ζ ^ n)
      (fun ζ => g ζ * ζ ^ (k - n)) (Metric.sphere (0 : ℂ) ρ) := by
    intro ζ hζ
    change g ζ * ζ ^ k / ζ ^ n = g ζ * ζ ^ (k - n)
    rw [div_eq_mul_inv, mul_assoc, ← pow_sub₀ ζ (hne ζ hζ) hnk]
  rw [circleIntegral.integral_congr hρ0 hEq]
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ0
    Set.countable_empty hF.continuousOn (fun z hz => hF.differentiableAt
      (Metric.closedBall_mem_nhds_of_mem hz.1))

/-- Laurent-coefficient evaluation, residue part. -/
private theorem wprep_circleIntegral_pow_ratio_eq_two_pi_I
    (g : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 ρ)) (n k : ℕ) (hnk : k + 1 = n) :
    (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ k / ζ ^ n) = 2 * Real.pi * Complex.I * g 0 := by
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  have hw : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self hρ
  have hne : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, ζ ≠ 0 := by
    intro ζ hζ hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
    linarith
  have hEq : Set.EqOn (fun ζ => g ζ * ζ ^ k / ζ ^ n)
      (fun ζ => (ζ - 0)⁻¹ • g ζ) (Metric.sphere (0 : ℂ) ρ) := by
    intro ζ hζ
    have hζ0 := hne ζ hζ
    have hζk : ζ ^ k ≠ 0 := pow_ne_zero _ hζ0
    subst hnk
    change g ζ * ζ ^ k / ζ ^ (k + 1) = (ζ - 0)⁻¹ • g ζ
    rw [sub_zero, smul_eq_mul]
    field_simp
    ring
  rw [circleIntegral.integral_congr hρ0 hEq, hg.circleIntegral_sub_inv_smul hw,
    smul_eq_mul]

/-- Geometric-sum quotient identity. -/
private theorem wprep_geom_div (x y : ℂ) (n : ℕ) (hxy : x ≠ y) :
    (x ^ n - y ^ n) / (x - y)
      = ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) := by
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  exact ((eq_div_iff hsub).mpr (geom_sum₂_mul x y n)).symm

/-- Difference of monic-polynomial values, split off. -/
private theorem wprep_poly_sub (d : ℕ) (b : Fin d → ℂ) (ζ w : ℂ) :
    (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
      - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))
      = (ζ ^ d - w ^ d)
        + ∑ j : Fin d, b j * (ζ ^ (j : ℕ) - w ^ (j : ℕ)) := by
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => (mul_sub _ _ _).symm)

/-- Quotient of monic-polynomial values by `ζ - w`. -/
private theorem wprep_poly_div (d : ℕ) (b : Fin d → ℂ) (ζ w : ℂ) (hζw : ζ ≠ w) :
    ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
      - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)
      = (∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
        + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
          ζ ^ i * w ^ ((j : ℕ) - 1 - i) := by
  rw [wprep_poly_sub, add_div, wprep_geom_div ζ w d hζw]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_assoc, wprep_geom_div ζ w (j : ℕ) hζw]

/-- Splitting of the Cauchy integrand. -/
private theorem wprep_split_integrand (d : ℕ) (b : Fin d → ℂ) (h : ℂ → ℂ)
    (ζ w : ℂ) (hP : ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ) ≠ 0) (hζw : ζ ≠ w) :
    (ζ - w)⁻¹ • h ζ
      = (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) *
          (h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w)))
        + h ζ * (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
            - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
          (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) := by
  have hsub : ζ - w ≠ 0 := sub_ne_zero.mpr hζw
  have hS := wprep_poly_div d b ζ w hζw
  have hAD : (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w) ≠ 0 :=
    mul_ne_zero hP hsub
  rw [smul_eq_mul, inv_mul_eq_div, hS]
  have e1 : (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))
        * (h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w)))
      = (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) * h ζ /
        ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w)) := by
    rw [mul_div_assoc]
  have e2 : h ζ * ((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i))
        / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
      = h ζ * ((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i)) * (ζ - w) /
        ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w)) := by
    rw [eq_div_iff hAD, ← mul_assoc, div_mul_cancel₀ _ hP]
  have hnum : (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) * h ζ
        + h ζ * ((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i)) * (ζ - w)
      = (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * h ζ := by
    have hSmul : ((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i)) * (ζ - w)
        = (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
          - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) := by
      rw [← hS]
      exact div_mul_cancel₀ _ hsub
    linear_combination h ζ * hSmul
  rw [e1, e2, ← add_div, hnum, mul_div_mul_left _ _ hP]

/-- Distribution of the remainder over the geometric sums. -/
private theorem wprep_remainder_distrib (d : ℕ) (b : Fin d → ℂ) (h : ℂ → ℂ)
    (ζ w : ℂ) :
    h ζ * (((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
        + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
          ζ ^ i * w ^ ((j : ℕ) - 1 - i)) /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))
      = (∑ i ∈ Finset.range d, w ^ (d - 1 - i) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        + ∑ j : Fin d, ∑ i ∈ Finset.range (j : ℕ),
          (b j * w ^ ((j : ℕ) - 1 - i)) *
            (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) := by
  rw [← mul_div_assoc, mul_add, add_div]
  congr 1
  · rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- Integrability of the moment integrands. -/
private theorem wprep_moment_integrable
    (h : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hh : DifferentiableOn ℂ h (Metric.closedBall 0 ρ)) (d : ℕ) (b : Fin d → ℂ)
    (hb : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ) ≠ 0) :
    ∀ i : ℕ, CircleIntegrable
      (fun ζ => h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) 0 ρ := by
  intro i
  have hhcont : ContinuousOn h (Metric.sphere 0 ρ) :=
    hh.continuousOn.mono Metric.sphere_subset_closedBall
  have hAsum : Continuous fun ζ : ℂ => ∑ j : Fin d, b j * ζ ^ (j : ℕ) := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul (continuous_pow _)
  have hAcont : ContinuousOn
      (fun ζ : ℂ => ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
      (Metric.sphere 0 ρ) :=
    ((continuous_pow d).add hAsum).continuousOn
  have hdiv : CircleIntegrable
      (fun ζ : ℂ => h ζ / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) 0 ρ :=
    (hhcont.div hAcont (fun ζ hζ => hb ζ hζ)).circleIntegrable hρ.le
  have hpowc : ContinuousOn (fun ζ : ℂ => ζ ^ i) (Metric.sphere 0 |ρ|) := by
    rw [abs_of_nonneg hρ.le]
    exact (continuous_pow i).continuousOn.mono (Set.subset_univ _)
  have e : (fun ζ => h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))
      = (fun ζ => ζ ^ i) *
        (fun ζ => h ζ / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) := by
    funext ζ
    simp only [Pi.mul_apply]
    ring
  rw [e]
  exact CircleIntegrable.continuousOn_mul hdiv hpowc

/-- The remainder integral vanishes. -/
private theorem wprep_remainder_integral_eq_zero
    (h : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hh : DifferentiableOn ℂ h (Metric.closedBall 0 ρ)) (d : ℕ) (b : Fin d → ℂ)
    (hb : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ) ≠ 0)
    (hmom : ∀ i : ℕ, i < d →
      (∮ ζ in C((0 : ℂ), ρ), h ζ * ζ ^ i /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) = 0)
    (w : ℂ) :
    (∮ ζ in C((0 : ℂ), ρ), h ζ *
        (((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i)) /
          (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) = 0 := by
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  have hint := wprep_moment_integrable h ρ hρ hh d b hb
  have hF : ∀ i : ℕ, CircleIntegrable
      (fun ζ => w ^ (d - 1 - i) *
        (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ := by
    intro i
    have hc : ContinuousOn (fun _ : ℂ => w ^ (d - 1 - i))
        (Metric.sphere 0 |ρ|) := by
      rw [abs_of_nonneg hρ.le]
      exact continuous_const.continuousOn
    exact CircleIntegrable.continuousOn_mul (hint i) hc
  have hG : ∀ (j : Fin d) (i : ℕ), CircleIntegrable
      (fun ζ => (b j * w ^ ((j : ℕ) - 1 - i)) *
        (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ := by
    intro j i
    have hc : ContinuousOn (fun _ : ℂ => b j * w ^ ((j : ℕ) - 1 - i))
        (Metric.sphere 0 |ρ|) := by
      rw [abs_of_nonneg hρ.le]
      exact continuous_const.continuousOn
    exact CircleIntegrable.continuousOn_mul (hint i) hc
  have hinner : ∀ j : Fin d, CircleIntegrable
      (∑ i ∈ Finset.range (j : ℕ), fun ζ : ℂ =>
        (b j * w ^ ((j : ℕ) - 1 - i)) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ :=
    fun j => CircleIntegrable.sum _ (fun i _ => hG j i)
  have hinnerL : ∀ j : Fin d, CircleIntegrable
      (fun ζ => ∑ i ∈ Finset.range (j : ℕ),
        (b j * w ^ ((j : ℕ) - 1 - i)) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ := by
    intro j
    have heq : Set.EqOn (∑ i ∈ Finset.range (j : ℕ), fun ζ : ℂ =>
        (b j * w ^ ((j : ℕ) - 1 - i)) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (fun ζ => ∑ i ∈ Finset.range (j : ℕ),
          (b j * w ^ ((j : ℕ) - 1 - i)) *
            (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (Metric.sphere 0 |ρ|) := by
      intro ζ _
      simp only [Finset.sum_apply]
    exact (circleIntegrable_congr heq).mp (hinner j)
  have hsum1 : CircleIntegrable
      (fun ζ => ∑ i ∈ Finset.range d, w ^ (d - 1 - i) *
        (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ := by
    have hbase : CircleIntegrable (∑ i ∈ Finset.range d, fun ζ : ℂ =>
        w ^ (d - 1 - i) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ :=
      CircleIntegrable.sum _ (fun i _ => hF i)
    have heq : Set.EqOn (∑ i ∈ Finset.range d, fun ζ : ℂ =>
        w ^ (d - 1 - i) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (fun ζ => ∑ i ∈ Finset.range d, w ^ (d - 1 - i) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (Metric.sphere 0 |ρ|) := by
      intro ζ _
      simp only [Finset.sum_apply]
    exact (circleIntegrable_congr heq).mp hbase
  have hsum2 : CircleIntegrable
      (fun ζ => ∑ j : Fin d, ∑ i ∈ Finset.range (j : ℕ),
        (b j * w ^ ((j : ℕ) - 1 - i)) *
          (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) 0 ρ := by
    have hbase : CircleIntegrable (∑ j : Fin d,
        (∑ i ∈ Finset.range (j : ℕ), fun ζ : ℂ =>
          (b j * w ^ ((j : ℕ) - 1 - i)) *
            (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))) 0 ρ :=
      CircleIntegrable.sum _ (fun j _ => hinner j)
    have heq : Set.EqOn (∑ j : Fin d,
        (∑ i ∈ Finset.range (j : ℕ), fun ζ : ℂ =>
          (b j * w ^ ((j : ℕ) - 1 - i)) *
            (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))))
        (fun ζ => ∑ j : Fin d, ∑ i ∈ Finset.range (j : ℕ),
          (b j * w ^ ((j : ℕ) - 1 - i)) *
            (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (Metric.sphere 0 |ρ|) := by
      intro ζ _
      simp only [Finset.sum_apply]
    exact (circleIntegrable_congr heq).mp hbase
  rw [circleIntegral.integral_congr hρ0
    (fun ζ _ => wprep_remainder_distrib d b h ζ w),
    circleIntegral.integral_add hsum1 hsum2]
  have eS1 : (∮ ζ in C((0 : ℂ), ρ), ∑ i ∈ Finset.range d, w ^ (d - 1 - i) *
      (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) = 0 := by
    rw [circleIntegral.integral_fun_sum (fun i hi => hF i)]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [circleIntegral.integral_const_mul,
      hmom i (Finset.mem_range.mp hi), mul_zero]
  have eS2 : (∮ ζ in C((0 : ℂ), ρ), ∑ j : Fin d, ∑ i ∈ Finset.range (j : ℕ),
      (b j * w ^ ((j : ℕ) - 1 - i)) *
        (h ζ * ζ ^ i / (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))) = 0 := by
    rw [circleIntegral.integral_fun_sum (fun j _ => hinnerL j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [circleIntegral.integral_fun_sum (fun i _ => hG j i)]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [circleIntegral.integral_const_mul,
      hmom i (lt_trans (Finset.mem_range.mp hi) j.is_lt), mul_zero]
  rw [eS1, eS2, add_zero]

/-- One-variable division by a monic polynomial with vanishing moments. -/
private theorem wprep_eq_mul_circleIntegral_of_moments_eq_zero
    (h : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hh : DifferentiableOn ℂ h (Metric.closedBall 0 ρ)) (d : ℕ) (b : Fin d → ℂ)
    (hb : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ) ≠ 0)
    (hmom : ∀ i : ℕ, i < d →
      (∮ ζ in C((0 : ℂ), ρ), h ζ * ζ ^ i /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) = 0)
    (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) ρ) :
    h w = (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) *
      ((2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C((0 : ℂ), ρ),
        h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w))) := by
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  have hCauchy : (∮ ζ in C((0 : ℂ), ρ), (ζ - w)⁻¹ • h ζ)
      = (2 * Real.pi * Complex.I) • h w :=
    hh.circleIntegral_sub_inv_smul hw
  have hwnorm : ‖w‖ < ρ := by
    have h1 : dist w 0 < ρ := Metric.mem_ball.mp hw
    rwa [dist_zero_right] at h1
  have hζw : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, ζ ≠ w := by
    intro ζ hζ hcon
    rw [mem_sphere_zero_iff_norm, hcon] at hζ
    linarith
  have hhcont : ContinuousOn h (Metric.sphere 0 ρ) :=
    hh.continuousOn.mono Metric.sphere_subset_closedBall
  have hAsum : Continuous fun ζ : ℂ => ∑ j : Fin d, b j * ζ ^ (j : ℕ) := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul (continuous_pow _)
  have hAcont : ContinuousOn
      (fun ζ : ℂ => ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
      (Metric.sphere 0 ρ) :=
    ((continuous_pow d).add hAsum).continuousOn
  have hsubc : ContinuousOn (fun ζ : ℂ => ζ - w) (Metric.sphere 0 ρ) :=
    (continuous_id.sub continuous_const).continuousOn
  have hQint : CircleIntegrable (fun ζ =>
      (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) *
        (h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w)))) 0 ρ := by
    have hden : ContinuousOn
        (fun ζ : ℂ => (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w))
        (Metric.sphere 0 ρ) := hAcont.mul hsubc
    have hne : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w) ≠ 0 :=
      fun ζ hζ => mul_ne_zero (hb ζ hζ) (sub_ne_zero.mpr (hζw ζ hζ))
    have hcont : ContinuousOn (fun ζ : ℂ =>
        (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) *
          (h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w))))
        (Metric.sphere 0 ρ) := by
      refine ContinuousOn.mul continuous_const.continuousOn ?_
      exact hhcont.div hden hne
    exact hcont.circleIntegrable hρ.le
  have hRint : CircleIntegrable (fun ζ => h ζ *
      (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
        - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) 0 ρ := by
    have hQcont : ContinuousOn (fun ζ : ℂ =>
        ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
          - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w))
        (Metric.sphere 0 ρ) := by
      refine ContinuousOn.div ?_ hsubc ?_
      · exact hAcont.sub continuous_const.continuousOn
      · exact fun ζ hζ => sub_ne_zero.mpr (hζw ζ hζ)
    have hcont : ContinuousOn (fun ζ : ℂ => h ζ *
        (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
          - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
          (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))
        (Metric.sphere 0 ρ) := by
      have hmul := hhcont.mul (hQcont.div hAcont (fun ζ hζ => hb ζ hζ))
      refine hmul.congr fun ζ _ => ?_
      rw [Pi.mul_apply, Pi.div_apply, mul_div_assoc]
    exact hcont.circleIntegrable hρ.le
  have hR := wprep_remainder_integral_eq_zero h ρ hρ hh d b hb hmom w
  have hR0 : (∮ ζ in C((0 : ℂ), ρ), h ζ *
      (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
        - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))) = 0 := by
    have hEq : Set.EqOn (fun ζ => h ζ *
        (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
          - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
          (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))
        (fun ζ => h ζ *
          (((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
            + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
              ζ ^ i * w ^ ((j : ℕ) - 1 - i)) /
            (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))))
        (Metric.sphere 0 ρ) := by
      intro ζ hζ
      change h ζ * (((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ))
        - (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ))) / (ζ - w)) /
        (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) = h ζ *
        (((∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i))
          + ∑ j : Fin d, b j * ∑ i ∈ Finset.range (j : ℕ),
            ζ ^ i * w ^ ((j : ℕ) - 1 - i)) /
          (ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)))
      rw [wprep_poly_div d b ζ w (hζw ζ hζ), mul_div_assoc]
    rw [circleIntegral.integral_congr hρ0 hEq]
    exact hR
  rw [circleIntegral.integral_congr hρ0
    (fun ζ hζ => wprep_split_integrand d b h ζ w (hb ζ hζ) (hζw ζ hζ)),
    circleIntegral.integral_add hQint hRint, hR0, add_zero,
    circleIntegral.integral_const_mul, smul_eq_mul] at hCauchy
  have h2 : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
  calc h w = (2 * Real.pi * Complex.I)⁻¹ * ((2 * Real.pi * Complex.I) * h w) :=
        (inv_mul_cancel_left₀ h2 _).symm
    _ = (w ^ d + ∑ j : Fin d, b j * w ^ (j : ℕ)) *
        ((2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C((0 : ℂ), ρ),
          h ζ / ((ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ)) * (ζ - w))) := by
        rw [← hCauchy]
        ring

/-- Choice of radii and setup facts. -/
private theorem wprep_setup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f (0 : E × ℂ))
    {d : ℕ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g (0 : ℂ))
    (h_order : ∀ᶠ w in 𝓝 (0 : ℂ), f ((0 : E), w) = w ^ d * g w) :
    ∃ r ρ : ℝ, 0 < ρ ∧ ρ < r ∧
      AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r) ∧
      DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ) ∧
      (∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ) ∧
      (∀ z : E, ‖z‖ < r →
        DifferentiableOn ℂ (fun ζ => f (z, ζ)) (Metric.closedBall (0 : ℂ) ρ)) := by
  obtain ⟨r, hr0, hfr⟩ := hf.exists_ball_analyticOnNhd
  obtain ⟨rg, hrg0, hgr⟩ := hg.exists_ball_analyticOnNhd
  rw [Metric.eventually_nhds_iff] at h_order
  obtain ⟨ε, hε0, hε⟩ := h_order
  have hmin : 0 < min r (min rg ε) := lt_min hr0 (lt_min hrg0 hε0)
  set ρ := min r (min rg ε) / 2 with hρdef
  have hρ0 : 0 < ρ := by rw [hρdef]; linarith
  have hρr : ρ < r := by rw [hρdef]; calc _ ≤ min r (min rg ε) / 2 := le_rfl
      _ < r := by linarith [min_le_left r (min rg ε), hmin]
  have hρrg : ρ < rg := by rw [hρdef]; calc _ ≤ min r (min rg ε) / 2 := le_rfl
      _ < rg := by linarith [min_le_right r (min rg ε), min_le_left rg ε, hmin]
  have hρε : ρ < ε := by rw [hρdef]; calc _ ≤ min r (min rg ε) / 2 := le_rfl
      _ < ε := by linarith [min_le_right r (min rg ε), min_le_right rg ε, hmin]
  refine ⟨r, ρ, hρ0, hρr, hfr, ?_, ?_, ?_⟩
  · -- `g` is differentiable on the closed ball of radius `ρ`
    have hgd : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) rg) := hgr.differentiableOn
    have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) rg := by
      intro ζ hζ
      rw [Metric.mem_ball]
      have hζ' : dist ζ 0 ≤ ρ := Metric.mem_closedBall.mp hζ
      calc dist ζ 0 ≤ ρ := hζ'
        _ < rg := hρrg
    exact hgd.mono hsub
  · -- the order hypothesis holds on the closed ball
    intro ζ hζ
    have hζ' : dist ζ 0 ≤ ρ := Metric.mem_closedBall.mp hζ
    have hmem : ζ ∈ Metric.ball (0 : ℂ) ε := by
      rw [Metric.mem_ball]
      calc dist ζ 0 ≤ ρ := hζ'
        _ < ε := hρε
    exact hε hmem
  · -- each slice is differentiable on the closed ball
    intro z hz
    have hpair : DifferentiableOn ℂ (fun ζ => (z, ζ)) (Metric.closedBall (0 : ℂ) ρ) :=
      (differentiableOn_const z).prodMk differentiableOn_id
    have hmaps : Set.MapsTo (fun ζ => (z, ζ)) (Metric.closedBall (0 : ℂ) ρ)
        (Metric.ball (0 : E × ℂ) r) := by
      intro ζ hζ
      change (z, ζ) ∈ Metric.ball (0 : E × ℂ) r
      have hζ' : dist ζ 0 ≤ ρ := Metric.mem_closedBall.mp hζ
      have hζn : ‖ζ‖ ≤ ρ := by simpa using hζ'
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk]
      calc max ‖z‖ ‖ζ‖ ≤ max ‖z‖ ρ := by
            apply max_le_max le_rfl hζn
        _ < r := by
            rw [max_lt_iff]
            exact ⟨hz, hρr⟩
    exact (hfr.differentiableOn.comp hpair hmaps)

/-- The monic polynomial stays nonzero on the circle near `b = 0`. -/
private theorem wprep_monic_ne_zero_eventually
    (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ b in 𝓝 (0 : Fin d → ℂ), ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, b j * ζ ^ (j : ℕ) ≠ 0 := by
  have hcont : Continuous (fun p : (Fin d → ℂ) × ℂ =>
      p.2 ^ d + ∑ j : Fin d, p.1 j * p.2 ^ (j : ℕ)) := by
    refine Continuous.add ?_ (continuous_finsetSum _ fun j _ => ?_)
    · change Continuous ((Prod.snd : (Fin d → ℂ) × ℂ → ℂ) ^ d)
      exact continuous_snd.pow d
    · refine Continuous.mul ?_ ?_
      · exact (continuous_apply j).comp continuous_fst
      · change Continuous ((Prod.snd : (Fin d → ℂ) × ℂ → ℂ) ^ (j : ℕ))
        exact continuous_snd.pow (j : ℕ)
  have hne : ∀ ζ₀ ∈ Metric.sphere (0 : ℂ) ρ, ζ₀ ≠ 0 := by
    intro ζ₀ hζ₀ hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ₀
    linarith
  have hpt : ∀ ζ₀ ∈ Metric.sphere (0 : ℂ) ρ,
      ∀ᶠ p in 𝓝 ((0 : Fin d → ℂ), ζ₀),
        p.2 ^ d + ∑ j : Fin d, p.1 j * p.2 ^ (j : ℕ) ≠ 0 := by
    intro ζ₀ hζ₀
    have hval : ((0 : Fin d → ℂ), ζ₀).2 ^ d +
        ∑ j : Fin d, ((0 : Fin d → ℂ), ζ₀).1 j * ((0 : Fin d → ℂ), ζ₀).2 ^ (j : ℕ)
        ≠ 0 := by
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      exact pow_ne_zero _ (hne ζ₀ hζ₀)
    exact hcont.continuousAt.eventually_ne hval
  exact IsCompact.eventually_forall_of_forall_eventually (isCompact_sphere _ _) hpt

/-- Analyticity of the moment map. -/
private theorem wprep_analyticAt_moment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r)) :
    AnalyticAt ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) := by
  refine analyticAt_pi_iff.mpr fun m => ?_
  refine wprep_analyticAt_circleIntegral
    (fun p : (E × (Fin d → ℂ)) × ℂ => f (p.1.1, p.2) * p.2 ^ (m : ℕ) /
      (p.2 ^ d + ∑ j : Fin d, p.1.2 j * p.2 ^ (j : ℕ)))
    (0, 0) 0 ρ hρ ?_
  intro ζ₀ hζ₀
  have hζ0 : ζ₀ ≠ 0 := by
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ₀
    linarith
  have hnorm : ‖ζ₀‖ = ρ := mem_sphere_zero_iff_norm.mp hζ₀
  have hmem : ((0 : E), ζ₀) ∈ Metric.ball (0 : E × ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _), hnorm]
    exact hρr
  have hf_at : AnalyticAt ℂ f ((0 : E), ζ₀) := hfball _ hmem
  have hden : (ζ₀ ^ d + ∑ j : Fin d, ((0, 0) : E × (Fin d → ℂ)).2 j * ζ₀ ^ (j : ℕ))
      ≠ 0 := by
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    exact pow_ne_zero _ hζ0
  have hfst1 : AnalyticAt ℂ (fun p : (E × (Fin d → ℂ)) × ℂ => p.1.1) ((0, 0), ζ₀) :=
    analyticAt_fst.comp analyticAt_fst
  have hfst2 : AnalyticAt ℂ (fun p : (E × (Fin d → ℂ)) × ℂ => p.1.2) ((0, 0), ζ₀) :=
    analyticAt_snd.comp analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun p : (E × (Fin d → ℂ)) × ℂ => p.2) ((0, 0), ζ₀) :=
    analyticAt_snd
  have hcoord : ∀ j : Fin d, AnalyticAt ℂ
      (fun p : (E × (Fin d → ℂ)) × ℂ => p.1.2 j) ((0, 0), ζ₀) := by
    intro j
    exact ((ContinuousLinearMap.proj j).analyticAt _).comp hfst2
  fun_prop

/-- Analyticity of the quotient integral. -/
private theorem wprep_analyticAt_quotient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r)) :
    AnalyticAt ℂ (fun y : (E × (Fin d → ℂ)) × ℂ =>
      ∮ ζ in C((0 : ℂ), ρ), f (y.1.1, ζ) /
        ((ζ ^ d + ∑ j : Fin d, y.1.2 j * ζ ^ (j : ℕ)) * (ζ - y.2)))
      ((0, 0), 0) := by
  refine wprep_analyticAt_circleIntegral
    (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => f (p.1.1.1, p.2) /
      ((p.2 ^ d + ∑ j : Fin d, p.1.1.2 j * p.2 ^ (j : ℕ)) * (p.2 - p.1.2)))
    ((0, 0), 0) 0 ρ hρ ?_
  intro ζ₀ hζ₀
  have hζ0 : ζ₀ ≠ 0 := by
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ₀
    linarith
  have hnorm : ‖ζ₀‖ = ρ := mem_sphere_zero_iff_norm.mp hζ₀
  have hmem : ((0 : E), ζ₀) ∈ Metric.ball (0 : E × ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _), hnorm]
    exact hρr
  have hf_at : AnalyticAt ℂ f ((0 : E), ζ₀) := hfball _ hmem
  have hden : ((ζ₀ ^ d + ∑ j : Fin d, ((0, 0) : E × (Fin d → ℂ)).2 j * ζ₀ ^ (j : ℕ))
      * (ζ₀ - (((0, 0), 0) : (E × (Fin d → ℂ)) × ℂ).2)) ≠ 0 := by
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
    exact mul_ne_zero (pow_ne_zero _ hζ0) hζ0
  have h111 : AnalyticAt ℂ (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => p.1.1.1)
      (((0, 0), 0), ζ₀) :=
    analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)
  have h112 : AnalyticAt ℂ (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => p.1.1.2)
      (((0, 0), 0), ζ₀) :=
    analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  have h12 : AnalyticAt ℂ (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => p.1.2)
      (((0, 0), 0), ζ₀) :=
    analyticAt_snd.comp analyticAt_fst
  have h2 : AnalyticAt ℂ (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => p.2)
      (((0, 0), 0), ζ₀) :=
    analyticAt_snd
  have hcoord : ∀ j : Fin d, AnalyticAt ℂ
      (fun p : ((E × (Fin d → ℂ)) × ℂ) × ℂ => p.1.1.2 j) (((0, 0), 0), ζ₀) := by
    intro j
    exact ((ContinuousLinearMap.proj j).analyticAt _).comp h112
  fun_prop

/-- Analyticity of the linearized moment map along a line. -/
private theorem wprep_analyticAt_moment_line
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    (α : Fin d → ℂ) :
    AnalyticAt ℂ (fun t : ℂ => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (0, ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))) 0 := by
  refine analyticAt_pi_iff.mpr fun m => ?_
  refine wprep_analyticAt_circleIntegral
    (fun q : ℂ × ℂ => f (0, q.2) * q.2 ^ (m : ℕ) *
      (∑ j : Fin d, α j * q.2 ^ (j : ℕ)) /
      (q.2 ^ d * (q.2 ^ d + ∑ j : Fin d, (q.1 • α) j * q.2 ^ (j : ℕ))))
    0 0 ρ hρ ?_
  intro ζ₀ hζ₀
  have hζ0 : ζ₀ ≠ 0 := by
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ₀
    linarith
  have hnorm : ‖ζ₀‖ = ρ := mem_sphere_zero_iff_norm.mp hζ₀
  have hmem : ((0 : E), ζ₀) ∈ Metric.ball (0 : E × ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _), hnorm]
    exact hρr
  have hf_at : AnalyticAt ℂ f ((0 : E), ζ₀) := hfball _ hmem
  have hden : (ζ₀ ^ d * (ζ₀ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ₀ ^ (j : ℕ)))
      ≠ 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero, add_zero]
    exact mul_ne_zero (pow_ne_zero _ hζ0) (pow_ne_zero _ hζ0)
  have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1) (0, ζ₀) := analyticAt_fst
  have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2) (0, ζ₀) := analyticAt_snd
  have hsmul : ∀ j : Fin d, AnalyticAt ℂ
      (fun q : ℂ × ℂ => (q.1 • α) j) (0, ζ₀) := by
    intro j
    have e : (fun q : ℂ × ℂ => (q.1 • α) j) = (fun q : ℂ × ℂ => q.1 • α j) := by
      funext q
      exact Pi.smul_apply _ _ _
    rw [e]
    exact analyticAt_fst.smul analyticAt_const
  fun_prop

/-- Base values of the moments vanish. -/
private theorem wprep_moment_base_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ) :
    (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) = 0 := by
  funext m
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hEq : Set.EqOn (fun ζ => f (0, ζ) * ζ ^ (m : ℕ) / ζ ^ d)
      (fun ζ => g ζ * ζ ^ (d + (m : ℕ)) / ζ ^ d)
      (Metric.sphere (0 : ℂ) ρ) := by
    intro ζ hζ
    have hmem : ζ ∈ Metric.closedBall (0 : ℂ) ρ :=
      Metric.sphere_subset_closedBall hζ
    change f (0, ζ) * ζ ^ (m : ℕ) / ζ ^ d = g ζ * ζ ^ (d + (m : ℕ)) / ζ ^ d
    rw [hfg ζ hmem]
    ring
  rw [circleIntegral.integral_congr hρ0 hEq]
  exact wprep_circleIntegral_pow_ratio_eq_zero g ρ hρ hg d (d + (m : ℕ))
    (Nat.le_add_right _ _)

/-- Base value of the quotient integral. -/
private theorem wprep_quotient_base
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ ζ in C((0 : ℂ), ρ), f (0, ζ) /
      ((ζ ^ d + ∑ j : Fin d, ((0 : E × (Fin d → ℂ)).2) j * ζ ^ (j : ℕ)) *
        (ζ - 0))) = g 0 := by
  have hρ0 : (0 : ℝ) ≤ ρ := hρ.le
  simp only [Prod.snd_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    sub_zero]
  have hEq : Set.EqOn (fun ζ => f (0, ζ) / (ζ ^ d * ζ))
      (fun ζ => g ζ * ζ ^ 0 / ζ ^ 1)
      (Metric.sphere (0 : ℂ) ρ) := by
    intro ζ hζ
    have hmem : ζ ∈ Metric.closedBall (0 : ℂ) ρ :=
      Metric.sphere_subset_closedBall hζ
    have hζ0 : ζ ≠ 0 := by
      intro hcon
      rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
      linarith
    have hpow : ζ ^ d ≠ 0 := pow_ne_zero _ hζ0
    change f (0, ζ) / (ζ ^ d * ζ) = g ζ * ζ ^ 0 / ζ ^ 1
    rw [hfg ζ hmem]
    field_simp
  rw [circleIntegral.integral_congr hρ0 hEq,
    wprep_circleIntegral_pow_ratio_eq_two_pi_I g ρ hρ hg 1 0 rfl,
    inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

/-- Each central slice of `f` is differentiable on the closed disc. -/
private theorem wprep_slice_differentiableOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {r ρ : ℝ} (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r)) :
    DifferentiableOn ℂ (fun ζ : ℂ => f ((0 : E), ζ))
      (Metric.closedBall (0 : ℂ) ρ) := by
  have hpair : DifferentiableOn ℂ (fun ζ : ℂ => ((0 : E), ζ))
      (Metric.closedBall (0 : ℂ) ρ) :=
    (differentiableOn_const (0 : E)).prodMk differentiableOn_id
  have hmaps : Set.MapsTo (fun ζ : ℂ => ((0 : E), ζ))
      (Metric.closedBall (0 : ℂ) ρ) (Metric.ball (0 : E × ℂ) r) := by
    intro ζ hζ
    have hζn : ‖ζ‖ ≤ ρ := by
      have h1 : dist ζ 0 ≤ ρ := Metric.mem_closedBall.mp hζ
      simpa using h1
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _)]
    exact lt_of_le_of_lt hζn hρr
  exact hfball.differentiableOn.comp hpair hmaps

/-- Coordinate form of the vanishing base moments. -/
private theorem wprep_moment_base_zero_coord
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ)
    (m : Fin d) :
    (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) / ζ ^ d) = 0 := by
  have hbase := wprep_moment_base_zero (E := E) hρ hg hfg (f := f) (d := d)
  have hm := congrFun hbase m
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hm
  exact hm

/-- Pointwise polynomial identity for the moment difference. -/
private theorem wprep_moment_pointwise
    (d : ℕ) (α : Fin d → ℂ) (t ζ : ℂ)
    (hζ : ζ ^ d ≠ 0)
    (hP : ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ) ≠ 0)
    (a : ℂ) (m : ℕ) :
    a * ζ ^ m / (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)) - a * ζ ^ m / ζ ^ d
      = (-t) * (a * ζ ^ m * (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))) := by
  have hPs : ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)
      = ζ ^ d + t * ∑ j : Fin d, α j * ζ ^ (j : ℕ) := by
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hPs] at hP ⊢
  field_simp
  ring

/-- Value of the linearized map at `t = 0`. -/
private theorem wprep_moment_line_value_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ)
    (α : Fin d → ℂ) (m : Fin d) :
    (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ ^ (j : ℕ))))
      = ∑ j : Fin d, α j *
        (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d) := by
  have hb0 : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, (0 : Fin d → ℂ) j * ζ ^ (j : ℕ) ≠ 0 := by
    intro ζ hζ
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    apply pow_ne_zero _ _
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
    linarith
  have hint : ∀ j : Fin d, CircleIntegrable
      (fun ζ => α j * (g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) 0 ρ := by
    intro j
    have hmj := wprep_moment_integrable g ρ hρ hg d 0 hb0 ((m : ℕ) + (j : ℕ))
    have hmj' : CircleIntegrable
        (fun ζ => g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d) 0 ρ := by
      simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero] using hmj
    have hc : ContinuousOn (fun _ : ℂ => α j) (Metric.sphere 0 |ρ|) :=
      continuous_const.continuousOn
    have hmj2 := CircleIntegrable.continuousOn_mul hmj' hc
    have heq : Set.EqOn ((fun _ : ℂ => α j) *
        (fun ζ => g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d))
        (fun ζ => α j * (g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d))
        (Metric.sphere 0 |ρ|) := by
      intro ζ _
      simp only [Pi.mul_apply]
    exact (circleIntegrable_congr heq).mp hmj2
  have hterm : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ ^ (j : ℕ)))
      = ∑ j : Fin d, α j * (g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d) := by
    intro ζ hζ
    have hmem : ζ ∈ Metric.closedBall (0 : ℂ) ρ :=
      Metric.sphere_subset_closedBall hζ
    have hζd : ζ ^ d ≠ 0 := by
      apply pow_ne_zero _ _
      intro hcon
      rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
      linarith
    have hP0 : ζ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ ^ (j : ℕ) = ζ ^ d := by
      simp only [Pi.smul_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero,
        add_zero]
    rw [hP0, hfg ζ hmem, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    field_simp
  have hEq : Set.EqOn
      (fun ζ => f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ ^ (j : ℕ))))
      (fun ζ => ∑ j : Fin d, α j * (g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d))
      (Metric.sphere (0 : ℂ) ρ) := hterm
  rw [circleIntegral.integral_congr hρ.le hEq,
    circleIntegral.integral_fun_sum (fun j _ => hint j)]
  exact Finset.sum_congr rfl fun j _ =>
    circleIntegral.integral_const_mul _ _ _ _

/-- The moment line equals a scalar multiple of the linearized map near `t = 0`. -/
private theorem wprep_moment_line_eventuallyEq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ)
    (α : Fin d → ℂ) :
    (fun t : ℂ => (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) ((0 : E), t • α))
      =ᶠ[𝓝 (0 : ℂ)] ((fun t : ℂ => -t) • (fun t : ℂ => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ))))) := by
  have hlim : Filter.Tendsto (fun t : ℂ => t • α) (𝓝 (0 : ℂ))
      (𝓝 (0 : Fin d → ℂ)) := by
    have hca : ContinuousAt (fun t : ℂ => t • α) (0 : ℂ) :=
      (continuous_id.smul continuous_const).continuousAt
    have h1 : Filter.Tendsto (fun t : ℂ => t • α) (𝓝 (0 : ℂ))
        (𝓝 ((0 : ℂ) • α)) := hca.tendsto
    rwa [zero_smul] at h1
  have hslice := wprep_slice_differentiableOn (E := E) hρr hfball (f := f)
  filter_upwards [hlim.eventually (wprep_monic_ne_zero_eventually d ρ hρ)]
    with t ht
  funext m
  have hb0 : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, (0 : Fin d → ℂ) j * ζ ^ (j : ℕ) ≠ 0 := by
    intro ζ hζ
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    apply pow_ne_zero _ _
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
    linarith
  have hA : CircleIntegrable
      (fun ζ => f ((0 : E), ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ))) 0 ρ :=
    wprep_moment_integrable _ ρ hρ hslice d (t • α) ht m
  have hB : CircleIntegrable
      (fun ζ => f ((0 : E), ζ) * ζ ^ (m : ℕ) / ζ ^ d) 0 ρ := by
    have hB' := wprep_moment_integrable (fun ζ => f ((0 : E), ζ)) ρ hρ hslice
      d 0 hb0 m
    simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero] using hB'
  have h0m := wprep_moment_base_zero_coord (E := E) hρ hg hfg (f := f) m
  have hsub := circleIntegral.integral_sub hA hB
  rw [h0m, sub_zero] at hsub
  change (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) /
      (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))
    = (-t) • (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ))))
  rw [smul_eq_mul, ← circleIntegral.integral_const_mul, ← hsub]
  apply circleIntegral.integral_congr hρ.le
  intro ζ hζ
  have hζd : ζ ^ d ≠ 0 := by
    apply pow_ne_zero _ _
    intro hcon
    rw [mem_sphere_zero_iff_norm, hcon, norm_zero] at hζ
    linarith
  exact wprep_moment_pointwise d α t ζ hζd (ht ζ hζ) _ _

/-- Derivative of the moment map along a line through the base point. -/
private theorem wprep_hasDerivAt_moment_line
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ)
    (α : Fin d → ℂ) :
    HasDerivAt (fun t : ℂ => (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) ((0 : E), t • α))
      (fun m : Fin d => -∑ j : Fin d, α j *
        (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) 0 := by
  have hN : AnalyticAt ℂ (fun t : ℂ => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))) 0 :=
    wprep_analyticAt_moment_line hρ hρr hfball α
  have hNder := hN.differentiableAt.hasDerivAt
  have hscalar : HasDerivAt (fun t : ℂ => -t) (-1 : ℂ) (0 : ℂ) := by
    have h := (hasDerivAt_id (0 : ℂ)).neg
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    rfl
  have hsmul := hscalar.smul hNder
  have hEq := wprep_moment_line_eventuallyEq hρ hρr hfball hg hfg α
  simp only [neg_zero] at hsmul
  have e1 : (0 : ℂ) • deriv (fun t : ℂ => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))) 0 = 0 := by
    simp
  rw [e1, zero_add] at hsmul
  have hderiv : ((-1 : ℂ) • ((fun t : ℂ => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, (t • α) j * ζ ^ (j : ℕ)))) 0))
      = (fun m : Fin d => -∑ j : Fin d, α j *
        (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) := by
    funext m
    change (-1 : ℂ) • (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) * ζ ^ (m : ℕ) *
        (∑ j : Fin d, α j * ζ ^ (j : ℕ)) /
        (ζ ^ d * (ζ ^ d + ∑ j : Fin d, ((0 : ℂ) • α) j * ζ ^ (j : ℕ)))) = _
    rw [wprep_moment_line_value_zero (E := E) hρ hg hfg (f := f) α m]
    simp
  rw [hderiv] at hsmul
  exact hsmul.congr_of_eventuallyEq hEq

/-- Formula for the Jacobian applied to a vector. -/
private theorem wprep_jacobian_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ)
    (α : Fin d → ℂ) :
    ((fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
      ContinuousLinearMap.inr ℂ E (Fin d → ℂ)) α)
      = (fun m : Fin d => -∑ j : Fin d, α j *
        (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) := by
  have hG : AnalyticAt ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) :=
    wprep_analyticAt_moment hρ hρr hfball
  have hGfd := hG.differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℂ => ((0 : E), t • α))
      ((ContinuousLinearMap.inr ℂ E (Fin d → ℂ)) α) 0 := by
    have hbase : HasDerivAt (fun y : ℂ => id y • ((0 : E), α))
        ((1 : ℂ) • ((0 : E), α)) 0 :=
      (hasDerivAt_id (0 : ℂ)).smul_const _
    have hval : ((1 : ℂ) • ((0 : E), (α : Fin d → ℂ)))
        = (ContinuousLinearMap.inr ℂ E (Fin d → ℂ)) α := by
      simp
    rw [hval] at hbase
    refine hbase.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp
  have hy : ((0 : E), (0 : Fin d → ℂ)) = ((0 : E), (0 : ℂ) • α) :=
    Prod.ext rfl (by simp)
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (hl := hGfd) (hf := hline)
    (hy := hy)
  have hfun : ((fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) ∘
      (fun t : ℂ => ((0 : E), t • α)))
      =ᶠ[𝓝 (0 : ℂ)] (fun t : ℂ => (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) ((0 : E), t • α)) :=
    Filter.Eventually.of_forall fun t => rfl
  have hcomp2 := hcomp.congr_of_eventuallyEq hfun
  have hN11 := wprep_hasDerivAt_moment_line hρ hρr hfball hg hfg α
  have heq := hcomp2.unique hN11
  rw [ContinuousLinearMap.comp_apply]
  exact heq

/-- Injectivity of an anti-triangular moment matrix. -/
private theorem wprep_jacobian_injective
    {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hg0 : g (0 : ℂ) ≠ 0)
    (L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    (hform : ∀ α : Fin d → ℂ, L α = fun m : Fin d => -∑ j : Fin d, α j *
      (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) :
    Function.Injective L := by
  intro α β hab
  have hsub : L (α - β) = 0 := by
    rw [map_sub, hab, sub_self]
  have hcoord : ∀ m : Fin d, ∑ j : Fin d, (α - β) j *
      (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d) = 0 := by
    intro m
    have hm := congrFun hsub m
    rw [hform (α - β)] at hm
    simpa only [Pi.zero_apply, neg_eq_zero] using hm
  have hc_ge : ∀ k : ℕ, d ≤ k →
      (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ k / ζ ^ d) = 0 :=
    fun k hk => wprep_circleIntegral_pow_ratio_eq_zero g ρ hρ hg d k hk
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · funext j
    exact Fin.elim0 j
  · have hc_sub : (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ (d - 1) / ζ ^ d)
        = 2 * Real.pi * Complex.I * g 0 :=
      wprep_circleIntegral_pow_ratio_eq_two_pi_I g ρ hρ hg d (d - 1) (by omega)
    have hc0 : 2 * Real.pi * Complex.I * g (0 : ℂ) ≠ 0 :=
      mul_ne_zero Complex.two_pi_I_ne_zero hg0
    have key : ∀ n : ℕ, ∀ j : Fin d, (j : ℕ) = n → (α - β) j = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro j hj
        have hmj : ((Fin.rev j : Fin d) : ℕ) = d - ((j : ℕ) + 1) :=
          Fin.val_rev _
        have hmsum : ((Fin.rev j : Fin d) : ℕ) + (j : ℕ) = d - 1 := by
          omega
        have hrow := hcoord (Fin.rev j)
        have h0 : ∀ i ∈ Finset.univ, i ≠ j → (α - β) i *
            (∮ ζ in C((0 : ℂ), ρ),
              g ζ * ζ ^ (((Fin.rev j : Fin d) : ℕ) + (i : ℕ)) / ζ ^ d) = 0 := by
          intro i _ hii
          by_cases hlt : (i : ℕ) < (j : ℕ)
          · have hi0 := ih _ (lt_of_lt_of_le hlt hj.le) i rfl
            rw [hi0, zero_mul]
          · have hji : (j : ℕ) < (i : ℕ) := by
              have hne : (i : ℕ) ≠ (j : ℕ) :=
                fun h => hii (Fin.val_injective h)
              omega
            have hge : d ≤ ((Fin.rev j : Fin d) : ℕ) + (i : ℕ) := by
              omega
            rw [hc_ge _ hge, mul_zero]
        rw [Finset.sum_eq_single j h0 (by simp)] at hrow
        rw [hmsum, hc_sub] at hrow
        exact (mul_eq_zero.mp hrow).resolve_right hc0
    have h0 : α - β = 0 := by
      funext j
      exact key _ j rfl
    exact sub_eq_zero.mp h0

/-- Invertibility of the partial Jacobian in the `b` variable. -/
private theorem wprep_jacobian_isInvertible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {d : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hg0 : g (0 : ℂ) ≠ 0)
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ) :
    (fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
      ContinuousLinearMap.inr ℂ E (Fin d → ℂ)).IsInvertible := by
  have hform : ∀ α : Fin d → ℂ,
      ((fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
        ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
          (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
        ContinuousLinearMap.inr ℂ E (Fin d → ℂ)) α)
        = (fun m : Fin d => -∑ j : Fin d, α j *
          (∮ ζ in C((0 : ℂ), ρ), g ζ * ζ ^ ((m : ℕ) + (j : ℕ)) / ζ ^ d)) :=
    fun α => wprep_jacobian_apply hρ hρr hfball hg hfg α
  have hinj : Function.Injective
      ((fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
        ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
          (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
        ContinuousLinearMap.inr ℂ E (Fin d → ℂ))) :=
    wprep_jacobian_injective hρ hg hg0 _ hform
  have hinj' : Function.Injective
      (((fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
        ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
          (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
        ContinuousLinearMap.inr ℂ E (Fin d → ℂ)) :
        (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))) := hinj
  refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj').toContinuousLinearEquiv, ?_⟩
  ext x
  simp only [ContinuousLinearEquiv.coe_coe,
    LinearEquiv.coe_toContinuousLinearEquiv',
    LinearEquiv.coe_ofInjectiveEndo, ContinuousLinearMap.coe_coe]

/-- The implicit coefficient map. -/
private theorem wprep_implicit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ}
    {d : ℕ} {g : ℂ → ℂ} (hg0 : g (0 : ℂ) ≠ 0)
    {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hfball : AnalyticOnNhd ℂ f (Metric.ball (0 : E × ℂ) r))
    (hgball : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) ρ))
    (hfg : ∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, f ((0 : E), ζ) = ζ ^ d * g ζ) :
    ∃ ψ : E → (Fin d → ℂ), ψ 0 = 0 ∧ AnalyticAt ℂ ψ 0 ∧
      ∀ᶠ z in 𝓝 (0 : E),
        (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
          ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
            (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (z, ψ z) = 0 := by
  have := FiniteDimensional.complete ℂ E
  have hG : AnalyticAt ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) :=
    wprep_analyticAt_moment hρ hρr hfball
  have hGc : ContDiffAt ℂ ω (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) :=
    hG.contDiffAt
  have hJ : (fderiv ℂ (fun x : E × (Fin d → ℂ) => fun m : Fin d =>
      ∮ ζ in C((0 : ℂ), ρ), f (x.1, ζ) * ζ ^ (m : ℕ) /
        (ζ ^ d + ∑ j : Fin d, x.2 j * ζ ^ (j : ℕ))) (0, 0) ∘L
      ContinuousLinearMap.inr ℂ E (Fin d → ℂ)).IsInvertible :=
    wprep_jacobian_isInvertible hρ hρr hfball hgball hg0 hfg
  refine ⟨hGc.implicitFunction (by simp) hJ, ?_, ?_, ?_⟩
  · exact hGc.implicitFunction_apply_self (by simp) hJ
  · exact (hGc.contDiffAt_implicitFunction (by simp) hJ).analyticAt
  · have hev := hGc.eventually_apply_implicitFunction (by simp) hJ
    have hbase := wprep_moment_base_zero (E := E) hρ hgball hfg (f := f)
      (d := d)
    filter_upwards [hev] with z hz
    rw [hz]
    exact hbase

/--
Let `E` be finite-dimensional over `ℂ`, `f : E × ℂ → ℂ` analytic at `0` with `f (0, w)=w^d g w`
near `0` for analytic `g`, `g 0 ≠ 0`. Then near `0`, `f p = u p * (p.2^d + ∑ j, a_j p.1 *
p.2^(j:ℕ))` for analytic `a_j : E → ℂ`, `a_j 0=0` and unit `u`, `u 0≠0`. Source: Weierstrass
preparation theorem in several complex variables; see Hörmander; Lean is finite-dimensional E × ℂ
product form, order d slice factorization w^d g w, Weierstrass polynomial with vanishing
coefficients and unit u, local open U, fixed field ℂ specialization.

Proves `Wanted` entry `weierstrass_preparation`.
-/
theorem weierstrass_preparation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f (0 : E × ℂ))
    {d : ℕ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g (0 : ℂ)) (hg0 : g (0 : ℂ) ≠ 0)
    (h_order : ∀ᶠ w in 𝓝 (0 : ℂ), f ((0 : E), w) = w ^ d * g w) :
    ∃ (a : Fin d → E → ℂ) (u : E × ℂ → ℂ),
      (∀ j, AnalyticAt ℂ (a j) (0 : E)) ∧
      (∀ j, a j (0 : E) = 0) ∧
      AnalyticAt ℂ u (0 : E × ℂ) ∧ u (0 : E × ℂ) ≠ 0 ∧
      ∃ U : Set (E × ℂ), IsOpen U ∧ (0 : E × ℂ) ∈ U ∧
        ∀ p ∈ U, f p = u p * (p.2 ^ d + ∑ j : Fin d, a j p.1 * p.2 ^ (j : ℕ)) := by
  obtain ⟨r, ρ, hρ, hρr, hfball, hgball, hfg, hslice⟩ :=
    wprep_setup hf hg h_order
  obtain ⟨ψ, hψ0, hψan, hψvan⟩ :=
    wprep_implicit hg0 hρ hρr hfball hgball hfg
  have hψcont : ContinuousAt ψ (0 : E) := hψan.continuousAt
  have hlim : Filter.Tendsto ψ (𝓝 (0 : E)) (𝓝 (0 : Fin d → ℂ)) := by
    have h1 : Filter.Tendsto ψ (𝓝 (0 : E)) (𝓝 (ψ (0 : E))) :=
      hψcont.tendsto
    rwa [hψ0] at h1
  have hnonvan : ∀ᶠ z in 𝓝 (0 : E), ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ,
      ζ ^ d + ∑ j : Fin d, ψ z j * ζ ^ (j : ℕ) ≠ 0 :=
    hlim.eventually (wprep_monic_ne_zero_eventually d ρ hρ)
  have hr0 : 0 < r := lt_trans hρ hρr
  have hball : ∀ᶠ z in 𝓝 (0 : E), ‖z‖ < r := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hr0] with z hz
    simpa using hz
  have hcomb := hψvan.and (hnonvan.and hball)
  rw [Metric.eventually_nhds_iff] at hcomb
  obtain ⟨δ, hδ0, hδ⟩ := hcomb
  have hQ : AnalyticAt ℂ (fun y : (E × (Fin d → ℂ)) × ℂ =>
      ∮ ζ in C((0 : ℂ), ρ), f (y.1.1, ζ) /
        ((ζ ^ d + ∑ j : Fin d, y.1.2 j * ζ ^ (j : ℕ)) * (ζ - y.2)))
      ((0, 0), 0) :=
    wprep_analyticAt_quotient hρ hρr hfball
  have hψfst : AnalyticAt ℂ (ψ ∘ fun p : E × ℂ => p.1) (0 : E × ℂ) :=
    AnalyticAt.comp (g := ψ) (f := fun p : E × ℂ => p.1) (x := (0 : E × ℂ))
      hψan analyticAt_fst
  have hΦraw := (analyticAt_fst.prod hψfst).prod analyticAt_snd
  have hΦ : AnalyticAt ℂ (fun p : E × ℂ => ((p.1, ψ p.1), p.2))
      (0 : E × ℂ) := by
    refine hΦraw.congr (Filter.Eventually.of_forall fun p => ?_)
    rfl
  have hΦ0 : ((fun p : E × ℂ => ((p.1, ψ p.1), p.2)) (0 : E × ℂ))
      = ((0, 0), 0) := by
    simp [hψ0]
  have hQu : AnalyticAt ℂ ((fun y : (E × (Fin d → ℂ)) × ℂ =>
      ∮ ζ in C((0 : ℂ), ρ), f (y.1.1, ζ) /
        ((ζ ^ d + ∑ j : Fin d, y.1.2 j * ζ ^ (j : ℕ)) * (ζ - y.2))) ∘
      (fun p : E × ℂ => ((p.1, ψ p.1), p.2))) (0 : E × ℂ) :=
    hQ.comp_of_eq hΦ hΦ0
  have hu_an : AnalyticAt ℂ (fun p : E × ℂ =>
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ ζ in C((0 : ℂ), ρ), f (p.1, ζ) /
          ((ζ ^ d + ∑ j : Fin d, ψ p.1 j * ζ ^ (j : ℕ)) * (ζ - p.2))))
      (0 : E × ℂ) := by
    have hconst : AnalyticAt ℂ (fun _ : E × ℂ => (2 * Real.pi * Complex.I)⁻¹)
        (0 : E × ℂ) := analyticAt_const
    have hmul := hconst.mul hQu
    refine hmul.congr (Filter.Eventually.of_forall fun p => ?_)
    rfl
  have hu0val : (2 * Real.pi * Complex.I)⁻¹ *
      (∮ ζ in C((0 : ℂ), ρ), f ((0 : E), ζ) /
        ((ζ ^ d + ∑ j : Fin d, ψ (0 : E) j * ζ ^ (j : ℕ)) * (ζ - (0 : ℂ))))
      = g (0 : ℂ) := by
    have hbase := wprep_quotient_base (E := E) hρ hgball hfg (f := f) (d := d)
    rw [hψ0]
    simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      Prod.snd_zero] using hbase
  refine ⟨fun j z => ψ z j,
    fun p => (2 * Real.pi * Complex.I)⁻¹ *
      (∮ ζ in C((0 : ℂ), ρ), f (p.1, ζ) /
        ((ζ ^ d + ∑ j : Fin d, ψ p.1 j * ζ ^ (j : ℕ)) * (ζ - p.2))),
    fun j => analyticAt_pi_iff.mp hψan j,
    fun j => by simp [hψ0],
    hu_an, ?_, Metric.ball (0 : E) δ ×ˢ Metric.ball (0 : ℂ) ρ, ?_, ?_, ?_⟩
  · -- `u 0 = g 0 ≠ 0`
    have hu0 : (fun p : E × ℂ => (2 * Real.pi * Complex.I)⁻¹ *
        (∮ ζ in C((0 : ℂ), ρ), f (p.1, ζ) /
          ((ζ ^ d + ∑ j : Fin d, ψ p.1 j * ζ ^ (j : ℕ)) * (ζ - p.2))))
        (0 : E × ℂ) ≠ 0 := by
      have e := hu0val
      simp only [Prod.fst_zero, Prod.snd_zero] at e ⊢
      rw [e]
      exact hg0
    exact hu0
  · exact IsOpen.prod Metric.isOpen_ball Metric.isOpen_ball
  · exact ⟨Metric.mem_ball_self hδ0, Metric.mem_ball_self hρ⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := hp
    have h1 : ‖p.1‖ < δ := by
      rwa [Metric.mem_ball, dist_zero_right] at hp1
    have hzδ : p.1 ∈ Metric.ball (0 : E) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact h1
    obtain ⟨hi, hii, hiii⟩ := hδ hzδ
    have hmom : ∀ i : ℕ, i < d →
        (∮ ζ in C((0 : ℂ), ρ), f (p.1, ζ) * ζ ^ i /
          (ζ ^ d + ∑ j : Fin d, ψ p.1 j * ζ ^ (j : ℕ))) = 0 := by
      intro i hii2
      have hm := congrFun hi ⟨i, hii2⟩
      simpa using hm
    have hfac := wprep_eq_mul_circleIntegral_of_moments_eq_zero
      (fun ζ => f (p.1, ζ)) ρ hρ (hslice p.1 hiii) d (ψ p.1) hii hmom p.2 hp2
    have hp12 : p = (p.1, p.2) := Prod.mk.eta.symm
    rw [hp12, mul_comm]
    exact hfac

end MathlibExt.Analysis.Complex.WeierstrassPreparationWanted

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/659ef23bcdfdd72f7cee59585391cf9111265248/proofs/mo-304010.lean (via LTS Wiki)
/-
Adapted from Mikhail Borisov, transformer, 75d7c05ad1497e3453ab61c65e70d603eb5463a0.
The polynomial routines in the following section are specialized to complex
coefficients. Preparation at a root uses the complex theorem above.
A root of the central polynomial exists by algebraic closedness, so the
Newton induction requires no accumulation or sign assumptions.
The distinguished polynomial and monicity calculation are adapted from
Bochao Kong's classical-complex-wpt, b4a7273fe5c9752753c52e10494097569089642d,
and LocalComplexGeometry, under the repository's Apache-2.0 license.

MIT License

Copyright (c) 2026 Mikhail Borisov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open Filter Polynomial Finset
open scoped Topology BigOperators
noncomputable section
namespace CriticalBranches
open MathlibExt.Analysis.Complex.WeierstrassPreparationWanted

theorem analytic_newton_coefficient_scaling {d : ℕ} (a : Fin d → ℂ → ℂ)
    (ha : ∀ i, AnalyticAt ℂ (a i) 0) (ha0 : ∀ i, a i 0 = 0)
    (hnonzero : ∃ i, ¬ ∀ᶠ t in nhds (0 : ℂ), a i t = 0) :
    ∃ (p q : ℕ) (b : Fin d → ℂ → ℂ), 0 < p ∧ 0 < q ∧
      (∀ i, AnalyticAt ℂ (b i) 0) ∧ (∃ i, b i 0 ≠ 0) ∧
      (∀ i, (∀ᶠ t in nhds (0 : ℂ), a i t = 0) → b i = fun _ => 0) ∧
      ∀ᶠ s in nhds (0 : ℂ), ∀ i, a i (s ^ q) = s ^ (p * (d - i.val)) * b i s := by
  classical
  have horders (i : Fin d) : ∃ (m : ℕ) (g : ℂ → ℂ), 0 < m ∧
      AnalyticAt ℂ g 0 ∧ (g 0 = 0 → g = fun _ => 0) ∧
      ∀ᶠ t in nhds (0 : ℂ), a i t = t ^ m * g t := by
    by_cases hzero : ∀ᶠ t in nhds (0 : ℂ), a i t = 0
    · exact ⟨1, fun _ => 0, by omega, analyticAt_const, fun _ => rfl, by simpa using hzero⟩
    obtain ⟨m, g, hg, hg0, hfac⟩ :=
      (ha i).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hzero
    have hm : 0 < m := by
      by_contra hn
      have hm0 : m = 0 := by omega
      have heq := hfac.self_of_nhds
      simp only [ha0, hm0, pow_zero, one_smul] at heq
      exact hg0 heq.symm
    exact ⟨m, g, hm, hg, fun h => (hg0 h).elim,
      by simpa only [sub_zero, smul_eq_mul] using hfac⟩
  choose m g hm hg hzero hfactor using horders
  let S : Finset (Fin d) := univ.filter (fun i => g i 0 ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hnonzero
    refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro hi0
    have hgi := hzero i hi0
    apply hi
    simpa only [hgi, mul_zero] using hfactor i
  obtain ⟨j, hj, hminimal⟩ := S.exists_min_image
    (fun i => (m i : ℚ) / (d - i.val : ℕ)) hS
  let p : ℕ := m j
  let q : ℕ := d - j.val
  have hq : 0 < q := by dsimp only [q]; omega
  have hweight (i : Fin d) (hi : g i 0 ≠ 0) : p * (d - i.val) ≤ q * m i := by
    have hmin := hminimal i (mem_filter.mpr ⟨mem_univ _, hi⟩)
    have hdi : (0 : ℚ) < (d - i.val : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt i.isLt
    have hdj : (0 : ℚ) < (d - j.val : ℕ) := by exact_mod_cast hq
    have h := (div_le_div_iff₀ hdj hdi).mp hmin
    have hnat : m j * (d - i.val) ≤ m i * (d - j.val) := by exact_mod_cast h
    simpa only [p, q, Nat.mul_comm] using hnat
  let b : Fin d → ℂ → ℂ := fun i => if g i 0 = 0 then fun _ => 0 else
    fun s => s ^ (q * m i - p * (d - i.val)) * g i (s ^ q)
  have hb (i : Fin d) : AnalyticAt ℂ (b i) 0 := by
    by_cases hi : g i 0 = 0
    · simpa only [b, if_pos hi] using (analyticAt_const (v := (0 : ℂ)))
    have hgi : AnalyticAt ℂ (g i) ((0 : ℂ) ^ q) := by simpa [hq.ne'] using hg i
    simpa only [b, if_neg hi, Function.comp_def, id_eq] using
      (analyticAt_id.fun_pow (q * m i - p * (d - i.val))).fun_mul
        (hgi.comp (f := fun s : ℂ => s ^ q) (x := 0) (analyticAt_id.fun_pow q))
  have hj0 : g j 0 ≠ 0 := (mem_filter.mp hj).2
  have hbj0 : b j 0 ≠ 0 := by
    simp [b, hj0, p, q, Nat.mul_comm, hq.ne']
  refine ⟨p, q, b, hm j, hq, hb, ⟨j, hbj0⟩, ?_, ?_⟩
  · intro i hai
    have hi : g i 0 = 0 := by
      by_contra hi
      have hginonzero : ∀ᶠ t in nhds (0 : ℂ), g i t ≠ 0 :=
        (hg i).continuousAt.eventually_ne hi
      have hfact0 : ∀ᶠ t in nhds (0 : ℂ), t ^ m i * g i t = 0 := by
        filter_upwards [hai, hfactor i] with t ht hf
        rw [← hf, ht]
      have htpow : ∀ᶠ t in nhds (0 : ℂ), t ^ m i = 0 := by
        filter_upwards [hfact0, hginonzero] with t ht hne
        exact (mul_eq_zero.mp ht).resolve_right hne
      obtain ⟨t, ht, ht0⟩ := ((htpow.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0)).exists
      exact pow_ne_zero _ ht0 ht
    simp only [b, if_pos hi]
  · have ht : Tendsto (fun s : ℂ => s ^ q) (nhds 0) (nhds 0) := by
      simpa [hq.ne'] using
        ((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).fun_pow q).continuousAt.tendsto
    have hfac : ∀ᶠ s in nhds (0 : ℂ), ∀ i, a i (s ^ q) = (s ^ q) ^ m i * g i (s ^ q) :=
      eventually_all.mpr (fun i => ht.eventually (hfactor i))
    filter_upwards [hfac] with s hs
    intro i
    by_cases hi : g i 0 = 0
    · rw [hs i, hzero i hi]
      simp [b, hi]
    · rw [hs i]
      simp only [b, if_neg hi, ← pow_mul]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (hweight i hi)]

theorem newton_polynomial_factorization {d p q : ℕ}
    (a b : Fin d → ℂ → ℂ)
    (hcoeff : ∀ᶠ s in nhds (0 : ℂ), ∀ i,
      a i (s ^ q) = s ^ (p * (d - i.val)) * b i s) :
    ∀ᶠ s in nhds (0 : ℂ), ∀ y : ℂ,
      (s ^ p * y) ^ d + ∑ i : Fin d, a i (s ^ q) * (s ^ p * y) ^ i.val =
        s ^ (p * d) * (y ^ d + ∑ i : Fin d, b i s * y ^ i.val) := by
  filter_upwards [hcoeff] with s hs
  intro y
  rw [mul_add, mul_pow, ← pow_mul, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [hs i, mul_pow, ← pow_mul]
  have hexp : p * (d - i.val) + p * i.val = p * d := by
    rw [← Nat.mul_add, Nat.sub_add_cancel i.isLt.le]
  calc
    s ^ (p * (d - i.val)) * b i s * (s ^ (p * i.val) * y ^ i.val) =
        s ^ (p * (d - i.val) + p * i.val) * (b i s * y ^ i.val) := by
      rw [pow_add]
      ring
    _ = s ^ (p * d) * (b i s * y ^ i.val) := by rw [hexp]

theorem centered_polynomial_root_multiplicity_lt (P : Polynomial ℂ)
    (hmonic : P.Monic) (hcenter : P.nextCoeff = 0)
    (hnontrivial : P ≠ X ^ P.natDegree) (r : ℂ) (hroot : P.IsRoot r) :
    0 < P.rootMultiplicity r ∧ P.rootMultiplicity r < P.natDegree := by
  have hmpos : 0 < P.rootMultiplicity r := (rootMultiplicity_pos hmonic.ne_zero).mpr hroot
  have hdvd := pow_rootMultiplicity_dvd P r
  have hmle : P.rootMultiplicity r ≤ P.natDegree := by
    simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using
      natDegree_le_of_dvd hdvd hmonic.ne_zero
  refine ⟨hmpos, lt_of_le_of_ne hmle ?_⟩
  intro heq
  have hpow : P = (X - C r) ^ P.natDegree := by
    apply eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C r).pow _) hmonic
    · simpa only [heq] using hdvd
    · simp
  have hdpos : 0 < P.natDegree := by omega
  have hr : r = 0 := by
    rw [hpow, (monic_X_sub_C r).nextCoeff_pow, nextCoeff_X_sub_C, nsmul_eq_mul] at hcenter
    exact neg_eq_zero.mp ((mul_eq_zero.mp hcenter).resolve_left
      (by exact_mod_cast hdpos.ne'))
  apply hnontrivial
  simpa only [hr, C_0, sub_zero] using hpow

abbrev Base (n : ℕ) := Fin n → ℂ
def distinguishedPolynomial {n : ℕ} (d : ℕ) (a : Fin d → Base n → ℂ)
    (z : Base n) : Polynomial ℂ :=
  Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (a i z) * Polynomial.X ^ (i : ℕ)

theorem distinguishedPolynomial_monic {n : ℕ} (d : ℕ)
    (a : Fin d → Base n → ℂ) (z : Base n) :
    (distinguishedPolynomial d a z).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt (fun i => a i z))

def polynomialFamily (d : ℕ) (a : Fin d → ℂ → ℂ) (x : ℂ × ℂ) : ℂ :=
  x.2 ^ d + ∑ i : Fin d, a i x.1 * x.2 ^ i.val


def parameterPolynomial (d : ℕ) (a : Fin d → ℂ → ℂ) (t : ℂ) : Polynomial ℂ :=
  distinguishedPolynomial d (fun i (z : Base 1) => a i (z 0)) (fun _ => t)


theorem parameterPolynomial_eval {d : ℕ} (a : Fin d → ℂ → ℂ) (t y : ℂ) :
    (parameterPolynomial d a t).eval y = polynomialFamily d a (t, y) := by
  simp [parameterPolynomial, distinguishedPolynomial, polynomialFamily, eval_finsetSum]


theorem parameterPolynomial_monic {d : ℕ} (a : Fin d → ℂ → ℂ) (t : ℂ) :
    (parameterPolynomial d a t).Monic :=
  distinguishedPolynomial_monic d _ _


theorem polynomialFamily_analyticAt {d : ℕ} (a : Fin d → ℂ → ℂ)
    (ha : ∀ i, AnalyticAt ℂ (a i) 0) (r : ℂ) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => polynomialFamily d a (x.1, r + x.2)) 0 := by
  have hs : AnalyticAt ℂ (fun x : ℂ × ℂ => r + x.2) 0 :=
    analyticAt_const.fun_add analyticAt_snd
  apply (hs.fun_pow d).fun_add
  apply Finset.analyticAt_fun_sum
  intro i hi
  have hai : AnalyticAt ℂ (fun x : ℂ × ℂ => a i x.1) 0 :=
    (ha i).comp (f := fun x : ℂ × ℂ => x.1) (x := 0) analyticAt_fst
  exact hai.fun_mul (hs.fun_pow i.val)


theorem analytic_polynomial_preparation_at_root {d : ℕ}
    (a : Fin d → ℂ → ℂ) (ha : ∀ i, AnalyticAt ℂ (a i) 0)
    (r : ℂ) (hroot : (parameterPolynomial d a 0).IsRoot r) :
    let m := (parameterPolynomial d a 0).rootMultiplicity r
    ∃ (b : Fin m → ℂ → ℂ) (u : ℂ × ℂ → ℂ), 0 < m ∧
      (∀ i, AnalyticAt ℂ (b i) 0) ∧ (∀ i, b i 0 = 0) ∧
      AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ x in nhds (0 : ℂ × ℂ),
        polynomialFamily d a (x.1, r + x.2) = u x * polynomialFamily m b x := by
  let P := parameterPolynomial d a 0
  let m := P.rootMultiplicity r
  let Q := P /ₘ (X - C r) ^ m
  let g : ℂ → ℂ := fun t => Q.eval (r + t)
  have hshift : AnalyticAt ℂ (fun t : ℂ => r + t) 0 := analyticAt_const.fun_add analyticAt_id
  have hQ : AnalyticAt ℂ (fun y : ℂ => Q.eval y) (r + 0) :=
    AnalyticOnNhd.eval_polynomial Q _ (Set.mem_univ _)
  have hg : AnalyticAt ℂ g 0 :=
    hQ.comp (f := fun t : ℂ => r + t) (x := 0) hshift
  have hg0 : g 0 ≠ 0 := by
    simpa only [g, add_zero, Q, m] using eval_divByMonic_pow_rootMultiplicity_ne_zero r (parameterPolynomial_monic a 0).ne_zero
  have slice : ∀ᶠ t in 𝓝 (0 : ℂ), polynomialFamily d a (0, r + t) = t ^ m * g t := by
    refine Eventually.of_forall fun t => ?_
    rw [← parameterPolynomial_eval]
    have hfactor := congrArg (fun q : Polynomial ℂ => q.eval (r + t))
      (pow_mul_divByMonic_rootMultiplicity_eq P r)
    simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C,
      add_sub_cancel_left, sub_zero, smul_eq_mul, Q, g, m] using hfactor.symm
  obtain ⟨A, U, hA, hA0, hU, hU0, V, hV, hz, eq⟩ :=
    weierstrass_preparation (polynomialFamily_analyticAt a ha r) hg hg0 slice
  exact ⟨A, U, (rootMultiplicity_pos (parameterPolynomial_monic a 0).ne_zero).mpr hroot,
    hA, hA0, hU, hU0, (hV.eventually_mem hz).mono eq⟩

theorem parameterPolynomial_natDegree {d : ℕ} (a : Fin d → ℂ → ℂ) (t : ℂ) :
    (parameterPolynomial d a t).natDegree = d := by
  apply natDegree_eq_of_degree_eq_some
  change (X ^ d + ∑ i : Fin d, C (a i t) * X ^ i.val : Polynomial ℂ).degree = d
  have hlow := degree_sum_fin_lt (fun i : Fin d => a i t)
  have hlt : (∑ i : Fin d, C (a i t) * X ^ i.val : Polynomial ℂ).degree <
      (X ^ d : Polynomial ℂ).degree := by simpa using hlow
  rw [degree_add_eq_left_of_degree_lt hlt]
  simp


theorem parameterPolynomial_coeff {d : ℕ} (a : Fin d → ℂ → ℂ) (t : ℂ) (i : Fin d) :
    (parameterPolynomial d a t).coeff i.val = a i t := by
  simp only [parameterPolynomial, distinguishedPolynomial,
    coeff_add, coeff_X_pow, if_neg i.isLt.ne, zero_add,
    finsetSum_coeff, coeff_C_mul_X_pow]
  simp [Fin.val_inj]


theorem monic_eq_leading_add_fin {d : ℕ} (P : Polynomial ℂ)
    (hmonic : P.Monic) (hdegree : P.natDegree = d) :
    P = X ^ d + ∑ i : Fin d, C (P.coeff i.val) * X ^ i.val := by
  have htop : P.coeff d = 1 := by simpa only [hdegree] using hmonic.coeff_natDegree
  calc
    P = ∑ k ∈ range (d + 1), C (P.coeff k) * X ^ k := by
      simpa only [hdegree] using P.as_sum_range_C_mul_X_pow
    _ = (∑ k ∈ range d, C (P.coeff k) * X ^ k) + C (P.coeff d) * X ^ d :=
      sum_range_succ _ _
    _ = X ^ d + ∑ i : Fin d, C (P.coeff i.val) * X ^ i.val := by
      rw [htop, C_1, one_mul,
        Fin.sum_univ_eq_sum_range (fun k => C (P.coeff k) * X ^ k) d]
      exact add_comm _ _


theorem parameterPolynomial_taylor_coeff {d : ℕ} (a : Fin d → ℂ → ℂ)
    (t c : ℂ) (k : ℕ) :
    (taylor c (parameterPolynomial d a t)).coeff k =
      c ^ (d - k) * (d.choose k : ℂ) +
        ∑ i : Fin d, a i t * (c ^ (i.val - k) * (i.val.choose k : ℂ)) := by
  simp only [parameterPolynomial, distinguishedPolynomial,
    map_add, map_sum, taylor_mul, taylor_C, taylor_X_pow,
    coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow]


theorem polynomialFamily_translation {d : ℕ} (a : Fin d → ℂ → ℂ) (c : ℂ → ℂ) :
    let b : Fin d → ℂ → ℂ := fun i t =>
      (taylor (c t) (parameterPolynomial d a t)).coeff i.val
    ∀ t y : ℂ, polynomialFamily d a (t, y + c t) = polynomialFamily d b (t, y) := by
  intro b t y
  have hmonic : (taylor (c t) (parameterPolynomial d a t)).Monic := by
    change (taylor (c t) (parameterPolynomial d a t)).leadingCoeff = 1
    rw [leadingCoeff_taylor]
    exact parameterPolynomial_monic a t
  have hdegree : (taylor (c t) (parameterPolynomial d a t)).natDegree = d := by
    rw [natDegree_taylor, parameterPolynomial_natDegree]
  have heq := congrArg (fun P : Polynomial ℂ => P.eval y)
    (monic_eq_leading_add_fin _ hmonic hdegree)
  simpa only [taylor_apply, eval_comp, eval_add, eval_X, eval_C,
    parameterPolynomial_eval, polynomialFamily, eval_pow, eval_finsetSum,
    eval_mul, b] using heq

theorem analytic_polynomial_centering {n : ℕ} (a : Fin (n + 1) → ℂ → ℂ)
    (ha : ∀ i, AnalyticAt ℂ (a i) 0) (ha0 : ∀ i, a i 0 = 0) :
    ∃ (c : ℂ → ℂ) (b : Fin (n + 1) → ℂ → ℂ), AnalyticAt ℂ c 0 ∧ c 0 = 0 ∧
      (∀ i, AnalyticAt ℂ (b i) 0) ∧ (∀ i, b i 0 = 0) ∧
      b (Fin.last n) = (fun _ => 0) ∧
      ∀ t y : ℂ, polynomialFamily (n + 1) a (t, y + c t) =
        polynomialFamily (n + 1) b (t, y) := by
  let c : ℂ → ℂ := fun t => -a (Fin.last n) t * ((n + 1 : ℕ) : ℂ)⁻¹
  let b : Fin (n + 1) → ℂ → ℂ := fun i t =>
    (taylor (c t) (parameterPolynomial (n + 1) a t)).coeff i.val
  have hc : AnalyticAt ℂ c 0 :=
    (ha (Fin.last n)).fun_neg.fun_mul analyticAt_const
  have hc0 : c 0 = 0 := by simp only [c, ha0, neg_zero, zero_mul]
  have hb (i : Fin (n + 1)) : AnalyticAt ℂ (b i) 0 := by
    have hform : b i = fun t => c t ^ (n + 1 - i.val) * ((n + 1).choose i.val : ℂ) +
        ∑ j : Fin (n + 1), a j t * (c t ^ (j.val - i.val) * (j.val.choose i.val : ℂ)) := by
      funext t
      exact parameterPolynomial_taylor_coeff a t (c t) i.val
    rw [hform]
    apply ((hc.fun_pow _).fun_mul analyticAt_const).fun_add
    apply Finset.analyticAt_fun_sum
    intro j hj
    exact (ha j).fun_mul ((hc.fun_pow _).fun_mul analyticAt_const)
  have hb0 (i : Fin (n + 1)) : b i 0 = 0 := by
    have hp0 : parameterPolynomial (n + 1) a 0 = X ^ (n + 1) := by
      simp [parameterPolynomial, distinguishedPolynomial, ha0]
    change (taylor (c 0) (parameterPolynomial (n + 1) a 0)).coeff i.val = 0
    rw [hc0, hp0, taylor_zero, coeff_X_pow]
    simp only [if_neg i.isLt.ne]
  have hcenter : b (Fin.last n) = fun _ => 0 := by
    funext t
    have hsum : (∑ i : Fin (n + 1), a i t * (c t ^ (i.val - n) * (i.val.choose n : ℂ))) =
        a (Fin.last n) t := by
      rw [sum_eq_single (Fin.last n)]
      · simp
      · intro i hi hne
        have hil : i.val < n := by
          have hiv : i.val ≠ n := by
            intro h
            apply hne
            exact Fin.ext (by simpa only [Fin.val_last] using h)
          omega
        rw [Nat.choose_eq_zero_of_lt hil]
        simp
      · intro h
        exact (h (mem_univ _)).elim
    change (taylor (c t) (parameterPolynomial (n + 1) a t)).coeff (Fin.last n).val = 0
    rw [parameterPolynomial_taylor_coeff, Fin.val_last, hsum]
    simp only [Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]
    dsimp only [c]
    have hd : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
    ring
  exact ⟨c, b, hc, hc0, hb, hb0, hcenter, polynomialFamily_translation a c⟩

theorem parameterPolynomial_nextCoeff {n : ℕ} (a : Fin (n + 1) → ℂ → ℂ) (t : ℂ) :
    (parameterPolynomial (n + 1) a t).nextCoeff = a (Fin.last n) t := by
  rw [nextCoeff_of_natDegree_pos (by rw [parameterPolynomial_natDegree]; omega),
    parameterPolynomial_natDegree, Nat.add_sub_cancel_right]
  exact parameterPolynomial_coeff a t (Fin.last n)

theorem centered_analytic_polynomial_degree_reduction {n : ℕ}
    (a : Fin (n + 1) → ℂ → ℂ) (ha : ∀ i, AnalyticAt ℂ (a i) 0)
    (hcenter : a (Fin.last n) 0 = 0) (hnonzero : ∃ i, a i 0 ≠ 0)
    (r : ℂ) (hroot : (parameterPolynomial (n + 1) a 0).IsRoot r) :
    ∃ (m : ℕ) (b : Fin m → ℂ → ℂ) (u : ℂ × ℂ → ℂ), 0 < m ∧ m < n + 1 ∧
      (∀ i, AnalyticAt ℂ (b i) 0) ∧ (∀ i, b i 0 = 0) ∧
      AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ x in nhds (0 : ℂ × ℂ),
        polynomialFamily (n + 1) a (x.1, r + x.2) = u x * polynomialFamily m b x := by
  let P := parameterPolynomial (n + 1) a 0
  have hPcenter : P.nextCoeff = 0 := by
    rw [parameterPolynomial_nextCoeff, hcenter]
  have hPnontrivial : P ≠ X ^ P.natDegree := by
    intro heq
    obtain ⟨i, hi⟩ := hnonzero
    apply hi
    have hc := congrArg (fun Q : Polynomial ℂ => Q.coeff i.val) heq
    rw [parameterPolynomial_natDegree, parameterPolynomial_coeff, coeff_X_pow,
      if_neg i.isLt.ne] at hc
    exact hc
  have hmult := centered_polynomial_root_multiplicity_lt P
    (parameterPolynomial_monic a 0) hPcenter hPnontrivial r hroot
  obtain ⟨b, u, hm, hb, hb0, hu, hu0, heq⟩ :=
    analytic_polynomial_preparation_at_root a ha r hroot
  refine ⟨P.rootMultiplicity r, b, u, hm, ?_, hb, hb0, hu, hu0, heq⟩
  simpa only [P, parameterPolynomial_natDegree] using hmult.2

theorem analytic_ramified_polynomial_root (d : ℕ) (a : Fin d → ℂ → ℂ)
    (ha : ∀ i, AnalyticAt ℂ (a i) 0) (ha0 : ∀ i, a i 0 = 0)
    (hpos : 0 < d) :
    ∃ (q : ℕ) (g : ℂ → ℂ), 0 < q ∧ AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ s in nhds (0 : ℂ), polynomialFamily d a (s ^ q, g s) = 0 := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => omega
    | succ n =>
      obtain ⟨c, b, hc, hc0, hb, hb0, hcenter, htranslate⟩ :=
        analytic_polynomial_centering a ha ha0
      by_cases hzero : ∀ i, ∀ᶠ t in nhds (0 : ℂ), b i t = 0
      · refine ⟨1, c, by omega, hc, hc0, ?_⟩
        filter_upwards [eventually_all.mpr hzero] with s hs
        have hB : polynomialFamily (n + 1) b (s, 0) = 0 := by
          simp [polynomialFamily, hs]
        simpa only [pow_one, zero_add] using (htranslate s 0).trans hB
      have hnonzero : ∃ i, ¬ ∀ᶠ t in nhds (0 : ℂ), b i t = 0 := not_forall.mp hzero
      obtain ⟨p, q, beta, hp, hq, hbeta, hbeta0, hpreserve, hcoeff⟩ :=
        analytic_newton_coefficient_scaling b hb hb0 hnonzero
      obtain ⟨r, hroot⟩ := IsAlgClosed.exists_root (parameterPolynomial (n+1) beta 0)
        (by rw [degree_eq_natDegree (parameterPolynomial_monic beta 0).ne_zero, parameterPolynomial_natDegree]; exact_mod_cast Nat.succ_ne_zero n)
      have hbetacenter : beta (Fin.last n) 0 = 0 := by
        have hbzero : ∀ᶠ t in nhds (0 : ℂ), b (Fin.last n) t = 0 := by simp [hcenter]
        simp only [hpreserve (Fin.last n) hbzero]
      obtain ⟨m, A, U, hm, hmd, hA, hA0, hU, hU0, hprepare⟩ :=
        centered_analytic_polynomial_degree_reduction beta hbeta hbetacenter hbeta0 r hroot
      obtain ⟨k, g, hk, hg, hg0, hgroot⟩ := ih m hmd A hA hA0 hm
      have hQ : 0 < k * q := Nat.mul_pos hk hq
      have hP : 0 < k * p := Nat.mul_pos hk hp
      have hpower : AnalyticAt ℂ (fun s : ℂ => s ^ (k * q)) 0 := analyticAt_id.fun_pow _
      have hcat : AnalyticAt ℂ c ((0 : ℂ) ^ (k * q)) := by simpa [hQ.ne'] using hc
      have hccomp : AnalyticAt ℂ (fun s : ℂ => c (s ^ (k * q))) 0 :=
        hcat.comp (f := fun s : ℂ => s ^ (k * q)) (x := 0) hpower
      let gamma : ℂ → ℂ := fun s => s ^ (k * p) * (r + g s) + c (s ^ (k * q))
      have hgamma : AnalyticAt ℂ gamma 0 :=
        ((analyticAt_id.fun_pow _).fun_mul (analyticAt_const.fun_add hg)).fun_add hccomp
      have hgamma0 : gamma 0 = 0 := by simp [gamma, hP.ne', hQ.ne', hc0]
      refine ⟨k * q, gamma, hQ, hgamma, hgamma0, ?_⟩
      have hpowerK : Tendsto (fun s : ℂ => s ^ k) (nhds 0) (nhds 0) := by
        simpa [hk.ne'] using
          ((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).fun_pow k).continuousAt.tendsto
      have hpath : Tendsto (fun s : ℂ => (s ^ k, g s)) (nhds 0)
          (nhds (0 : ℂ × ℂ)) := by
        simpa only [hg0, Prod.mk_zero_zero] using hpowerK.prodMk_nhds hg.continuousAt.tendsto
      filter_upwards [hgroot, hpath.eventually hprepare,
        hpowerK.eventually (newton_polynomial_factorization b beta hcoeff)] with s hsroot hsP hsN
      have hnormalized : polynomialFamily (n + 1) beta (s ^ k, r + g s) = 0 := by
        rw [hsP, hsroot, mul_zero]
      have hscaled : polynomialFamily (n + 1) b
          (s ^ (k * q), s ^ (k * p) * (r + g s)) = 0 := by
        change ∀ y : ℂ, polynomialFamily (n + 1) b ((s ^ k) ^ q, (s ^ k) ^ p * y) =
          (s ^ k) ^ (p * (n + 1)) * polynomialFamily (n + 1) beta (s ^ k, y) at hsN
        have h := hsN (r + g s)
        rw [hnormalized, mul_zero] at h
        simpa only [← pow_mul] using h
      change polynomialFamily (n + 1) a
        (s ^ (k * q), s ^ (k * p) * (r + g s) + c (s ^ (k * q))) = 0
      rw [htranslate]
      exact hscaled

theorem parameterPolynomial_coeff_analyticAt {d : ℕ} (a : Fin d → ℂ → ℂ)
    (ha : ∀ i, AnalyticAt ℂ (a i) 0) (j : ℕ) :
    AnalyticAt ℂ (fun t => (parameterPolynomial d a t).coeff j) 0 := by
  by_cases hj : j < d
  · have heq : (fun t => (parameterPolynomial d a t).coeff j) = a ⟨j, hj⟩ := by
      funext t
      exact parameterPolynomial_coeff a t ⟨j, hj⟩
    rw [heq]
    exact ha ⟨j, hj⟩
  by_cases hjeq : j = d
  · subst j
    have heq : (fun t => (parameterPolynomial d a t).coeff d) = fun _ => 1 := by
      funext t
      simpa only [parameterPolynomial_natDegree] using (parameterPolynomial_monic a t).coeff_natDegree
    rw [heq]
    exact analyticAt_const
  · have heq : (fun t => (parameterPolynomial d a t).coeff j) = fun _ => 0 := by
      funext t
      apply coeff_eq_zero_of_natDegree_lt
      rw [parameterPolynomial_natDegree]
      omega
    rw [heq]
    exact analyticAt_const


theorem parameterPolynomial_origin {d : ℕ} (a : Fin d → ℂ → ℂ)
    (ha0 : ∀ i, a i 0 = 0) : parameterPolynomial d a 0 = X ^ d := by
  simp [parameterPolynomial, distinguishedPolynomial, ha0]

theorem analytic_polynomial_division_by_root {n q : ℕ}
    (a : Fin (n + 1) → ℂ → ℂ) (ha : ∀ i, AnalyticAt ℂ (a i) 0)
    (ha0 : ∀ i, a i 0 = 0) (hq : 0 < q) (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (hroot : ∀ᶠ t in nhds (0 : ℂ), polynomialFamily (n + 1) a (t ^ q, g t) = 0) :
    ∃ b : Fin n → ℂ → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧ (∀ i, b i 0 = 0) ∧
      ∀ᶠ t in nhds (0 : ℂ), ∀ y : ℂ,
        polynomialFamily (n + 1) a (t ^ q, y) = (y - g t) * polynomialFamily n b (t, y) := by
  let A : Fin (n + 1) → ℂ → ℂ := fun i t => a i (t ^ q)
  have hpower : AnalyticAt ℂ (fun t : ℂ => t ^ q) 0 := analyticAt_id.fun_pow q
  have hA (i : Fin (n + 1)) : AnalyticAt ℂ (A i) 0 :=
    (by simpa [hq.ne'] using ha i : AnalyticAt ℂ (a i) ((0 : ℂ) ^ q)).comp
      (f := fun t : ℂ => t ^ q) (x := 0) hpower
  have hA0 (i : Fin (n + 1)) : A i 0 = 0 := by simp only [A, zero_pow hq.ne', ha0]
  let Q : ℂ → Polynomial ℂ := fun t => parameterPolynomial (n + 1) A t /ₘ (X - C (g t))
  let b : Fin n → ℂ → ℂ := fun i t => (Q t).coeff i.val
  have hb (i : Fin n) : AnalyticAt ℂ (b i) 0 := by
    have hform : b i = fun t => ∑ j ∈ Icc (i.val + 1) (n + 1),
        g t ^ (j - (i.val + 1)) * (parameterPolynomial (n + 1) A t).coeff j := by
      funext t
      simpa only [parameterPolynomial_natDegree] using
        coeff_divByMonic_X_sub_C (parameterPolynomial (n + 1) A t) (g t) i.val
    rw [hform]
    apply Finset.analyticAt_fun_sum
    intro j hj
    exact (hg.fun_pow _).fun_mul (parameterPolynomial_coeff_analyticAt A hA j)
  have hb0 (i : Fin n) : b i 0 = 0 := by
    change (parameterPolynomial (n + 1) A 0 /ₘ (X - C (g 0))).coeff i.val = 0
    rw [hg0, C_0, sub_zero, parameterPolynomial_origin A hA0, pow_succ',
      mul_divByMonic_cancel_left _ monic_X, coeff_X_pow, if_neg i.isLt.ne]
  have hQdegree (t : ℂ) : (Q t).natDegree = n := by
    change (parameterPolynomial (n + 1) A t /ₘ (X - C (g t))).natDegree = n
    rw [natDegree_divByMonic _ (monic_X_sub_C _), parameterPolynomial_natDegree,
      natDegree_X_sub_C, Nat.add_sub_cancel_right]
  have hQmonic (t : ℂ) : (Q t).Monic := by
    have hpdegree : (parameterPolynomial (n + 1) A t).degree ≠ 0 := by
      rw [degree_eq_natDegree (parameterPolynomial_monic A t).ne_zero,
        parameterPolynomial_natDegree]
      exact_mod_cast Nat.succ_ne_zero n
    change (parameterPolynomial (n + 1) A t /ₘ (X - C (g t))).leadingCoeff = 1
    rw [leadingCoeff_divByMonic_X_sub_C _ hpdegree]
    exact parameterPolynomial_monic A t
  have hQeval (t y : ℂ) : (Q t).eval y = polynomialFamily n b (t, y) := by
    have heq := congrArg (fun P : Polynomial ℂ => P.eval y)
      (monic_eq_leading_add_fin (Q t) (hQmonic t) (hQdegree t))
    simpa only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
      polynomialFamily, b] using heq
  refine ⟨b, hb, hb0, ?_⟩
  filter_upwards [hroot] with t ht
  intro y
  have htroot : (parameterPolynomial (n + 1) A t).IsRoot (g t) := by
    simpa only [IsRoot, parameterPolynomial_eval, polynomialFamily, A] using ht
  have heq := congrArg (fun P : Polynomial ℂ => P.eval y)
    (mul_divByMonic_eq_iff_isRoot.mpr htroot)
  rw [eval_mul, eval_sub, eval_X, eval_C, hQeval, parameterPolynomial_eval] at heq
  simpa only [polynomialFamily, A] using heq.symm


end CriticalBranches
end

namespace CriticalBranches
open Filter Metric Set
open scoped Topology
open MathlibExt.Analysis.Complex.WeierstrassPreparationWanted

/-- Test a property on every parametrized germ. Division by one branch reduces
the degree for the remaining roots, including repeated roots. -/
lemma on_roots (n : ℕ) (a : Fin n → ℂ → ℂ) (ha : ∀ i, AnalyticAt ℂ (a i) 0)
    (ha0 : ∀ i, a i 0 = 0) (P : ℂ × ℂ → Prop)
    (test : ∀ γ : ℂ → ℂ × ℂ, AnalyticAt ℂ γ 0 → γ 0 = 0 →
      ∀ᶠ t in 𝓝 0, P (γ t)) :
    ∀ᶠ x in 𝓝 (0 : ℂ), ∀ y : ℂ, polynomialFamily n a (x, y) = 0 → P (x, y) := by
  induction n generalizing P with
  | zero => simp [polynomialFamily]
  | succ n ih =>
    obtain ⟨q, g, hq, hg, hg0, hgroot⟩ :=
      analytic_ramified_polynomial_root (n + 1) a ha ha0 (Nat.succ_pos _)
    obtain ⟨b, hb, hb0, hdiv⟩ := analytic_polynomial_division_by_root a ha ha0 hq g hg hg0 hgroot
    have hbranch := test (fun t => (t ^ q, g t))
      ((analyticAt_id.fun_pow q).prod hg) (by simp [hq.ne', hg0])
    have rest := ih b hb hb0 (fun p => P (p.1 ^ q, p.2)) (by
      intro γ hγ hγ0
      exact test (fun t => ((γ t).1 ^ q, (γ t).2))
        (((analyticAt_fst.comp hγ).fun_pow q).prod (analyticAt_snd.comp hγ))
        (by simp [hγ0, hq.ne']))
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (hdiv.and (hbranch.and rest))
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (pow_pos hr q)] with x hx
    obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x hq
    have ht : dist t 0 < r := by
      rw [mem_ball, dist_zero_right, norm_pow] at hx
      exact (dist_zero_right t).trans_lt ((pow_lt_pow_iff_left₀ (norm_nonneg t) hr.le hq.ne').mp hx)
    obtain ⟨he, h1, h2⟩ := h ht
    intro y hy
    rw [he y, mul_eq_zero, sub_eq_zero] at hy
    exact hy.elim (fun e => e.symm ▸ h1) (h2 y)

/-- A property valid along analytic arcs holds locally on any plane zero
set cut out by an analytic equation regular in the second variable. -/
lemma on_zero_set (H : ℂ × ℂ → ℂ) (hH : AnalyticAt ℂ H 0)
    (hreg : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), H (0, t) = 0) (P : ℂ × ℂ → Prop)
    (test : ∀ γ : ℂ → ℂ × ℂ, AnalyticAt ℂ γ 0 → γ 0 = 0 →
      ∀ᶠ t in 𝓝 0, P (γ t)) :
    ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), H z = 0 → P z := by
  have hs : AnalyticAt ℂ (fun t => H (0, t)) 0 := hH.comp (f := fun t : ℂ => ((0 : ℂ), t)) (x := 0) (analyticAt_const.prod analyticAt_id)
  obtain ⟨d, g, hg, hg0, hfac⟩ := hs.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hreg
  obtain ⟨a,u,ha,ha0,hu,hu0,U,hU,h0,he⟩ :=
    weierstrass_preparation (d := d) hH hg hg0 (by simpa only [sub_zero, smul_eq_mul] using hfac)
  have hfst : Tendsto Prod.fst (𝓝 (0 : ℂ × ℂ)) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [hU.mem_nhds h0, hu.continuousAt.eventually_ne hu0,
    hfst.eventually (on_roots d a ha ha0 P test)] with z hz hn hc
  intro heq
  rw [he z hz] at heq
  exact hc z.2 ((mul_eq_zero.mp heq).resolve_left hn)

end CriticalBranches

namespace CriticalBranches
open Filter Metric Set
open scoped Topology
abbrev Plane := Fin 2 → ℂ

lemma const_of_zero {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hz : ∀ᶠ t in 𝓝 (0 : ℂ), deriv g t = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), g t = g 0 := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hg.eventually_analyticAt.and hz)
  filter_upwards [ball_mem_nhds _ hr] with t ht
  have b := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (f := g) (C := 0) (fun z hzo => (h hzo).1.differentiableAt)
    (fun z hzo => by rw [(h hzo).2, norm_zero]) (mem_ball_self hr) ht
  simpa [sub_eq_zero] using b

lemma curve_test {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), deriv g t = 0 → g t = g 0 := by
  rcases hg.deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact (const_of_zero hg h).mono fun _ e _ => e
  · filter_upwards [eventually_nhdsWithin_iff.mp h] with t ht hzero
    by_cases h0 : t = 0
    · rw [h0]
    · exact (ht h0 hzero).elim

lemma test_comp {f : Plane → ℂ} {x : Plane} (hf : AnalyticAt ℂ f x)
    (γ : ℂ → Plane) (hγ : AnalyticAt ℂ γ 0) (h0 : γ 0 = x) :
    ∀ᶠ t in 𝓝 0, fderiv ℂ f (γ t) = 0 → f (γ t) = f x := by
  have hlim : Tendsto γ (𝓝 0) (𝓝 x) := h0 ▸ hγ.continuousAt.tendsto
  filter_upwards [curve_test (hf.comp_of_eq hγ h0), hγ.eventually_analyticAt,
      hlim.eventually hf.eventually_analyticAt] with t ht htγ htf he
  have hder := (htf.differentiableAt.hasFDerivAt.comp_hasDerivAt t
    htγ.differentiableAt.hasDerivAt).deriv
  simpa only [Function.comp_apply, h0] using ht (by rw [hder, he]; rfl)

lemma plane_basis {v : Plane} (hv : v ≠ 0) :
    ∃ L : (ℂ × ℂ) →L[ℂ] Plane, Function.Surjective L ∧ ∀ t, L (0,t) = t • v := by
  let B (w : Plane) := (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight w +
    (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight v
  by_cases h : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun hh => hv (by ext i; fin_cases i <;> assumption)
    refine ⟨B ![1,0], ?_, fun t => by simp [B]⟩
    intro u
    refine ⟨(u 0, u 1 / v 1), ?_⟩
    ext i
    fin_cases i <;> simp [B,h,h1]
  · refine ⟨B ![0,1], ?_, fun t => by simp [B]⟩
    intro u
    refine ⟨(u 1 - u 0 / v 0 * v 1, u 0 / v 0), ?_⟩
    ext i
    fin_cases i <;> simp [B,h]

/-- A line joining the base point to a nearby point where the value changes
cannot have identically vanishing directional derivative at the base. -/
lemma direction {f : Plane → ℂ} {x : Plane} (hf : AnalyticAt ℂ f x)
    (hn : ¬ ∀ᶠ y in 𝓝 x, f y = f x) :
    ∃ v : Plane, v ≠ 0 ∧ ¬ ∀ᶠ t in 𝓝 (0 : ℂ), fderiv ℂ f (x + t • v) v = 0 := by
  obtain ⟨r, hr, ha⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  obtain ⟨y,hy,hyx⟩ : ∃ y, dist y x < r ∧ f y ≠ f x := by
    by_contra! h
    exact hn (Metric.eventually_nhds_iff.mpr ⟨r,hr,fun {y} => h y⟩)
  let v := y - x
  have hv : ‖v‖ < r := by rwa [dist_eq_norm] at hy
  refine ⟨v, sub_ne_zero.mpr (fun h => hyx (congrArg f h)), ?_⟩
  intro hz
  let L : ℂ → Plane := fun t => x + t • v
  have hl (t : ℂ) : AnalyticAt ℂ L t :=
    analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)
  have he (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) 1) : AnalyticAt ℂ f (L t) := by
    apply ha
    rw [mem_closedBall, dist_zero_right] at ht
    simp only [L, dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht) hv
  have hg : AnalyticOnNhd ℂ (f ∘ L) (closedBall (0 : ℂ) 1) :=
    fun t ht => (he t ht).comp (hl t)
  have hc : ∀ᶠ t in 𝓝 (0 : ℂ), deriv (f ∘ L) t = 0 := by
    filter_upwards [closedBall_mem_nhds (0 : ℂ) zero_lt_one, hz] with t ht heq
    have hd : HasDerivAt L v t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add x)
    exact ((he t ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t hd).deriv.trans heq
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have eq := hg.eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => (f ∘ L) 0) (fun _ _ => analyticAt_const)
    (convex_closedBall (0 : ℂ) 1).isPreconnected h0 (const_of_zero (hg _ h0) hc)
  apply hyx
  simpa [L,v] using eq (show (1 : ℂ) ∈ closedBall (0 : ℂ) 1 by simp)

theorem critical_local {f : Plane → ℂ} {x : Plane} (hf : AnalyticAt ℂ f x) :
    ∀ᶠ y in 𝓝 x, fderiv ℂ f y = 0 → f y = f x := by
  by_cases hc : ∀ᶠ y in 𝓝 x, f y = f x
  · exact hc.mono fun _ h _ => h
  obtain ⟨v,hv,hreg⟩ := direction hf hc
  obtain ⟨L,hsur,hL⟩ := plane_basis hv
  let A : ℂ × ℂ → Plane := fun z => x + L z
  have hA : AnalyticAt ℂ A 0 := analyticAt_const.fun_add (L.analyticAt 0)
  have hA0 : A 0 = x := by simp [A]
  let H := fun z => fderiv ℂ f (A z) v
  have hH : AnalyticAt ℂ H 0 :=
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (hf.fderiv.comp_of_eq hA hA0)
  have hr : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), H (0,t) = 0 := by simpa only [H,A,hL] using hreg
  have h := on_zero_set H hH hr (fun z => fderiv ℂ f (A z) = 0 → f (A z) = f x)
    (fun γ hγ h0 => test_comp hf (A ∘ γ) (hA.comp_of_eq hγ h0) (by simp [h0,hA0]))
  have ho : IsOpenMap A := (isOpenMap_add_left x).comp (L.isOpenMap hsur)
  have hmem := ho.image_mem_nhds (show {z | H z = 0 → fderiv ℂ f (A z) = 0 →
    f (A z) = f x} ∈ 𝓝 0 from h)
  rw [hA0] at hmem
  filter_upwards [hmem] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  intro e
  exact hz (by simp [H,e]) e

end CriticalBranches

open OMA.S_mo_373510
open scoped ContDiff Manifold Topology
open Filter Set

namespace CriticalBranches

abbrev Line := ComplexCoordinates 1

lemma line_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : E →L[ℂ] Line) (h : ¬ Function.Surjective D) : D = 0 := by
  have h0 (v : E) : D v 0 = 0 := by
    by_contra hv
    apply h
    intro w
    refine ⟨(w 0 / D v 0) • v, ?_⟩
    ext i
    fin_cases i
    simp [hv]
  ext v i
  fin_cases i
  exact h0 v

variable {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier}

set_option maxHeartbeats 1000000 in
lemma chart_zero (hf : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Line) ω f) (x y : X.carrier)
    (hy : y ∈ (chartAt Plane x).source)
    (hy' : f y ∈ (chartAt Line (f x)).source)
    (hc : ¬ Function.Surjective (mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Line) f y)) :
    fderiv ℂ (chartAt Line (f x) ∘ f ∘ (chartAt Plane x).symm) (chartAt Plane x y) = 0 := by
  let a := chartAt Plane x
  let b := chartAt Line (f x)
  have ha : MDifferentiableAt 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) a.symm (a y) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) (a.map_source hy)
  have hfy : MDifferentiableAt 𝓘(ℂ, Plane) 𝓘(ℂ, Line) f (a.symm (a y)) := by
    rw [a.left_inv hy]
    exact (hf y).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt 𝓘(ℂ, Line) 𝓘(ℂ, Line) b ((f ∘ a.symm) (a y)) := by
    rw [Function.comp_apply, a.left_inv hy]
    exact mdifferentiableAt_atlas (chart_mem_atlas _ _) hy'
  have hzero : mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Line) f y = 0 :=
    line_zero (E := Plane) (mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Line) f y) hc
  have hz : mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Line) (f ∘ a.symm) (a y) = 0 := by
    rw [mfderiv_comp (a y) hfy ha]
    have h0 : mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Line) f (a.symm (a y)) = 0 := by
      rw [a.left_inv hy]; exact hzero
    rw [h0, ContinuousLinearMap.zero_comp]
  rw [← mfderiv_eq_fderiv, mfderiv_comp (a y) hb (hfy.comp (a y) ha), hz,
    ContinuousLinearMap.comp_zero]
  rfl

set_option maxHeartbeats 1000000 in
lemma locally_one_value (hf : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Line) ω f) (x : X.carrier) :
    ∀ᶠ y in 𝓝 x, ¬ Function.Surjective (mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Line) f y) → f y = f x := by
  let a := chartAt Plane x
  let b := chartAt Line (f x)
  let g := b ∘ f ∘ a.symm
  let pr : Line →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have hg : ContDiffAt ℂ ω g (a x) := by
    simpa [g, a, b, contDiffWithinAt_univ, extChartAt] using (contMDiffAt_iff.mp (hf x)).2
  have h := critical_local ((pr.analyticAt (g (a x))).comp hg.analyticAt)
  have hx := mem_chart_source Plane x
  have hx' := mem_chart_source Line (f x)
  filter_upwards [a.open_source.mem_nhds hx, hf.continuous.continuousAt
    (b.open_source.mem_nhds hx'), (a.continuousAt hx).eventually h,
    (a.continuousAt hx).eventually hg.analyticAt.eventually_analyticAt] with y hy hy' he hgy
  intro hc
  have hd := chart_zero hf x y hy hy' hc
  have hz : fderiv ℂ (pr ∘ g) (a y) = 0 := by
    rw [fderiv_comp _ pr.differentiableAt hgy.differentiableAt,
      show fderiv ℂ g (a y) = 0 from hd, ContinuousLinearMap.comp_zero]
  have eq : pr (b (f y)) = pr (b (f x)) := by
    simpa only [Function.comp_apply, g, a.left_inv hy, a.left_inv hx] using he hz
  apply b.injOn hy' hx'
  ext i
  fin_cases i
  exact eq

end CriticalBranches

theorem OMA.solution : OMA.R_mo_373510_R1_H2_R1_H2_R1.H2 := by
  intro X C f _ _ hf _
  let U := fun x : X.carrier =>
    {y | ¬ Function.Surjective (mfderiv 𝓘(ℂ, ComplexCoordinates 2)
      𝓘(ℂ, ComplexCoordinates 1) f y) → f y = f x}
  obtain ⟨s, _, hs⟩ := (isCompact_univ (X := X.carrier)).elim_nhds_subcover U
    (fun x _ => CriticalBranches.locally_one_value hf x)
  refine (s.finite_toSet.image f).subset ?_
  rintro _ ⟨y,rfl,hy⟩
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
  exact ⟨x,hx,(hxy hy).symm⟩
