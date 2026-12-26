import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace BigOperators Function

private def graphPt {d : ℕ} (φ : Space d → ℝ) (u : Space d) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))

private noncomputable def extOp {d : ℕ} (φ : Space d → ℝ) (U : Set (Space d))
    (g : Space d → ℂ) (x : Space (d + 1)) : ℂ :=
  ∫ u in U, (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u

private lemma continuousOn_graphPt {d : ℕ} {φ : Space d → ℝ} {s : Set (Space d)}
    (hφ : ContinuousOn φ s) : ContinuousOn (graphPt φ) s := by
  unfold graphPt
  have hpi : ContinuousOn (fun u : Space d =>
      (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp u) (φ u) : Fin (d + 1) → ℝ)) s := by
    refine continuousOn_pi.mpr fun i => Fin.lastCases ?_ ?_ i
    · simpa only [Fin.snoc_last] using hφ
    · intro j
      simpa only [Fin.snoc_castSucc] using
        (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).continuousOn
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).continuousOn.comp hpi
    (fun _ _ => Set.mem_univ _)

private lemma integrableOn_extIntegrand {d : ℕ} {φ : Space d → ℝ}
    (hφ : ContinuousOn φ (Metric.ball (0 : Space d) 1))
    {U : Set (Space d)} (hU_meas : MeasurableSet U) (hU_sub : U ⊆ Metric.ball (0 : Space d) (1 / 2))
    {g : Space d → ℂ} (hg_meas : Measurable g)
    (hg_le : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) (x : Space (d + 1)) :
    IntegrableOn (fun u : Space d => (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u) U volume := by
  have hsub1 : U ⊆ Metric.ball (0 : Space d) 1 := hU_sub.trans (Metric.ball_subset_ball (by norm_num))
  have hgr_cont : ContinuousOn (graphPt φ) U := (continuousOn_graphPt hφ).mono hsub1
  have hchar_cont : ContinuousOn (fun u : Space d => (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ)) U :=
    (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      ((continuous_const.inner continuous_id).neg))).continuousOn.comp hgr_cont (fun _ _ => Set.mem_univ _)
  have hmeas : AEStronglyMeasurable
      (fun u : Space d => (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u) (volume.restrict U) :=
    (hchar_cont.aestronglyMeasurable hU_meas).mul hg_meas.aestronglyMeasurable
  have hfin : volume U < ⊤ := (measure_mono hU_sub).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hfin]⟩
  refine Integrable.of_bound hmeas 1 ?_
  filter_upwards [ae_restrict_mem hU_meas] with u hu
  rw [norm_mul, Circle.norm_coe, one_mul]
  exact hg_le u (hU_sub hu)

private lemma fderiv_distance {d : ℕ} {E : Space d → ℝ}
    (hE : ContDiffOn ℝ ∞ E (ball 0 1))
    (h₂ : ∀ u ∈ ball (0 : Space d) 1, ‖iteratedFDeriv ℝ 2 E u‖ ≤ (1 : ℝ) / 100)
    {u v : Space d} (hu : u ∈ ball 0 1) (hv : v ∈ ball 0 1) :
    ‖fderiv ℝ E u - fderiv ℝ E v‖ ≤ (1 : ℝ) / 100 * ‖u - v‖ := by
  have hcd : ContDiffOn ℝ 1 (fderiv ℝ E) (ball 0 1) :=
    (contDiffOn_infty.mp hE 2).fderiv_of_isOpen isOpen_ball (by norm_num)
  refine (convex_ball (0 : Space d) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hcd.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hx))
    (fun x hx => ?_) hv hu
  have hb := h₂ x hx
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at hb
  exact hb

private lemma phase_derivative_separation {d : ℕ} {E : Space d → ℝ}
    (hE : ContDiffOn ℝ ∞ E (ball 0 1))
    (h₂ : ∀ u ∈ ball (0 : Space d) 1, ‖iteratedFDeriv ℝ 2 E u‖ ≤ (1 : ℝ) / 100)
    {u v : Space d} (hu : u ∈ ball 0 1) (hv : v ∈ ball 0 1) :
    (99 / 100 : ℝ) * ‖u - v‖ ≤
      ‖fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖z‖ ^ 2 + E z) u -
        fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖z‖ ^ 2 + E z) v‖ := by
  have hdiff (z : Space d) (hz : z ∈ ball 0 1) : DifferentiableAt ℝ E z :=
    ((contDiffOn_infty.mp hE 1).differentiableOn (by norm_num)).differentiableAt
      (isOpen_ball.mem_nhds hz)
  have hq (z : Space d) : HasFDerivAt (fun w : Space d => (1 / 2 : ℝ) * ‖w‖ ^ 2)
      (innerSL ℝ z) z := by
    have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (1 / 2 : ℝ)
    rw [two_smul, smul_add, ← add_smul] at h
    norm_num at h
    exact h
  have hφ (z : Space d) (hz : z ∈ ball 0 1) :
      fderiv ℝ (fun w : Space d => (1 / 2 : ℝ) * ‖w‖ ^ 2 + E w) z =
        innerSL ℝ z + fderiv ℝ E z :=
    ((hq z).add (hdiff z hz).hasFDerivAt).fderiv
  rw [hφ u hu, hφ v hv]
  have hsplit :
      innerSL ℝ u + fderiv ℝ E u - (innerSL ℝ v + fderiv ℝ E v) =
        (innerSL ℝ u - innerSL ℝ v) + (fderiv ℝ E u - fderiv ℝ E v) := by abel
  rw [hsplit, ← map_sub]
  have he := fderiv_distance hE h₂ hu hv
  have ht := norm_sub_norm_le (innerSL ℝ (u - v))
    (-(fderiv ℝ E u - fderiv ℝ E v))
  rw [norm_neg, sub_neg_eq_add, innerSL_apply_norm] at ht
  linarith

private lemma extOp_partition {d k : ℕ} {A : Fin k → Set (Space d)}
    (hAm : ∀ i, MeasurableSet (A i)) (hAd : Pairwise (Disjoint on A))
    (hAc : (⋃ i, A i) = ball (0 : Space d) (1 / 2))
    {φ : Space d → ℝ} (hφ : ContinuousOn φ (ball (0 : Space d) 1))
    {U : Set (Space d)} (hUm : MeasurableSet U) (hUs : U ⊆ ball (0 : Space d) (1 / 2))
    {g : Space d → ℂ} (hgm : Measurable g)
    (hg : ∀ u ∈ ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1)
    (x : Space (d + 1)) :
    extOp φ U g x = ∑ i, extOp φ (U ∩ A i) g x := by
  have hU : (⋃ i, U ∩ A i) = U := by
    rw [← Set.inter_iUnion, hAc, Set.inter_eq_left.mpr hUs]
  unfold extOp
  conv_lhs => rw [← hU]
  exact integral_iUnion_fintype
    (fun i => hUm.inter (hAm i))
    (fun i j hij => (hAd hij).mono inter_subset_right inter_subset_right)
    (fun i => integrableOn_extIntegrand hφ (hUm.inter (hAm i))
      (inter_subset_left.trans hUs) hgm hg x)

private lemma nearby_exponent {r m δ : ℝ}
    (hr : 1 ≤ r) (hr2 : r < 2) (hm : 0 < m) (hδ : 0 < δ) :
    ∃ s : ℝ, r < s ∧ s < 2 ∧ m * (1 / r - 1 / s) ≤ δ := by
  let h : ℝ := min ((2 - r) / 2) (δ / m)
  have hh : 0 < h := lt_min (by linarith) (div_pos hδ hm)
  have hs : r < r + h := by linarith
  have hprod : 1 ≤ r * (r + h) :=
    one_le_mul_of_one_le_of_one_le hr (hr.trans hs.le)
  have hdiff : 1 / r - 1 / (r + h) = h / (r * (r + h)) := by
    have hrp : 0 < r := zero_lt_one.trans_le hr
    field_simp [hrp.ne', (hrp.trans hs).ne']
    ring
  have hsmall : h ≤ δ / m := min_le_right _ _
  have hroom : h ≤ (2 - r) / 2 := min_le_left _ _
  refine ⟨r + h, hs, by linarith, ?_⟩
  rw [hdiff]
  calc m * (h / (r * (r + h))) ≤ m * h := by
        gcongr
        exact div_le_self hh.le hprod
    _ ≤ δ := by
      rw [mul_comm]
      exact (le_div_iff₀ hm).mp hsmall

/-- Uniform strict-exponent estimate on separated small caps.
The derivative order and the cap radius are fixed before choosing the exponent.
Candy, Multi-scale bilinear restriction estimates for general phases
(arXiv:1707.08944), Theorem 1.8, gives the relevant elliptic estimate.
Use equal time and space exponents and derivative order 5*d. Enlarge each
nonempty cap to a convex ball inside the unit ball. Choose the input cap
radius small compared with the enlargement and the gradient separation.
The Hessian quadratic form lies between 99/100 and 101/100 times the
squared norm. The indicator data have L² norms bounded by the square root
of the volume of the frequency ball. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ν : ℝ, 0 < ν →
    ∃ N : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s : ℝ, ((d : ℝ) + 3) / ((d : ℝ) + 1) < s → s < 2 →
        ∃ C : ℝ, 0 < C ∧
          ∀ E : Space d → ℝ,
            ContDiffOn ℝ ∞ E (ball (0 : Space d) 1) →
            (∀ j ≤ N, ∀ u ∈ ball (0 : Space d) 1, ‖iteratedFDeriv ℝ j E u‖ ≤ (1 : ℝ) / 100) →
            ∀ U₁ U₂ : Set (Space d),
              MeasurableSet U₁ → U₁ ⊆ ball (0 : Space d) (1 / 2) →
              MeasurableSet U₂ → U₂ ⊆ ball (0 : Space d) (1 / 2) →
              (∃ c : Space d, U₁ ⊆ ball c ρ) →
              (∃ c : Space d, U₂ ⊆ ball c ρ) →
              (∀ u ∈ U₁, ∀ v ∈ U₂,
                ν ≤ ‖fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖z‖ ^ 2 + E z) u -
                  fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖z‖ ^ 2 + E z) v‖) →
              ∀ g₁ g₂ : Space d → ℂ, Measurable g₁ → Measurable g₂ →
                (∀ u ∈ ball (0 : Space d) (1 / 2), ‖g₁ u‖ ≤ 1) →
                (∀ u ∈ ball (0 : Space d) (1 / 2), ‖g₂ u‖ ≤ 1) →
                let φ : Space d → ℝ := fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u
                let f : Space (d + 1) → ℂ := fun x => extOp φ U₁ g₁ x * extOp φ U₂ g₂ x
                AEStronglyMeasurable f volume ∧
                  eLpNorm f (ENNReal.ofReal s) volume ≤ ENNReal.ofReal C

/-- The frequency ball has a finite measurable partition subordinate to balls of radius ρ. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ρ : ℝ, 0 < ρ →
    ∃ k : ℕ, ∃ A : Fin k → Set (Space d),
      (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧
      (⋃ i, A i) = ball (0 : Space d) (1 / 2) ∧
      ∀ i, ∃ c : Space d, A i ⊆ ball c ρ

/-- Hölder comparison on a ball, with the volume power written as a radius power. -/
def H3 : Prop :=
  ∀ m : ℕ, ∀ r s : ℝ, 0 < r → r ≤ s →
    ∃ A : ℝ, 0 < A ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ f : Space m → ℂ, AEStronglyMeasurable f volume →
        eLpNorm f (ENNReal.ofReal r) (volume.restrict (ball (0 : Space m) R)) ≤
          eLpNorm f (ENNReal.ofReal s) volume *
            ENNReal.ofReal (A * R ^ ((m : ℝ) * (1 / r - 1 / s)))

theorem main : H1 → H2 → H3 → OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  classical
  intro h1 h2 h3 d hd ν hν
  obtain ⟨N, ρ, hρ, hstrict⟩ := h1 d hd (ν / 2) (by positivity)
  obtain ⟨k, A, hAm, hAd, hAc, hAs⟩ := h2 d ρ hρ
  refine ⟨max N 2, ?_⟩
  intro δ hδ
  let r : ℝ := ((d : ℝ) + 3) / ((d : ℝ) + 1)
  have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hr : 1 ≤ r := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hr2 : r < 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨s, hrs, hs2, hδs⟩ := nearby_exponent hr hr2
    (by positivity : 0 < ((d + 1 : ℕ) : ℝ)) hδ
  obtain ⟨C, hC, hstrict⟩ := hstrict s hrs hs2
  obtain ⟨D, hD, hcompare⟩ := h3 (d + 1) r s hr_pos hrs.le
  let K : ℝ := ((k : ℝ) ^ 2 + 1) * C
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K * D, mul_pos hK hD, ?_⟩
  intro E hE hderiv R hR U₁ U₂ hUm₁ hUs₁ hUm₂ hUs₂ hsep g₁ g₂ hgm₁ hgm₂ hg₁ hg₂
  let φ : Space d → ℝ := fun u => (1 / 2 : ℝ) * ‖u‖ ^ 2 + E u
  have hφ : ContinuousOn φ (ball (0 : Space d) 1) :=
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn.add hE.continuousOn
  have hsep' : ∀ u ∈ U₁, ∀ v ∈ U₂, ν / 2 ≤ ‖fderiv ℝ φ u - fderiv ℝ φ v‖ := by
    intro u hu v hv
    have hdiff := phase_derivative_separation hE (hderiv 2 (le_max_right _ _))
      (ball_subset_ball (by norm_num) (hUs₁ hu)) (ball_subset_ball (by norm_num) (hUs₂ hv))
    dsimp [φ]
    linarith [hsep u hu v hv]
  let F : Space (d + 1) → ℂ := fun x => extOp φ U₁ g₁ x * extOp φ U₂ g₂ x
  let G : Fin k → Fin k → Space (d + 1) → ℂ := fun i j x =>
    extOp φ (U₁ ∩ A i) g₁ x * extOp φ (U₂ ∩ A j) g₂ x
  have hG : ∀ i j, AEStronglyMeasurable (G i j) volume ∧
      eLpNorm (G i j) (ENNReal.ofReal s) volume ≤ ENNReal.ofReal C := by
    intro i j
    obtain ⟨c₁, hc₁⟩ := hAs i
    obtain ⟨c₂, hc₂⟩ := hAs j
    exact hstrict E hE (fun j hj => hderiv j (hj.trans (le_max_left _ _))) _ _
      (hUm₁.inter (hAm i)) (inter_subset_left.trans hUs₁)
      (hUm₂.inter (hAm j)) (inter_subset_left.trans hUs₂)
      ⟨c₁, inter_subset_right.trans hc₁⟩ ⟨c₂, inter_subset_right.trans hc₂⟩
      (fun u hu v hv => hsep' u hu.1 v hv.1) g₁ g₂ hgm₁ hgm₂ hg₁ hg₂
  have hFG : F = ∑ i, ∑ j, G i j := by
    funext x
    simp only [Finset.sum_apply, F, G]
    rw [extOp_partition hAm hAd hAc hφ hUm₁ hUs₁ hgm₁ hg₁,
      extOp_partition hAm hAd hAc hφ hUm₂ hUs₂ hgm₂ hg₂,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have hsumMeas (i : Fin k) : AEStronglyMeasurable (∑ j, G i j) volume :=
    Finset.aestronglyMeasurable_sum _ fun j _ => (hG i j).1
  have hFm : AEStronglyMeasurable F volume := by
    rw [hFG]
    exact Finset.aestronglyMeasurable_sum _ fun i _ => hsumMeas i
  have hs1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hr.trans hrs.le)
  have hFn : eLpNorm F (ENNReal.ofReal s) volume ≤ ENNReal.ofReal K := by
    rw [hFG]
    calc
      _ ≤ ∑ i : Fin k, eLpNorm (∑ j, G i j) (ENNReal.ofReal s) volume :=
        eLpNorm_sum_le (fun i _ => hsumMeas i) hs1
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, eLpNorm (G i j) (ENNReal.ofReal s) volume :=
        Finset.sum_le_sum fun i _ => eLpNorm_sum_le (fun j _ => (hG i j).1) hs1
      _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ENNReal.ofReal C :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hG i j).2
      _ ≤ ENNReal.ofReal K := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
        exact ENNReal.ofReal_le_ofReal (by dsimp [K]; nlinarith)
  have hre : (((d : ℝ≥0∞) + 3) / ((d : ℝ≥0∞) + 1)) = ENNReal.ofReal r := by
    dsimp [r]
    rw [ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg d) (by norm_num),
      ENNReal.ofReal_add (Nat.cast_nonneg d) (by norm_num)]
    simp
  change eLpNorm F (((d : ℝ≥0∞) + 3) / ((d : ℝ≥0∞) + 1))
    (volume.restrict (ball (0 : Space (d + 1)) R)) ≤ ENNReal.ofReal ((K * D) * R ^ δ)
  rw [hre]
  refine (hcompare R hR F hFm).trans ?_
  calc
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (D * R ^ δ) := by
      refine mul_le_mul' hFn (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hδs) hD.le
    _ = _ := by
      rw [← ENNReal.ofReal_mul hK.le]
      congr 1
      ring

end OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
