import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H3

open OMA.S_mo_294500 MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform Topology

private noncomputable def e2 : Space 2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma e2_apply (w : Space 2) :
    e2 w = (WithLp.ofLp w 0, WithLp.ofLp w 1) := rfl

private lemma e2_symm_apply (p : ℝ × ℝ) :
    e2.symm p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

private lemma e2_measurePreserving : MeasurePreserving e2 volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))

private lemma continuousOn_indicator_measurable {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [Zero E] {s : Set ℝ} (hs : IsOpen s)
    {f : ℝ → E} (hf : ContinuousOn f s) :
    Measurable (Set.indicator s f) := by
  refine measurable_of_isOpen fun W hW => ?_
  have hpre : Set.indicator s f ⁻¹' W = (s ∩ f ⁻¹' W) ∪ (sᶜ ∩ {t : ℝ | (0 : E) ∈ W}) := by
    ext t
    by_cases ht : t ∈ s <;> simp [ht]
  rw [hpre]
  have h1 : IsOpen (s ∩ f ⁻¹' W) := hf.isOpen_inter_preimage hs hW
  have h2 : MeasurableSet (sᶜ ∩ {t : ℝ | (0 : E) ∈ W}) := by
    by_cases h0 : (0 : E) ∈ W
    · simp [h0, hs.measurableSet.compl]
    · simp [h0]
  exact h1.measurableSet.union h2

private lemma contDiffAt_deriv_infty {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ ∞ g t) :
    ContDiffAt ℝ ∞ (deriv g) t := by
  have heq : deriv g = (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ g := rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp t
    (hg.fderiv_right (m := ∞) (by simp))

private noncomputable def jacCLM (a b : ℝ) : Space 2 →L[ℝ] Space 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      match i with
      | ⟨0, _⟩ => EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2)
      | ⟨1, _⟩ => a • EuclideanSpace.proj (0 : Fin 2) + b • EuclideanSpace.proj (1 : Fin 2))

private lemma jacCLM_apply (a b : ℝ) (v : Space 2) :
    jacCLM a b v =
      WithLp.toLp 2 ![WithLp.ofLp v 0 + WithLp.ofLp v 1,
        a * WithLp.ofLp v 0 + b * WithLp.ofLp v 1] := by
  ext i
  fin_cases i
  · simp [jacCLM, EuclideanSpace.proj]
  · simp [jacCLM, EuclideanSpace.proj]

private lemma jacCLM_det (a b : ℝ) : (jacCLM a b).det = b - a := by
  let bas := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix bas, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix bas bas (jacCLM a b).toLinearMap 0 0 = 1 := by
    simp [LinearMap.toMatrix_apply, bas, jacCLM_apply]
  have h01 : LinearMap.toMatrix bas bas (jacCLM a b).toLinearMap 0 1 = 1 := by
    simp [LinearMap.toMatrix_apply, bas, jacCLM_apply]
  have h10 : LinearMap.toMatrix bas bas (jacCLM a b).toLinearMap 1 0 = a := by
    simp [LinearMap.toMatrix_apply, bas, jacCLM_apply]
  have h11 : LinearMap.toMatrix bas bas (jacCLM a b).toLinearMap 1 1 = b := by
    simp [LinearMap.toMatrix_apply, bas, jacCLM_apply]
  rw [h00, h01, h10, h11]
  ring

private lemma hasStrictFDerivAt_sumMap {ψ : ℝ → ℝ} {w : Space 2}
    (h0 : ContDiffAt ℝ ∞ ψ (WithLp.ofLp w 0))
    (h1 : ContDiffAt ℝ ∞ ψ (WithLp.ofLp w 1)) :
    HasStrictFDerivAt
      (fun u : Space 2 =>
        WithLp.toLp 2 ![WithLp.ofLp u 0 + WithLp.ofLp u 1,
          ψ (WithLp.ofLp u 0) + ψ (WithLp.ofLp u 1)])
      (jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))) w := by
  have hd0 : HasStrictDerivAt ψ (deriv ψ (WithLp.ofLp w 0)) (WithLp.ofLp w 0) :=
    h0.hasStrictDerivAt (by simp)
  have hd1 : HasStrictDerivAt ψ (deriv ψ (WithLp.ofLp w 1)) (WithLp.ofLp w 1) :=
    h1.hasStrictDerivAt (by simp)
  let p0 : Space 2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : Space 2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp0 : HasStrictFDerivAt (fun u : Space 2 => WithLp.ofLp u 0) p0 w :=
    p0.hasStrictFDerivAt
  have hp1 : HasStrictFDerivAt (fun u : Space 2 => WithLp.ofLp u 1) p1 w :=
    p1.hasStrictFDerivAt
  have hcomp0 : HasStrictFDerivAt (fun u : Space 2 => ψ (WithLp.ofLp u 0))
      (deriv ψ (WithLp.ofLp w 0) • p0) w :=
    hd0.comp_hasStrictFDerivAt w hp0
  have hcomp1 : HasStrictFDerivAt (fun u : Space 2 => ψ (WithLp.ofLp u 1))
      (deriv ψ (WithLp.ofLp w 1) • p1) w :=
    hd1.comp_hasStrictFDerivAt w hp1
  have hpi : HasStrictFDerivAt
      (fun u : Space 2 =>
        (![WithLp.ofLp u 0 + WithLp.ofLp u 1,
          ψ (WithLp.ofLp u 0) + ψ (WithLp.ofLp u 1)] : Fin 2 → ℝ))
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => p0 + p1
        | ⟨1, _⟩ => deriv ψ (WithLp.ofLp w 0) • p0 +
            deriv ψ (WithLp.ofLp w 1) • p1) w := by
    rw [hasStrictFDerivAt_pi]
    intro i
    fin_cases i
    · exact hp0.add hp1
    · exact hcomp0.add hcomp1
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasStrictFDerivAt.comp w hpi

private lemma injOn_sumMap {r c : ℝ} (hc : 0 < c)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiffOn ℝ ∞ ψ (Ioo (-(2 * r)) (2 * r)))
    (hmono : ∀ t ∈ Ioo (-(2 * r)) (2 * r), ∀ s ∈ Ioo (-(2 * r)) (2 * r),
      c * |t - s| ≤ |deriv ψ t - deriv ψ s|) :
    InjOn
      (fun u : Space 2 =>
        WithLp.toLp 2 ![WithLp.ofLp u 0 + WithLp.ofLp u 1,
          ψ (WithLp.ofLp u 0) + ψ (WithLp.ofLp u 1)])
      {w : Space 2 | WithLp.ofLp w 0 ∈ Ioo (-(r / 2)) (r / 2) ∧
        WithLp.ofLp w 1 ∈ Ioo (-(r / 2)) (r / 2) ∧
        WithLp.ofLp w 0 < WithLp.ofLp w 1} := by
  intro w₁ hw₁ w₂ hw₂ hEq
  have h0 : WithLp.ofLp w₁ 0 + WithLp.ofLp w₁ 1 = WithLp.ofLp w₂ 0 + WithLp.ofLp w₂ 1 := by
    simpa using congrArg (fun z : Space 2 => WithLp.ofLp z 0) hEq
  have h1 : ψ (WithLp.ofLp w₁ 0) + ψ (WithLp.ofLp w₁ 1) =
      ψ (WithLp.ofLp w₂ 0) + ψ (WithLp.ofLp w₂ 1) := by
    simpa using congrArg (fun z : Space 2 => WithLp.ofLp z 1) hEq
  have haux : ∀ (t₁ s₁ t₂ s₂ : ℝ),
      t₁ ∈ Ioo (-(r / 2)) (r / 2) → s₁ ∈ Ioo (-(r / 2)) (r / 2) → t₁ < s₁ →
      t₂ ∈ Ioo (-(r / 2)) (r / 2) → s₂ ∈ Ioo (-(r / 2)) (r / 2) → t₂ < s₂ →
      t₁ + s₁ = t₂ + s₂ → ψ t₁ + ψ s₁ = ψ t₂ + ψ s₂ → t₁ < t₂ → False := by
    intro t₁ s₁ t₂ s₂ ht₁ hs₁ hts₁ ht₂ hs₂ hts₂ hsum hψsum hlt
    let u : ℝ := t₁ + s₁
    let h : ℝ → ℝ := fun t => ψ t + ψ (u - t)
    have hrpos : 0 < r := by linarith [ht₁.1, ht₁.2]
    have hmem2 : ∀ t ∈ Icc t₁ t₂, t ∈ Ioo (-(2 * r)) (2 * r) ∧ u - t ∈ Ioo (-(2 * r)) (2 * r) := by
      intro t ht
      refine ⟨⟨by linarith [ht₁.1, ht.1], by linarith [ht₂.2, ht.2]⟩,
        ⟨by linarith [hs₂.1, ht.2, hsum], by linarith [hs₁.2, ht.1]⟩⟩
    have hh_deriv : ∀ t ∈ Icc t₁ t₂, HasDerivAt h (deriv ψ t - deriv ψ (u - t)) t := by
      intro t ht
      obtain ⟨hm1, hm2⟩ := hmem2 t ht
      have hd1 : HasDerivAt ψ (deriv ψ t) t :=
        ((hψ_cd.contDiffAt (isOpen_Ioo.mem_nhds hm1)).differentiableAt (by simp)).hasDerivAt
      have hd2 : HasDerivAt ψ (deriv ψ (u - t)) (u - t) :=
        ((hψ_cd.contDiffAt (isOpen_Ioo.mem_nhds hm2)).differentiableAt (by simp)).hasDerivAt
      have hsub : HasDerivAt (fun x : ℝ => u - x) (-1) t := by
        have h1 := (hasDerivAt_const t u).sub (hasDerivAt_id t)
        rw [zero_sub] at h1
        exact h1
      have hcomp : HasDerivAt (fun x : ℝ => ψ (u - x)) (-deriv ψ (u - t)) t := by
        have h1 := hd2.comp t hsub
        rw [mul_neg_one] at h1
        exact h1
      have hadd := hd1.add hcomp
      rw [← sub_eq_add_neg] at hadd
      exact hadd
    obtain ⟨z, hz, hslope⟩ := exists_deriv_eq_slope h hlt
      (fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hh_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
    have hhz : h t₂ = h t₁ := by
      dsimp [h, u]
      have hu1 : t₁ + s₁ - t₁ = s₁ := by ring
      have hu2 : t₁ + s₁ - t₂ = s₂ := by linarith
      rw [hu1, hu2]
      exact hψsum.symm
    have hdz0 : deriv h z = 0 := by
      rw [hslope, hhz, sub_self, zero_div]
    have hdz : deriv h z = deriv ψ z - deriv ψ (u - z) :=
      (hh_deriv z ⟨hz.1.le, hz.2.le⟩).deriv
    rw [hdz] at hdz0
    obtain ⟨hzm1, hzm2⟩ := hmem2 z ⟨hz.1.le, hz.2.le⟩
    have hbound := hmono z hzm1 (u - z) hzm2
    rw [hdz0, abs_zero] at hbound
    have hgap : 0 < (u - z) - z := by linarith [hz.2, hts₂, hsum]
    have habs : |z - (u - z)| = (u - z) - z := by
      rw [abs_sub_comm, abs_of_pos hgap]
    rw [habs] at hbound
    nlinarith
  have hfirst : WithLp.ofLp w₁ 0 = WithLp.ofLp w₂ 0 := by
    rcases lt_trichotomy (WithLp.ofLp w₁ 0) (WithLp.ofLp w₂ 0) with hlt | heq | hgt
    · exact False.elim (haux _ _ _ _ hw₁.1 hw₁.2.1 hw₁.2.2 hw₂.1 hw₂.2.1 hw₂.2.2 h0 h1 hlt)
    · exact heq
    · exact False.elim (haux _ _ _ _ hw₂.1 hw₂.2.1 hw₂.2.2 hw₁.1 hw₁.2.1 hw₁.2.2 h0.symm h1.symm hgt)
  have hsecond : WithLp.ofLp w₁ 1 = WithLp.ofLp w₂ 1 := by linarith
  ext i
  fin_cases i
  · exact hfirst
  · exact hsecond

private lemma volume_diag_zero (I : Set ℝ) :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 = p.2} = 0 := by
  have hsub : {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 = p.2} ⊆ {p : ℝ × ℝ | p.1 = p.2} :=
    fun _ hp => hp.2.2
  refine measure_mono_null hsub ?_
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    isClosed_eq continuous_fst continuous_snd |>.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    intro t
    have heq : Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {t} := by
      ext s; simp [eq_comm]
    rw [heq, Real.volume_singleton]
  simp only [hslice, lintegral_zero]

end OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H3

open OMA.S_mo_294500 OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H3 MeasureTheory Metric Set Filter in
open scoped ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform Topology in
theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H4_R1_H1_R1.H3 := by
  classical
  intro p' r c hp4 hp6 hr hc ψ hψ_cd hmono hHLS hHY
  let α : ℝ := p' / (p' - 2) - 1
  let a : ℝ := 2 / (2 - α)
  let r' : ℝ := p' / (p' - 2)
  let r0 : ℝ := r' / (r' - 1)
  obtain ⟨Chls, hChls_pos, hChls⟩ := hHLS
  obtain ⟨Chy, hChy_pos, hChy⟩ := hHY
  have hp2_pos : 0 < p' - 2 := by linarith
  have hp3_pos : 0 < p' - 3 := by linarith
  have hp'_pos : 0 < p' := by linarith
  have hr'_gt1 : 1 < r' := by
    dsimp [r']; rw [one_lt_div hp2_pos]; linarith
  have hr'_lt2 : r' < 2 := by
    dsimp [r']; rw [div_lt_iff₀ hp2_pos]; linarith
  have hr'_pos : 0 < r' := by linarith
  have hα_eq : α = r' - 1 := rfl
  have hα_pos : 0 < α := by dsimp [α]; linarith [hr'_gt1]
  have hα_lt1 : α < 1 := by dsimp [α]; linarith [hr'_lt2]
  have hr0_eq : r0 = p' / 2 := by
    dsimp [r0, r']
    field_simp
    ring
  have hr0_pos : 0 < r0 := by rw [hr0_eq]; linarith
  have hr0_sub1 : r0 - 1 = (p' - 2) / 2 := by rw [hr0_eq]; ring
  have hr0_sub1_pos : 0 < r0 - 1 := by rw [hr0_sub1]; linarith
  have h2α : 2 - α = 2 * (p' - 3) / (p' - 2) := by
    dsimp [α]
    field_simp
    ring
  have ha_eq : a = (p' - 2) / (p' - 3) := by
    dsimp [a]
    rw [h2α]
    field_simp
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  have hra_eq : r' * a = p' / (p' - 3) := by
    rw [ha_eq]
    dsimp [r']
    field_simp
  have h2a_mul : (2 / a) * (r0 - 1) = p' - 3 := by
    rw [ha_eq, hr0_sub1]
    field_simp
  let I : Set ℝ := Ioo (-(r / 2)) (r / 2)
  let I2 : Set ℝ := Ioo (-(2 * r)) (2 * r)
  have hI_sub_I2 : I ⊆ I2 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIcc_sub_I2 : Icc (-(r / 2)) (r / 2) ⊆ I2 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hI_open : IsOpen I := isOpen_Ioo
  have hI_meas : MeasurableSet I := measurableSet_Ioo
  have hvol_I : volume I = ENNReal.ofReal r := by
    dsimp [I]; rw [Real.volume_Ioo]; congr 1; ring
  have hDψ_cont_I2 : ContinuousOn (deriv ψ) I2 := by
    intro t ht
    exact (contDiffAt_deriv_infty (hψ_cd.contDiffAt (isOpen_Ioo.mem_nhds ht))).continuousAt.continuousWithinAt
  have hDψ_cont_I : ContinuousOn (deriv ψ) I := hDψ_cont_I2.mono hI_sub_I2
  have hψ_cont_I : ContinuousOn ψ I := hψ_cd.continuousOn.mono hI_sub_I2
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hDψ_cont_I2.mono hIcc_sub_I2)
  let M : ℝ := max M0 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hDψ_bdd : ∀ t ∈ I, |deriv ψ t| ≤ M := fun t ht => by
    have h1 := hM0 t (Ioo_subset_Icc_self ht)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  let dψ : ℝ → ℝ := Set.indicator I (deriv ψ)
  have hdψ_meas : Measurable dψ := continuousOn_indicator_measurable hI_open hDψ_cont_I
  let Φ : Space 2 → Space 2 := fun w =>
    WithLp.toLp 2 ![WithLp.ofLp w 0 + WithLp.ofLp w 1, ψ (WithLp.ofLp w 0) + ψ (WithLp.ofLp w 1)]
  let Δ : Set (Space 2) :=
    {w : Space 2 | WithLp.ofLp w 0 ∈ I ∧ WithLp.ofLp w 1 ∈ I ∧ WithLp.ofLp w 0 < WithLp.ofLp w 1}
  let Δε : ℝ → Set (Space 2) := fun ε =>
    {w : Space 2 | WithLp.ofLp w 0 ∈ I ∧ WithLp.ofLp w 1 ∈ I ∧ ε < WithLp.ofLp w 1 - WithLp.ofLp w 0}
  have hproj0_cont : Continuous (fun w : Space 2 => WithLp.ofLp w 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : Space 2 →L[ℝ] ℝ).continuous
  have hproj1_cont : Continuous (fun w : Space 2 => WithLp.ofLp w 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : Space 2 →L[ℝ] ℝ).continuous
  have hΔ_open : IsOpen Δ :=
    (hI_open.preimage hproj0_cont).inter
      ((hI_open.preimage hproj1_cont).inter (isOpen_lt hproj0_cont hproj1_cont))
  have hΔ_meas : MeasurableSet Δ := hΔ_open.measurableSet
  have hΔε_open : ∀ ε : ℝ, IsOpen (Δε ε) := fun ε =>
    (hI_open.preimage hproj0_cont).inter
      ((hI_open.preimage hproj1_cont).inter (isOpen_lt continuous_const (hproj1_cont.sub hproj0_cont)))
  have hΔε_sub_Δ : ∀ {ε : ℝ}, 0 ≤ ε → Δε ε ⊆ Δ := fun hε w hw =>
    ⟨hw.1, hw.2.1, by linarith [hw.2.2]⟩
  have hΦ_inj : InjOn Φ Δ := injOn_sumMap hc hψ_cd hmono
  have hΦ_sderiv : ∀ w ∈ Δ,
      HasStrictFDerivAt Φ (jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))) w := by
    intro w hw
    exact hasStrictFDerivAt_sumMap
      (hψ_cd.contDiffAt (isOpen_Ioo.mem_nhds (hI_sub_I2 hw.1)))
      (hψ_cd.contDiffAt (isOpen_Ioo.mem_nhds (hI_sub_I2 hw.2.1)))
  have hΦ_det_ne : ∀ w ∈ Δ,
      (jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))).det ≠ 0 := by
    intro w hw
    rw [jacCLM_det]
    intro h0
    have hb := hmono (WithLp.ofLp w 1) (hI_sub_I2 hw.2.1) (WithLp.ofLp w 0) (hI_sub_I2 hw.1)
    rw [h0, abs_zero] at hb
    have hpos : 0 < |WithLp.ofLp w 1 - WithLp.ofLp w 0| := abs_pos.mpr (sub_ne_zero.mpr hw.2.2.ne')
    nlinarith
  have hΦ_open_image : ∀ U : Set (Space 2), IsOpen U → U ⊆ Δ → IsOpen (Φ '' U) := by
    intro U hU_open hU_sub
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨w, hwU, rfl⟩
    have hwΔ : w ∈ Δ := hU_sub hwU
    let L := (jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))).toContinuousLinearEquivOfDetNeZero
      (hΦ_det_ne w hwΔ)
    have hsd : HasStrictFDerivAt Φ (L : Space 2 →L[ℝ] Space 2) w := by
      simpa [L, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using hΦ_sderiv w hwΔ
    have hmap : Filter.map Φ (𝓝 w) = 𝓝 (Φ w) := hsd.map_nhds_eq_of_equiv
    rw [← hmap]
    exact Filter.image_mem_map (hU_open.mem_nhds hwU)
  let Ω : Set (Space 2) := Φ '' Δ
  have hΩ_open : IsOpen Ω := hΦ_open_image Δ hΔ_open Subset.rfl
  let Φinv : Space 2 → Space 2 := fun y =>
    if hy : y ∈ Ω then Classical.choose hy else 0
  have hΦinv_mem : ∀ {y : Space 2} (hy : y ∈ Ω), Φinv y ∈ Δ := fun hy => by
    dsimp [Φinv]; rw [dif_pos hy]; exact (Classical.choose_spec hy).1
  have hΦinv_right : ∀ {y : Space 2} (hy : y ∈ Ω), Φ (Φinv y) = y := fun hy => by
    dsimp [Φinv]; rw [dif_pos hy]; exact (Classical.choose_spec hy).2
  have hΦinv_left : ∀ {w : Space 2}, w ∈ Δ → Φinv (Φ w) = w := fun {w} hw => by
    have hmem : Φ w ∈ Ω := ⟨w, hw, rfl⟩
    exact hΦ_inj (hΦinv_mem hmem) hw (hΦinv_right hmem)
  have hΦinv_meas : Measurable Φinv := by
    refine measurable_of_isOpen fun W hW => ?_
    have hpre : Φinv ⁻¹' W = (Φ '' (Δ ∩ W)) ∪ (Ωᶜ ∩ {y : Space 2 | (0 : Space 2) ∈ W}) := by
      ext y
      constructor
      · intro hy
        by_cases hΩy : y ∈ Ω
        · left
          refine ⟨Φinv y, ⟨hΦinv_mem hΩy, hy⟩, hΦinv_right hΩy⟩
        · right
          refine ⟨hΩy, ?_⟩
          simpa [Φinv, hΩy] using hy
      · rintro (⟨w, ⟨hwΔ, hwW⟩, rfl⟩ | ⟨hΩy, h0W⟩)
        · simpa [hΦinv_left hwΔ] using hwW
        · show Φinv y ∈ W
          dsimp [Φinv]
          rw [dif_neg hΩy]
          exact h0W
    rw [hpre]
    have h1 : IsOpen (Φ '' (Δ ∩ W)) := hΦ_open_image (Δ ∩ W) (hΔ_open.inter hW) inter_subset_left
    have h2 : MeasurableSet (Ωᶜ ∩ {y : Space 2 | (0 : Space 2) ∈ W}) := by
      by_cases h0 : (0 : Space 2) ∈ W
      · simp [h0, hΩ_open.measurableSet.compl]
      · simp [h0]
    exact h1.measurableSet.union h2
  -- Define final constant C
  let Cpow : ℝ := 2 ^ r0 * Chy * (c ^ (-α) * Chls) ^ (r0 - 1)
  have hCpow_pos : 0 < Cpow := by
    dsimp [Cpow]
    have h1 : 0 < (2 : ℝ) ^ r0 := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < c ^ (-α) := Real.rpow_pos_of_pos hc _
    have h3 : 0 < (c ^ (-α) * Chls) ^ (r0 - 1) := Real.rpow_pos_of_pos (mul_pos h2 hChls_pos) _
    exact mul_pos (mul_pos h1 hChy_pos) h3
  let C : ℝ := Cpow ^ (1 / p')
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hCpow_pos _
  refine ⟨C, hC_pos, fun g hg_meas hg_bdd => ?_⟩
  obtain ⟨B0, hB0⟩ := hg_bdd
  let B : ℝ := max B0 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hg_B : ∀ t : ℝ, ‖g t‖ ≤ B := fun t => (hB0 t).trans (le_max_left _ _)
  -- Helper: truncated pushforward H_ε
  let H : ℝ → Space 2 → ℂ := fun ε =>
    Set.indicator (Φ '' Δε ε) fun y =>
      ((|dψ (WithLp.ofLp (Φinv y) 1) - dψ (WithLp.ofLp (Φinv y) 0)|⁻¹ : ℝ) : ℂ) *
        (g (WithLp.ofLp (Φinv y) 0) * g (WithLp.ofLp (Φinv y) 1))
  -- Volume of e2 ⁻¹' (I ×ˢ I) is finite
  let Q : Set (Space 2) := e2 ⁻¹' (I ×ˢ I)
  have hQ_meas : MeasurableSet Q := e2.measurable (hI_meas.prod hI_meas)
  have hvol_Q : volume Q = ENNReal.ofReal r * ENNReal.ofReal r := by
    have h1 := e2_measurePreserving.measure_preimage (hI_meas.prod hI_meas).nullMeasurableSet
    rw [h1, Measure.volume_eq_prod, Measure.prod_prod, hvol_I]
  have hvol_Q_lt : volume Q < ⊤ := by
    rw [hvol_Q]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  -- For any ε > 0, check properties of H ε
  have hH_meas : ∀ ε : ℝ, 0 < ε → Measurable (H ε) := by
    intro ε hε
    have hΩε_open : IsOpen (Φ '' Δε ε) := hΦ_open_image (Δε ε) (hΔε_open ε) (hΔε_sub_Δ hε.le)
    refine Measurable.indicator ?_ hΩε_open.measurableSet
    have hcoord0 : Measurable (fun y : Space 2 => WithLp.ofLp (Φinv y) 0) :=
      hproj0_cont.measurable.comp hΦinv_meas
    have hcoord1 : Measurable (fun y : Space 2 => WithLp.ofLp (Φinv y) 1) :=
      hproj1_cont.measurable.comp hΦinv_meas
    have hjac_meas : Measurable (fun y : Space 2 =>
        ((|dψ (WithLp.ofLp (Φinv y) 1) - dψ (WithLp.ofLp (Φinv y) 0)|⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (((hdψ_meas.comp hcoord1).sub (hdψ_meas.comp hcoord0)).abs.inv)
    exact hjac_meas.mul ((hg_meas.comp hcoord0).mul (hg_meas.comp hcoord1))
  have hΩε_vol_lt : ∀ ε : ℝ, 0 < ε → volume (Φ '' Δε ε) < ⊤ := by
    intro ε hε
    have hsubΔ : Δε ε ⊆ Δ := hΔε_sub_Δ hε.le
    have hsubQ : Δε ε ⊆ Q := fun w hw => ⟨hw.1, hw.2.1⟩
    have hvol := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image
      (μ := volume) (hΔε_open ε).measurableSet
      (fun w hw => (hΦ_sderiv w (hsubΔ hw)).hasFDerivAt.hasFDerivWithinAt)
      (hΦ_inj.mono hsubΔ)
    rw [← hvol]
    have hle : ∫⁻ w in Δε ε,
          ENNReal.ofReal |(jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))).det| ≤
        ∫⁻ _w in Q, ENNReal.ofReal (2 * M) := by
      refine (setLIntegral_mono_ae' (hΔε_open ε).measurableSet (Filter.Eventually.of_forall fun w hw => ?_)).trans
        (lintegral_mono_set hsubQ)
      rw [jacCLM_det]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hDψ_bdd (WithLp.ofLp w 1) hw.2.1
      have h0 := hDψ_bdd (WithLp.ofLp w 0) hw.1
      have htri := abs_sub (deriv ψ (WithLp.ofLp w 1)) (deriv ψ (WithLp.ofLp w 0))
      linarith
    calc ∫⁻ w in Δε ε,
            ENNReal.ofReal |(jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))).det|
        ≤ ∫⁻ _w in Q, ENNReal.ofReal (2 * M) := hle
      _ = ENNReal.ofReal (2 * M) * volume Q := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_Q_lt
  have hH_norm_le : ∀ ε : ℝ, 0 < ε → ∀ y : Space 2,
      ‖H ε y‖ ≤ Set.indicator (Φ '' Δε ε) (fun _ => (c * ε)⁻¹ * B ^ 2) y := by
    intro ε hε y
    by_cases hy : y ∈ Φ '' Δε ε
    · simp only [H, Set.indicator_of_mem hy]
      obtain ⟨w, hw, rfl⟩ := hy
      have hwΔ : w ∈ Δ := hΔε_sub_Δ hε.le hw
      rw [hΦinv_left hwΔ]
      simp only [dψ, Set.indicator_of_mem hw.1, Set.indicator_of_mem hw.2.1]
      have hJ_ge : c * ε ≤ |deriv ψ (WithLp.ofLp w 1) - deriv ψ (WithLp.ofLp w 0)| := by
        have h1 := hmono (WithLp.ofLp w 1) (hI_sub_I2 hw.2.1) (WithLp.ofLp w 0) (hI_sub_I2 hw.1)
        have h2 : ε < |WithLp.ofLp w 1 - WithLp.ofLp w 0| := by
          rw [abs_of_pos (by linarith [hw.2.2])]; exact hw.2.2
        nlinarith
      have hinv_le : |deriv ψ (WithLp.ofLp w 1) - deriv ψ (WithLp.ofLp w 0)|⁻¹ ≤ (c * ε)⁻¹ :=
        inv_anti₀ (mul_pos hc hε) hJ_ge
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg _))]
      have hgg : ‖g (WithLp.ofLp w 0)‖ * ‖g (WithLp.ofLp w 1)‖ ≤ B ^ 2 := by
        rw [sq]
        exact mul_le_mul (hg_B _) (hg_B _) (norm_nonneg _) hB_nn
      exact mul_le_mul hinv_le hgg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (inv_nonneg.mpr (mul_pos hc hε).le)
    · simp [H, hy]
  have hH_int : ∀ ε : ℝ, 0 < ε → Integrable (H ε) := by
    intro ε hε
    have hΩε_open : IsOpen (Φ '' Δε ε) := hΦ_open_image (Δε ε) (hΔε_open ε) (hΔε_sub_Δ hε.le)
    have hdom : Integrable (Set.indicator (Φ '' Δε ε) (fun _ : Space 2 => (c * ε)⁻¹ * B ^ 2)) :=
      (integrableOn_const (hΩε_vol_lt ε hε).ne).integrable_indicator hΩε_open.measurableSet
    exact hdom.mono' (hH_meas ε hε).aestronglyMeasurable (Filter.Eventually.of_forall (hH_norm_le ε hε))
  have hH_memLp2 : ∀ ε : ℝ, 0 < ε → MemLp (H ε) 2 := by
    intro ε hε
    have hΩε_open : IsOpen (Φ '' Δε ε) := hΦ_open_image (Δε ε) (hΔε_open ε) (hΔε_sub_Δ hε.le)
    have hdom : MemLp (Set.indicator (Φ '' Δε ε) (fun _ : Space 2 => (c * ε)⁻¹ * B ^ 2)) 2 :=
      memLp_indicator_const 2 hΩε_open.measurableSet _ (Or.inr (hΩε_vol_lt ε hε).ne)
    exact hdom.mono' (hH_meas ε hε).aestronglyMeasurable (Filter.Eventually.of_forall (hH_norm_le ε hε))
  -- Step A: Exact Fourier transform of H ε via change of variables
  have hFH_eq : ∀ ε : ℝ, 0 < ε → ∀ x : Space 2,
      𝓕 (H ε) x = ∫ w in Δε ε, Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1)) := by
    intro ε hε x
    have hsubΔ : Δε ε ⊆ Δ := hΔε_sub_Δ hε.le
    have hΩε_open : IsOpen (Φ '' Δε ε) := hΦ_open_image (Δε ε) (hΔε_open ε) hsubΔ
    rw [Real.fourier_eq]
    have hsupp : ∫ y : Space 2, Real.fourierChar (-⟪y, x⟫) • H ε y =
        ∫ y in Φ '' Δε ε, Real.fourierChar (-⟪y, x⟫) • H ε y := by
      rw [← integral_indicator hΩε_open.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Φ '' Δε ε
      · simp [hy]
      · simp [H, hy]
    rw [hsupp, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := volume) (hΔε_open ε).measurableSet
      (fun w hw => (hΦ_sderiv w (hsubΔ hw)).hasFDerivAt.hasFDerivWithinAt)
      (hΦ_inj.mono hsubΔ)]
    refine setIntegral_congr_fun (hΔε_open ε).measurableSet fun w hw => ?_
    have hwΔ : w ∈ Δ := hsubΔ hw
    have hmem : Φ w ∈ Φ '' Δε ε := ⟨w, hw, rfl⟩
    rw [jacCLM_det]
    simp only [H, Set.indicator_of_mem hmem, hΦinv_left hwΔ,
      dψ, Set.indicator_of_mem hw.1, Set.indicator_of_mem hw.2.1]
    have hJ_pos : 0 < |deriv ψ (WithLp.ofLp w 1) - deriv ψ (WithLp.ofLp w 0)| := by
      have h1 := hmono (WithLp.ofLp w 1) (hI_sub_I2 hw.2.1) (WithLp.ofLp w 0) (hI_sub_I2 hw.1)
      have h2 : 0 < |WithLp.ofLp w 1 - WithLp.ofLp w 0| := abs_pos.mpr (sub_ne_zero.mpr hwΔ.2.2.ne')
      nlinarith
    rw [smul_comm, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hJ_pos.ne', Complex.ofReal_one, one_mul]
  -- Step B: Uniform L^{r'} bound on H ε via change of variables + HLS
  let gtilde : ℝ → ℝ≥0∞ := Set.indicator I (fun t => ‖g t‖ₑ ^ r')
  have hgtilde_meas : Measurable gtilde :=
    (hg_meas.enorm.pow_const r').indicator hI_meas
  have hH_Lr' : ∀ ε : ℝ, 0 < ε →
      ∫⁻ y : Space 2, ‖H ε y‖ₑ ^ r' ≤
        ENNReal.ofReal (c ^ (-α) * Chls) *
          (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (2 / a) := by
    intro ε hε
    have hsubΔ : Δε ε ⊆ Δ := hΔε_sub_Δ hε.le
    have hΩε_open : IsOpen (Φ '' Δε ε) := hΦ_open_image (Δε ε) (hΔε_open ε) hsubΔ
    have hsupp : ∫⁻ y : Space 2, ‖H ε y‖ₑ ^ r' = ∫⁻ y in Φ '' Δε ε, ‖H ε y‖ₑ ^ r' := by
      rw [← lintegral_indicator hΩε_open.measurableSet]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Φ '' Δε ε
      · simp [hy]
      · simp [H, hy, ENNReal.zero_rpow_of_pos hr'_pos]
    rw [hsupp, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := volume) (hΔε_open ε).measurableSet
      (fun w hw => (hΦ_sderiv w (hsubΔ hw)).hasFDerivAt.hasFDerivWithinAt)
      (hΦ_inj.mono hsubΔ)]
    have hpt : ∀ w ∈ Δε ε,
        ENNReal.ofReal |(jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))).det| *
          ‖H ε (Φ w)‖ₑ ^ r' ≤
        ENNReal.ofReal (c ^ (-α)) *
          (ENNReal.ofReal (|WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α)) *
            gtilde (WithLp.ofLp w 0) * gtilde (WithLp.ofLp w 1)) := by
      intro w hw
      have hwΔ : w ∈ Δ := hsubΔ hw
      have hmem : Φ w ∈ Φ '' Δε ε := ⟨w, hw, rfl⟩
      rw [jacCLM_det]
      simp only [H, Set.indicator_of_mem hmem, hΦinv_left hwΔ,
        dψ, Set.indicator_of_mem hw.1, Set.indicator_of_mem hw.2.1,
        gtilde]
      set J : ℝ := |deriv ψ (WithLp.ofLp w 1) - deriv ψ (WithLp.ofLp w 0)|
      have hdiff_pos : 0 < |WithLp.ofLp w 1 - WithLp.ofLp w 0| :=
        abs_pos.mpr (sub_ne_zero.mpr hwΔ.2.2.ne')
      have hJ_ge : c * |WithLp.ofLp w 1 - WithLp.ofLp w 0| ≤ J :=
        hmono (WithLp.ofLp w 1) (hI_sub_I2 hw.2.1) (WithLp.ofLp w 0) (hI_sub_I2 hw.1)
      have hJ_pos : 0 < J := lt_of_lt_of_le (mul_pos hc hdiff_pos) hJ_ge
      have hen : ‖((J⁻¹ : ℝ) : ℂ) * (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1))‖ₑ =
          ENNReal.ofReal (J⁻¹) * (‖g (WithLp.ofLp w 0)‖ₑ * ‖g (WithLp.ofLp w 1)‖ₑ) := by
        rw [enorm_mul, enorm_mul, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hJ_pos.le)]
      rw [hen, ENNReal.mul_rpow_of_nonneg _ _ hr'_pos.le,
        ENNReal.mul_rpow_of_nonneg _ _ hr'_pos.le,
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hJ_pos), ← mul_assoc,
        ← ENNReal.ofReal_mul hJ_pos.le]
      have hJ_rpow : J * (J⁻¹) ^ r' = J ^ (-α) := by
        rw [Real.inv_rpow hJ_pos.le, ← Real.rpow_neg hJ_pos.le]
        conv_lhs => lhs; rw [← Real.rpow_one J]
        rw [← Real.rpow_add hJ_pos]
        congr 1; dsimp [α, r']; ring
      have hJ_le : J ^ (-α) ≤ c ^ (-α) * |WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α) := by
        rw [← Real.mul_rpow hc.le hdiff_pos.le]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos hc hdiff_pos) hJ_ge (by linarith)
      rw [hJ_rpow, ← mul_assoc]
      calc ENNReal.ofReal (J ^ (-α)) * ‖g (WithLp.ofLp w 0)‖ₑ ^ r' * ‖g (WithLp.ofLp w 1)‖ₑ ^ r'
          ≤ ENNReal.ofReal (c ^ (-α) * |WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α)) *
              ‖g (WithLp.ofLp w 0)‖ₑ ^ r' * ‖g (WithLp.ofLp w 1)‖ₑ ^ r' := by gcongr
        _ = ENNReal.ofReal (c ^ (-α)) *
              (ENNReal.ofReal (|WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α)) *
                ‖g (WithLp.ofLp w 0)‖ₑ ^ r' * ‖g (WithLp.ofLp w 1)‖ₑ ^ r') := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
            ring
    have hstep1 :
        ∫⁻ w in Δε ε,
          ENNReal.ofReal |(jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))).det| *
            ‖H ε (Φ w)‖ₑ ^ r' ≤
        ENNReal.ofReal (c ^ (-α)) *
          ∫⁻ w : Space 2,
            ENNReal.ofReal (|WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α)) *
              gtilde (WithLp.ofLp w 0) * gtilde (WithLp.ofLp w 1) := by
      calc ∫⁻ w in Δε ε,
              ENNReal.ofReal |(jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))).det| *
                ‖H ε (Φ w)‖ₑ ^ r'
          ≤ ∫⁻ w in Δε ε,
              ENNReal.ofReal (c ^ (-α)) *
                (ENNReal.ofReal (|WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α)) *
                  gtilde (WithLp.ofLp w 0) * gtilde (WithLp.ofLp w 1)) :=
            setLIntegral_mono_ae' (hΔε_open ε).measurableSet (Filter.Eventually.of_forall hpt)
        _ ≤ ∫⁻ w : Space 2,
              ENNReal.ofReal (c ^ (-α)) *
                (ENNReal.ofReal (|WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α)) *
                  gtilde (WithLp.ofLp w 0) * gtilde (WithLp.ofLp w 1)) :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (c ^ (-α)) *
              ∫⁻ w : Space 2,
                ENNReal.ofReal (|WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α)) *
                  gtilde (WithLp.ofLp w 0) * gtilde (WithLp.ofLp w 1) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have htonelli :
        ∫⁻ w : Space 2,
          ENNReal.ofReal (|WithLp.ofLp w 1 - WithLp.ofLp w 0| ^ (-α)) *
            gtilde (WithLp.ofLp w 0) * gtilde (WithLp.ofLp w 1) =
        ∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * gtilde t * gtilde s := by
      let K : ℝ × ℝ → ℝ≥0∞ := fun p =>
        ENNReal.ofReal (|p.2 - p.1| ^ (-α)) * gtilde p.1 * gtilde p.2
      have hK_meas : Measurable K :=
        ((ENNReal.continuous_ofReal.measurable.comp
            (((measurable_snd.sub measurable_fst).abs).pow_const (-α))).mul
          (hgtilde_meas.comp measurable_fst)).mul (hgtilde_meas.comp measurable_snd)
      have h1 : ∫⁻ w : Space 2, K (e2 w) = ∫⁻ p : ℝ × ℝ, K p :=
        e2_measurePreserving.lintegral_comp_emb e2.measurableEmbedding K
      have h2 : ∫⁻ p : ℝ × ℝ, K p = ∫⁻ s : ℝ, ∫⁻ t : ℝ, K (t, s) := by
        rw [Measure.volume_eq_prod]
        exact MeasureTheory.lintegral_prod_symm K hK_meas.aemeasurable
      exact h1.trans h2
    have hgtilde_pow : ∫⁻ t : ℝ, gtilde t ^ a = ∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3)) := by
      rw [← lintegral_indicator hI_meas]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ I
      · simp only [gtilde, Set.indicator_of_mem ht]
        rw [← ENNReal.rpow_mul, hra_eq]
      · simp [gtilde, ht, ENNReal.zero_rpow_of_pos ha_pos]
    calc ∫⁻ w in Δε ε,
            ENNReal.ofReal |(jacCLM (deriv ψ (WithLp.ofLp w 0)) (deriv ψ (WithLp.ofLp w 1))).det| *
              ‖H ε (Φ w)‖ₑ ^ r'
        ≤ ENNReal.ofReal (c ^ (-α)) *
            ∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * gtilde t * gtilde s := by
          rw [← htonelli]; exact hstep1
      _ ≤ ENNReal.ofReal (c ^ (-α)) *
            (ENNReal.ofReal Chls * (∫⁻ t : ℝ, gtilde t ^ a) ^ (2 / a)) := by
          gcongr; exact hChls gtilde hgtilde_meas
      _ = ENNReal.ofReal (c ^ (-α) * Chls) *
            (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (2 / a) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), hgtilde_pow]
  -- Step C: Symmetry & squaring: 2 * ∫_Δ = (E_g x) ^ 2
  let Eg : Space 2 → ℂ := fun x =>
    ∫ t in I, Real.fourierChar (-(WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * ψ t)) • g t
  have hsq : ∀ x : Space 2,
      (2 : ℂ) * ∫ w in Δ,
          Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1)) =
        (Eg x) ^ 2 := by
    intro x
    let fx : ℝ → ℂ := fun t =>
      Real.fourierChar (-(WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * ψ t)) • g t
    let K : ℝ × ℝ → ℂ := fun p => fx p.1 * fx p.2
    have hK_eq : ∀ p : ℝ × ℝ,
        K p = Real.fourierChar (-⟪Φ (e2.symm p), x⟫) • (g p.1 * g p.2) := by
      intro p
      have hinner : ⟪Φ (e2.symm p), x⟫ =
          (WithLp.ofLp x 0 * p.1 + WithLp.ofLp x 1 * ψ p.1) +
          (WithLp.ofLp x 0 * p.2 + WithLp.ofLp x 1 * ψ p.2) := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [Φ, e2_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          RCLike.inner_apply, conj_trivial]
        ring
      have hchar : Real.fourierChar (-⟪Φ (e2.symm p), x⟫) =
          Real.fourierChar (-(WithLp.ofLp x 0 * p.1 + WithLp.ofLp x 1 * ψ p.1)) *
          Real.fourierChar (-(WithLp.ofLp x 0 * p.2 + WithLp.ofLp x 1 * ψ p.2)) := by
        rw [hinner, neg_add, AddChar.map_add_eq_mul]
      dsimp [K, fx]
      rw [hchar, Circle.smul_def, Circle.smul_def, Circle.smul_def, Circle.coe_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    have hK_symm : ∀ p : ℝ × ℝ, K (Prod.swap p) = K p := fun p => by
      dsimp [K]; ring
    have hfx_meas : Measurable (Set.indicator I fx) := by
      have hphase : ContinuousOn (fun t : ℝ =>
          (Real.fourierChar (-(WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * ψ t)) : ℂ)) I := by
        refine (continuous_subtype_val.comp Real.continuous_fourierChar).comp_continuousOn ?_
        exact ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hψ_cont_I)).neg
      have hphase_m : Measurable (Set.indicator I fun t : ℝ =>
          (Real.fourierChar (-(WithLp.ofLp x 0 * t + WithLp.ofLp x 1 * ψ t)) : ℂ)) :=
        continuousOn_indicator_measurable hI_open hphase
      convert hphase_m.mul hg_meas using 1
      ext t
      by_cases ht : t ∈ I
      · simp [fx, ht, Circle.smul_def, smul_eq_mul]
      · simp [ht]
    have hK_int : IntegrableOn K (I ×ˢ I) volume := by
      have hmeas_ind : Measurable (Set.indicator (I ×ˢ I) K) := by
        convert (hfx_meas.comp measurable_fst).mul (hfx_meas.comp measurable_snd) using 1
        ext p
        by_cases hp : p ∈ I ×ˢ I
        · simp [K, hp, hp.1, hp.2]
        · simp only [Set.indicator_of_notMem hp]
          by_cases h1 : p.1 ∈ I
          · have h2 : p.2 ∉ I := fun h2 => hp ⟨h1, h2⟩
            simp [h1, h2]
          · simp [h1]
      have hvol_II : (volume : Measure (ℝ × ℝ)) (I ×ˢ I) < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, hvol_I]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have hdom : IntegrableOn (fun _ : ℝ × ℝ => B ^ 2) (I ×ˢ I) volume :=
        integrableOn_const hvol_II.ne
      refine hdom.mono' (hmeas_ind.aestronglyMeasurable.restrict.congr
          (ae_restrict_of_forall_mem (hI_meas.prod hI_meas) fun p hp => Set.indicator_of_mem hp K))
        (ae_restrict_of_forall_mem (hI_meas.prod hI_meas) fun p _ => ?_)
      dsimp [K, fx]
      rw [norm_mul, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
        norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul, sq]
      exact mul_le_mul (hg_B _) (hg_B _) (norm_nonneg _) hB_nn
    let T1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 < p.2}
    let T2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ I ∧ p.2 < p.1}
    let D0 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 = p.2}
    have hT1_meas : MeasurableSet T1 :=
      (hI_meas.preimage measurable_fst).inter
        ((hI_meas.preimage measurable_snd).inter
          (isOpen_lt continuous_fst continuous_snd).measurableSet)
    have hT2_meas : MeasurableSet T2 :=
      (hI_meas.preimage measurable_fst).inter
        ((hI_meas.preimage measurable_snd).inter
          (isOpen_lt continuous_snd continuous_fst).measurableSet)
    have hD0_null : volume D0 = 0 := volume_diag_zero I
    have hunion : I ×ˢ I = (T1 ∪ T2) ∪ D0 := by
      ext p
      simp only [Set.mem_prod, Set.mem_union, Set.mem_ofPred, T1, T2, D0]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inl (Or.inl ⟨h1, h2, h⟩)
        · exact Or.inr ⟨h1, h2, h⟩
        · exact Or.inl (Or.inr ⟨h1, h2, h⟩)
      · rintro ((⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    have hdisj : Disjoint T1 T2 := Set.disjoint_left.mpr fun p h1 h2 => lt_asymm h1.2.2 h2.2.2
    have hT1_sub : T1 ⊆ I ×ˢ I := fun _ hp => ⟨hp.1, hp.2.1⟩
    have hT2_sub : T2 ⊆ I ×ˢ I := fun _ hp => ⟨hp.1, hp.2.1⟩
    have hswap : ∫ p in T2, K p = ∫ p in T1, K p := by
      have hpre : Prod.swap ⁻¹' T1 = T2 := by
        ext p; simp [T1, T2]; tauto
      have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume := by
        rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
      have h1 := hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding K T1
      rw [hpre] at h1
      rw [← h1]
      exact setIntegral_congr_fun hT2_meas fun p _ => (hK_symm p).symm
    have hΔ_eq_T1 : ∫ w in Δ,
          Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1)) =
        ∫ p in T1, K p := by
      have hpre : e2 ⁻¹' T1 = Δ := by
        ext w; simp [T1, Δ, e2_apply]
      have h1 := e2_measurePreserving.setIntegral_preimage_emb e2.measurableEmbedding K T1
      rw [hpre] at h1
      rw [← h1]
      refine setIntegral_congr_fun hΔ_meas fun w _ => ?_
      rw [hK_eq (e2 w), e2.symm_apply_apply]
      rfl
    have hae_union : (I ×ˢ I : Set (ℝ × ℝ)) =ᵐ[volume] (T1 ∪ T2 : Set (ℝ × ℝ)) := by
      rw [hunion]
      refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
      · exact measure_mono_null (fun p hp => hp.1.resolve_left hp.2) hD0_null
      · rw [Set.diff_eq_empty.mpr Set.subset_union_left, measure_empty]
    have hsplit : ∫ p in I ×ˢ I, K p = (∫ p in T1, K p) + ∫ p in T2, K p := by
      rw [setIntegral_congr_set hae_union,
        setIntegral_union hdisj hT2_meas (hK_int.mono_set hT1_sub) (hK_int.mono_set hT2_sub)]
    have hprod : ∫ p in I ×ˢ I, K p = (Eg x) ^ 2 := by
      rw [sq, Measure.volume_eq_prod]
      exact MeasureTheory.setIntegral_prod_mul fx fx I I
    rw [hΔ_eq_T1, ← hprod, hsplit, hswap, two_mul]
  -- Step D: Pointwise limit as ε_n = 1 / (n + 1) → 0 via Dominated Convergence
  have htendsto : ∀ x : Space 2,
      Tendsto (fun n : ℕ => ‖𝓕 (H (1 / ((n : ℝ) + 1))) x‖ₑ ^ r0) atTop
        (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (-r0)) * ‖Eg x‖ₑ ^ p')) := by
    intro x
    let Fseq : ℕ → Space 2 → ℂ := fun n =>
      Set.indicator (Δε (1 / ((n : ℝ) + 1))) fun w =>
        Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1))
    let Flim : Space 2 → ℂ :=
      Set.indicator Δ fun w =>
        Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1))
    have hbase_meas : Measurable (Set.indicator Δ fun w : Space 2 =>
        Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1))) := by
      have hΦ_cont : ContinuousOn Φ Δ := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn ?_
        rw [continuousOn_pi]
        intro i
        fin_cases i
        · exact (hproj0_cont.add hproj1_cont).continuousOn
        · exact (hψ_cont_I.comp hproj0_cont.continuousOn (fun _ hw => hw.1)).add
            (hψ_cont_I.comp hproj1_cont.continuousOn (fun _ hw => hw.2.1))
      have hphase_cont : ContinuousOn (fun w : Space 2 =>
          (Real.fourierChar (-⟪Φ w, x⟫) : ℂ)) Δ :=
        (continuous_subtype_val.comp Real.continuous_fourierChar).comp_continuousOn
          ((hΦ_cont.inner continuousOn_const).neg)
      have hphase_m : Measurable (Set.indicator Δ fun w : Space 2 =>
          (Real.fourierChar (-⟪Φ w, x⟫) : ℂ)) := by
        refine measurable_of_isOpen fun W hW => ?_
        have hpre : (Set.indicator Δ fun w : Space 2 => (Real.fourierChar (-⟪Φ w, x⟫) : ℂ)) ⁻¹' W =
            (Δ ∩ (fun w => (Real.fourierChar (-⟪Φ w, x⟫) : ℂ)) ⁻¹' W) ∪
              (Δᶜ ∩ {w : Space 2 | (0 : ℂ) ∈ W}) := by
          ext w; by_cases hw : w ∈ Δ <;> simp [hw]
        rw [hpre]
        have h1 : IsOpen (Δ ∩ (fun w => (Real.fourierChar (-⟪Φ w, x⟫) : ℂ)) ⁻¹' W) :=
          hphase_cont.isOpen_inter_preimage hΔ_open hW
        have h2 : MeasurableSet (Δᶜ ∩ {w : Space 2 | (0 : ℂ) ∈ W}) := by
          by_cases h0 : (0 : ℂ) ∈ W
          · simp [h0, hΔ_meas.compl]
          · simp [h0]
        exact h1.measurableSet.union h2
      have hgg_m : Measurable (fun w : Space 2 => g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1)) :=
        (hg_meas.comp hproj0_cont.measurable).mul (hg_meas.comp hproj1_cont.measurable)
      convert hphase_m.mul hgg_m using 1
      ext w
      by_cases hw : w ∈ Δ
      · simp [hw, Circle.smul_def, smul_eq_mul]
      · simp [hw]
    have hFseq_meas : ∀ n : ℕ, AEStronglyMeasurable (Fseq n) volume := by
      intro n
      have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      have hEq : Fseq n = Set.indicator (Δε (1 / ((n : ℝ) + 1))) Flim := by
        ext w
        by_cases hw : w ∈ Δε (1 / ((n : ℝ) + 1))
        · simp only [Fseq, Flim, Set.indicator_of_mem hw,
            Set.indicator_of_mem (hΔε_sub_Δ hε.le hw)]
        · simp only [Fseq, Set.indicator_of_notMem hw]
      rw [hEq]
      exact (hbase_meas.indicator (hΔε_open _).measurableSet).aestronglyMeasurable
    have hdom_int : Integrable (Set.indicator Q (fun _ : Space 2 => B ^ 2)) volume :=
      (integrableOn_const hvol_Q_lt.ne).integrable_indicator hQ_meas
    have hFseq_bdd : ∀ n : ℕ, ∀ᵐ w ∂volume,
        ‖Fseq n w‖ ≤ Set.indicator Q (fun _ : Space 2 => B ^ 2) w := by
      intro n
      refine Filter.Eventually.of_forall fun w => ?_
      by_cases hw : w ∈ Δε (1 / ((n : ℝ) + 1))
      · have hwQ : w ∈ Q := ⟨hw.1, hw.2.1⟩
        dsimp only [Fseq]
        rw [Set.indicator_of_mem hw, Set.indicator_of_mem hwQ,
          Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul, sq]
        exact mul_le_mul (hg_B _) (hg_B _) (norm_nonneg _) hB_nn
      · simp only [Fseq, Set.indicator_of_notMem hw, norm_zero]
        by_cases hwQ : w ∈ Q
        · simp [hwQ, sq_nonneg]
        · simp [hwQ]
    have hFseq_lim : ∀ᵐ w ∂volume, Tendsto (fun n : ℕ => Fseq n w) atTop (𝓝 (Flim w)) := by
      refine Filter.Eventually.of_forall fun w => ?_
      by_cases hw : w ∈ Δ
      · have hpos : 0 < WithLp.ofLp w 1 - WithLp.ofLp w 0 := sub_pos.mpr hw.2.2
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hlt : 1 / ((n : ℝ) + 1) < WithLp.ofLp w 1 - WithLp.ofLp w 0 := by
          refine lt_of_le_of_lt ?_ hN
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        have hwn : w ∈ Δε (1 / ((n : ℝ) + 1)) := ⟨hw.1, hw.2.1, hlt⟩
        simp only [Fseq, Flim, Set.indicator_of_mem hw, Set.indicator_of_mem hwn]
      · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
        have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        have hwn : w ∉ Δε (1 / ((n : ℝ) + 1)) := fun h => hw (hΔε_sub_Δ hε.le h)
        simp only [Fseq, Flim, Set.indicator_of_notMem hw, Set.indicator_of_notMem hwn]
    have hlim_int : Tendsto (fun n : ℕ => 𝓕 (H (1 / ((n : ℝ) + 1))) x) atTop
        (𝓝 (∫ w in Δ, Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1)))) := by
      have h1 := MeasureTheory.tendsto_integral_of_dominated_convergence
        (Set.indicator Q (fun _ : Space 2 => B ^ 2)) hFseq_meas hdom_int hFseq_bdd hFseq_lim
      have heq_n : ∀ n : ℕ, ∫ w : Space 2, Fseq n w = 𝓕 (H (1 / ((n : ℝ) + 1))) x := fun n => by
        rw [hFH_eq _ (by positivity) x, ← integral_indicator (hΔε_open _).measurableSet]
      have heq_lim : ∫ w : Space 2, Flim w =
          ∫ w in Δ, Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1)) :=
        integral_indicator hΔ_meas
      simpa only [heq_n, heq_lim] using h1
    have hcont_pow : Continuous (fun z : ℂ => ‖z‖ₑ ^ r0) :=
      (ENNReal.continuous_rpow_const (y := r0)).comp continuous_enorm
    have hlim_pow := (hcont_pow.tendsto _).comp hlim_int
    have hval_eq :
        ‖∫ w in Δ, Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1))‖ₑ ^ r0 =
        ENNReal.ofReal ((2 : ℝ) ^ (-r0)) * ‖Eg x‖ₑ ^ p' := by
      have hhalf :
          ∫ w in Δ, Real.fourierChar (-⟪Φ w, x⟫) • (g (WithLp.ofLp w 0) * g (WithLp.ofLp w 1)) =
            (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (Eg x) ^ 2 := by
        have h := congrArg (fun z : ℂ => (((2 : ℝ)⁻¹ : ℝ) : ℂ) * z) (hsq x)
        have h2 : (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (2 : ℂ) = 1 := by norm_num
        rw [← mul_assoc, h2, one_mul] at h
        exact h
      rw [hhalf, enorm_mul, enorm_pow, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
        ENNReal.mul_rpow_of_nonneg _ _ hr0_pos.le,
        ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹),
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      congr 2
      rw [hr0_eq]
      push_cast
      ring
    simpa only [Function.comp_def, hval_eq] using hlim_pow
  -- Step E: Fatou + Hausdorff-Young
  have hmeas_FH : ∀ n : ℕ, Measurable (fun x : Space 2 => ‖𝓕 (H (1 / ((n : ℝ) + 1))) x‖ₑ ^ r0) := by
    intro n
    have hcont : Continuous (𝓕 (H (1 / ((n : ℝ) + 1)))) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) (hH_int _ (by positivity))
    exact (continuous_enorm.comp hcont).measurable.pow_const r0
  have hfatou :
      ENNReal.ofReal ((2 : ℝ) ^ (-r0)) * ∫⁻ x : Space 2, ‖Eg x‖ₑ ^ p' ≤
        liminf (fun n : ℕ => ∫⁻ x : Space 2, ‖𝓕 (H (1 / ((n : ℝ) + 1))) x‖ₑ ^ r0) atTop := by
    have hliminf_pt : ∀ x : Space 2,
        liminf (fun n : ℕ => ‖𝓕 (H (1 / ((n : ℝ) + 1))) x‖ₑ ^ r0) atTop =
          ENNReal.ofReal ((2 : ℝ) ^ (-r0)) * ‖Eg x‖ₑ ^ p' := fun x =>
      (htendsto x).liminf_eq
    calc ENNReal.ofReal ((2 : ℝ) ^ (-r0)) * ∫⁻ x : Space 2, ‖Eg x‖ₑ ^ p'
        = ∫⁻ x : Space 2, ENNReal.ofReal ((2 : ℝ) ^ (-r0)) * ‖Eg x‖ₑ ^ p' :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ = ∫⁻ x : Space 2, liminf (fun n : ℕ => ‖𝓕 (H (1 / ((n : ℝ) + 1))) x‖ₑ ^ r0) atTop := by
          refine lintegral_congr fun x => (hliminf_pt x).symm
      _ ≤ liminf (fun n : ℕ => ∫⁻ x : Space 2, ‖𝓕 (H (1 / ((n : ℝ) + 1))) x‖ₑ ^ r0) atTop :=
          MeasureTheory.lintegral_liminf_le hmeas_FH
  have hHY_unif : ∀ n : ℕ,
      ∫⁻ x : Space 2, ‖𝓕 (H (1 / ((n : ℝ) + 1))) x‖ₑ ^ r0 ≤
        ENNReal.ofReal (Chy * (c ^ (-α) * Chls) ^ (r0 - 1)) *
          (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (p' - 3) := by
    intro n
    have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    calc ∫⁻ x : Space 2, ‖𝓕 (H (1 / ((n : ℝ) + 1))) x‖ₑ ^ r0
        ≤ ENNReal.ofReal Chy * (∫⁻ y : Space 2, ‖H (1 / ((n : ℝ) + 1)) y‖ₑ ^ r') ^ (r0 - 1) :=
          hChy _ (hH_meas _ hε) (hH_int _ hε) (hH_memLp2 _ hε)
      _ ≤ ENNReal.ofReal Chy *
            (ENNReal.ofReal (c ^ (-α) * Chls) *
              (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (2 / a)) ^ (r0 - 1) := by
          gcongr
          exact hH_Lr' _ hε
      _ = ENNReal.ofReal Chy *
            (ENNReal.ofReal (c ^ (-α) * Chls) ^ (r0 - 1) *
              ((∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (2 / a)) ^ (r0 - 1)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr0_sub1_pos.le]
      _ = ENNReal.ofReal (Chy * (c ^ (-α) * Chls) ^ (r0 - 1)) *
            (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (p' - 3) := by
          rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hc _) hChls_pos),
            ← ENNReal.ofReal_mul hChy_pos.le, ← ENNReal.rpow_mul, h2a_mul]
  have hmain_pow :
      ∫⁻ x : Space 2, ‖Eg x‖ₑ ^ p' ≤
        ENNReal.ofReal Cpow * (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (p' - 3) := by
    have hlim_le :
        ENNReal.ofReal ((2 : ℝ) ^ (-r0)) * ∫⁻ x : Space 2, ‖Eg x‖ₑ ^ p' ≤
          ENNReal.ofReal (Chy * (c ^ (-α) * Chls) ^ (r0 - 1)) *
            (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (p' - 3) :=
      hfatou.trans (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hHY_unif))
    have hmul :
        ENNReal.ofReal ((2 : ℝ) ^ r0) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-r0)) * ∫⁻ x : Space 2, ‖Eg x‖ₑ ^ p') ≤
        ENNReal.ofReal ((2 : ℝ) ^ r0) *
          (ENNReal.ofReal (Chy * (c ^ (-α) * Chls) ^ (r0 - 1)) *
            (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (p' - 3)) := by
      gcongr
    have hcancel : ENNReal.ofReal ((2 : ℝ) ^ r0) * ENNReal.ofReal ((2 : ℝ) ^ (-r0)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    rw [← mul_assoc, hcancel, one_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)] at hmul
    simpa only [Cpow, mul_assoc] using hmul
  calc (∫⁻ x : Space 2, ‖Eg x‖ₑ ^ p') ^ (1 / p')
      ≤ (ENNReal.ofReal Cpow *
          (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (p' - 3)) ^ (1 / p') :=
        ENNReal.rpow_le_rpow hmain_pow (by positivity)
    _ = ENNReal.ofReal Cpow ^ (1 / p') *
          ((∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ (p' - 3)) ^ (1 / p') :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal C *
          (∫⁻ t in I, ‖g t‖ₑ ^ (p' / (p' - 3))) ^ ((p' - 3) / p') := by
        rw [ENNReal.ofReal_rpow_of_pos hCpow_pos, ← ENNReal.rpow_mul]
        congr 2
        ring
