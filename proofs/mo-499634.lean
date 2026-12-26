import OMAStatements.S_mo_499634
namespace OMAProof_mo_499634
open OMA.S_mo_499634 MeasureTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
variable {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

lemma separate (G : Submodule ℝ (Lp ℝ 2 P)) [CompleteSpace G] (hb : Bound P G) :
    ∃ u : Lp ℝ 2 P, (∀ᵐ ω ∂P, 0 < u ω) ∧ (0 < ∫ ω, u ω ∂P) ∧
      ∀ g ∈ G, (∫ ω, u ω * g ω ∂P) = 0 := by
  obtain ⟨c,hc,hc',hb⟩ := hb
  let e := Lp.const 2 P (1:ℝ)
  let g := G.starProjection e
  let u := e - g
  have hg : g ∈ G := by
    rw [show g = G.starProjection e from rfl, Submodule.starProjection_apply]
    exact (G.orthogonalProjectionOnto e).property
  have ho : ∀ x ∈ G, ⟪x,u⟫ = 0 :=
    (G.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal e)
  have he : ⟪g,e⟫ = ‖g‖^2 := by
    have h := ho g hg
    unfold u at h
    rw [inner_sub_right,real_inner_self_eq_norm_sq] at h
    exact sub_eq_zero.mp h
  have hgc : ∀ᵐ ω ∂P, g ω ≤ c := by
    by_cases h : g = 0
    · rw [h]
      filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
      simpa [hω] using hc
    filter_upwards [hb g hg] with ω hω
    change ⟪g,e⟫ * g ω ≤ _ at hω
    rw [he,mul_comm] at hω
    exact le_of_mul_le_mul_right hω (pow_pos (norm_pos_iff.mpr h) 2)
  have hl : ∀ᵐ ω ∂P, 1-c ≤ u ω := by
    filter_upwards [Lp.coeFn_sub e g,Lp.coeFn_const 2 P (1:ℝ),hgc] with ω hs h1 hω
    change e ω = 1 at h1
    change (e-g) ω = e ω - g ω at hs
    change 1-c ≤ (e-g) ω
    rw [hs,h1]
    exact sub_le_sub_left hω _
  refine ⟨u, hl.mono fun _ h => (sub_pos.mpr hc').trans_le h, ?_, ?_⟩
  · have h := integral_mono_ae (integrable_const (1-c)) ((Lp.memLp u).integrable (by norm_num)) hl
    simpa using lt_of_lt_of_le (show 0 < (∫ _ : Ω, 1-c ∂P) by simpa using sub_pos.mpr hc') h
  · intro x hx
    have h := ho x hx
    rw [L2.inner_def] at h
    simpa [RCLike.inner_apply,mul_comm] using h


lemma normalise (u : Lp ℝ 2 P) (hp : ∀ᵐ ω ∂P, 0 < u ω) (hi : 0 < ∫ ω, u ω ∂P) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      (∀ f : Ω → ℝ, MemLp f 2 P → Integrable f Q) ∧
      ∀ f : Ω → ℝ, (∫ ω, f ω ∂Q) = (∫ ω, u ω ∂P)⁻¹ * ∫ ω, u ω * f ω ∂P := by
  let c := (∫ ω, u ω ∂P)⁻¹
  have hc : 0 < c := inv_pos.mpr hi
  let D : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (c * u ω)
  have hm : AEMeasurable D P :=
    (aemeasurable_const.mul (Lp.memLp u).aestronglyMeasurable.aemeasurable).ennreal_ofReal
  have hf : ∀ᵐ ω ∂P, D ω < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : ∀ᵐ ω ∂P, (D ω).toReal = c * u ω :=
    hp.mono fun _ h => ENNReal.toReal_ofReal (mul_pos hc h).le
  refine ⟨P.withDensity D, ?_, withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous' hm (hp.mono fun _ h =>
      (ENNReal.ofReal_pos.mpr (mul_pos hc h)).ne'),?_,?_⟩
  · constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h := ((Lp.memLp u).integrable (by norm_num)).const_mul c
    change (∫⁻ ω, ENNReal.ofReal (c * u ω) ∂P) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal h (hp.mono fun _ hx => (mul_pos hc hx).le),
      integral_const_mul]
    simp [c,hi.ne']
  · intro f h
    rw [integrable_withDensity_iff_integrable_smul₀' hm hf]
    apply (((Lp.memLp u).integrable_mul h).const_mul c).congr
    filter_upwards [he] with ω hw
    simp only [Pi.mul_apply,hw,smul_eq_mul,mul_assoc]
  · intro f
    rw [integral_withDensity_eq_integral_toReal_smul₀ hm hf, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he] with ω hw
    simp [hw,smul_eq_mul,c,mul_assoc]

end
end OMAProof_mo_499634

open OMA.S_mo_499634 OMAProof_mo_499634 MeasureTheory Set Filter
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_499634.main := by
  intro Ω m d P hP X R
  constructor
  · intro Q hPQ hQP
    refine ⟨⟨fun h => ?_,fun h => ?_⟩,fun h => ?_⟩
    · filter_upwards [hPQ.ae_le h] with ω hω j
      exact (mul_eq_zero.mp (hω j)).resolve_right (Real.exp_pos _).ne'
    · filter_upwards [hQP.ae_le h] with ω hω j
      simp [price,hω]
    · filter_upwards [h] with ω hω j t
      simp [price,hω]
  intro F G _ ha h2 hcov hb
  obtain ⟨u,hp,hi,ho⟩ := separate P G hb
  obtain ⟨Q,hQ,hQP,hPQ,hint,he⟩ := normalise P u hp hi
  refine ⟨Q,hQ,hQP,hPQ,fun j => ?_⟩
  let S := price X R j
  have hI (t) : Integrable (S t) Q := hint _ (h2 j t)
  have eq (s t : ℝ≥0) (hst : s ≤ t) (E : Set Ω) (hE : MeasurableSet[F s] E) :
      (∫ ω in E, S s ω ∂Q) = ∫ ω in E, S t ω ∂Q := by
    obtain ⟨g,hg,hg'⟩ := hcov j s t hst E hE
    have hz : (∫ ω, u ω * E.indicator (fun x => S t x - S s x) ω ∂P) = 0 := by
      rw [← ho g hg]
      exact integral_congr_ae (hg'.mono fun ω hw => congrArg (u ω * ·) hw.symm)
    have hm : MeasurableSet E := F.le s _ hE
    have hz' := he (E.indicator (fun x => S t x - S s x))
    rw [hz,mul_zero,integral_indicator hm,
      integral_sub (hI t).integrableOn (hI s).integrableOn] at hz'
    exact (sub_eq_zero.mp hz').symm
  rw [martingale_iff]
  refine ⟨?_,submartingale_of_setIntegral_le (ha j) hI (fun s t hst E hE => (eq s t hst E hE).le)⟩
  have hn : Submartingale (-S) F Q := by
    refine submartingale_of_setIntegral_le (ha j).neg (fun t => (hI t).neg) ?_
    intro s t hst E hE
    change (∫ ω in E, -S s ω ∂Q) ≤ ∫ ω in E, -S t ω ∂Q
    rw [integral_neg,integral_neg,eq s t hst E hE]
  simpa [S] using hn.neg
