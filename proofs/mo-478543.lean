import OMAStatements.S_mo_478543

open MeasureTheory Set Filter OMA.S_mo_478543
open scoped ENNReal Topology

namespace OMA.DisproofHelper

private lemma support_dirac_real (x : ℝ) : (Measure.dirac x).support = Icc x x := by
  rw [Icc_self]
  ext y
  rw [Measure.mem_support_iff_forall, mem_singleton_iff]
  constructor
  · intro hy
    by_contra hne
    have hU : {x}ᶜ ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds hne
    have hpos := hy {x}ᶜ hU
    simp at hpos
  · intro h U hU
    subst y
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact zero_lt_one

private def draws (n : ℕ) : Sample n := fun _ => (0, 1)

private lemma sample_mass (n : ℕ) :
    sampleLaw n (Measure.dirac 0) (Measure.dirac 1) {draws n} = 1 := by
  simp [sampleLaw, Measure.dirac_prod_dirac, Measure.pi_singleton, draws]

private lemma optimalCost_dirac :
    optimalCost 2 (Measure.dirac 0) (Measure.dirac 1) = 1 := by
  unfold optimalCost
  have hset : {v | ∃ π : Measure (ℝ × ℝ),
      IsCoupling (Measure.dirac 0) (Measure.dirac 1) π ∧
      v = ∫ p, cost 2 p.1 p.2 ∂π} = {1} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨π, ⟨h1, h2⟩, rfl⟩
      haveI : IsProbabilityMeasure (π.map Prod.fst) := by rw [h1]; infer_instance
      haveI : IsProbabilityMeasure π := Measure.isProbabilityMeasure_of_map Prod.fst
      have hr : ∀ᵐ p ∂π, p.1 = 0 := by
        apply ae_of_ae_map (p := fun x => x = 0) measurable_fst.aemeasurable
        rw [h1, ae_dirac_eq]
        exact eventually_pure.mpr rfl
      have hb : ∀ᵐ p ∂π, p.2 = 1 := by
        apply ae_of_ae_map (p := fun x => x = 1) measurable_snd.aemeasurable
        rw [h2, ae_dirac_eq]
        exact eventually_pure.mpr rfl
      calc
        (∫ p, cost 2 p.1 p.2 ∂π) = ∫ _p, (1 : ℝ) ∂π := by
          apply integral_congr_ae
          filter_upwards [hr, hb] with p hp hq
          simp [hp, hq, cost]
        _ = 1 := by simp
    · rintro rfl
      refine ⟨Measure.dirac (0, 1), ⟨?_, ?_⟩, ?_⟩
      · exact Measure.map_dirac' measurable_fst (0, 1)
      · exact Measure.map_dirac' measurable_snd (0, 1)
      · simp [cost]
  rw [hset, csInf_singleton]

private lemma meanCost_draws (n : ℕ) : meanCost 2 (draws n) (Equiv.refl _) = 1 := by
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [meanCost, draws, cost, div_self h]

end OMA.DisproofHelper

open OMA.DisproofHelper

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478543.main) := by
  intro hmain
  have hdisj : Disjoint (Icc (0 : ℝ) 0) (Icc (1 : ℝ) 1) := by
    rw [Set.disjoint_iff]
    intro x ⟨hx0, hx1⟩
    linarith [hx0.2, hx1.1]
  have hgreedy : ∀ n, ∀ᵐ s ∂sampleLaw n (Measure.dirac 0) (Measure.dirac 1),
      IsGreedy 2 s (Equiv.refl _) := by
    intro n
    have hm := sample_mass n
    unfold sampleLaw at hm ⊢
    have hae := (mem_ae_iff.trans (prob_compl_eq_zero_iff (measurableSet_singleton (draws n)))).mpr hm
    filter_upwards [hae] with s hs
    have he : s = draws n := hs
    rw [he]
    intro i j _
    exact le_rfl
  obtain ⟨L, hL, hlim⟩ := hmain 2 (by norm_num) 0 0 1 1 (Measure.dirac 0) (Measure.dirac 1)
    (support_dirac_real 0) (support_dirac_real 1) hdisj
    (fun _ _ => Equiv.refl _) (fun _ _ => measurable_const) hgreedy
  have hpos := abs_pos.mpr hL
  have htend := hlim (|L| / 2) (half_pos hpos)
  have hconst : ∀ n : ℕ, sampleLaw n (Measure.dirac 0) (Measure.dirac 1)
      {s | |L| / 2 < abs (abs (meanCost 2 s (Equiv.refl _) -
        optimalCost 2 (Measure.dirac 0) (Measure.dirac 1)) - L)} = 1 := by
    intro n
    refine le_antisymm (by unfold sampleLaw; exact prob_le_one) ?_
    calc
      (1 : ℝ≥0∞) = _ := (sample_mass n).symm
      _ ≤ _ := by
        apply measure_mono
        apply singleton_subset_iff.mpr
        simpa only [Set.mem_ofPred_eq, meanCost_draws, optimalCost_dirac, sub_self,
          abs_zero, zero_sub, abs_neg] using half_lt_self hpos
  simp_rw [hconst] at htend
  exact one_ne_zero (tendsto_const_nhds_iff.mp htend)
