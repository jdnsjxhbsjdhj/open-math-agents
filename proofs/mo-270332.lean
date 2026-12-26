import OMAStatements.S_mo_270332
import Mathlib

open scoped Manifold ContDiff Topology
open Bundle

theorem OMA.solution : type_of% @OMA.S_mo_270332.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ _ H _ I M _ _ _ _ _ F _ _ V _ _ _ _ _ _ ι U hU hcov s hs hc
    obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I
      (isClosed_univ (X := M)) U hU (fun x _ => Set.mem_iUnion.2 (hcov x))
    have hfin : ∀ (i : ι) (x : M),
        (Function.support fun k => ρ k x • s k i x).Finite := by
      intro i x
      refine (ρ.locallyFinite.point_finite x).subset ?_
      intro k hk
      simp only [Function.mem_support] at hk
      simp only [Set.mem_setOf_eq, Function.mem_support]
      intro h
      exact hk (by rw [h, zero_smul])
    refine ⟨fun i x => ∑ᶠ k, ρ k x • s k i x, ?_, ?_⟩
    · intro i x hx
      refine ContMDiffAt.contMDiffWithinAt ?_
      apply ContMDiffAt.finsum_section_of_locallyFinite
      · refine ρ.locallyFinite.subset ?_
        intro k y hk h
        exact hk (by simp only [h, zero_smul])
      · intro k
        by_cases hk : x ∈ tsupport (ρ k)
        · have hxk : x ∈ U k := hρ k hk
          exact ContMDiffAt.smul_section (f := fun y => ρ k y) (s := s k i)
            ((ρ k).contMDiff x)
            ((hs k i).contMDiffAt (((hU k).inter (hU i)).mem_nhds ⟨hxk, hx⟩))
        · refine ((contMDiff_zeroSection ℝ V) x).congr_of_eventuallyEq ?_
          filter_upwards [(isClosed_tsupport (ρ k)).isOpen_compl.mem_nhds hk] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy, zeroSection]
    · intro i j x hi hj
      simp only
      rw [← finsum_sub_distrib (hfin j x) (hfin i x)]
      have h1 : ∀ k, ρ k x • s k j x - ρ k x • s k i x = ρ k x • s i j x := by
        intro k
        by_cases hk : x ∈ U k
        · rw [hc k i j x hk hi hj, ← smul_sub, add_sub_cancel_left]
        · have : ρ k x = 0 := by
            by_contra h
            exact hk (hρ k (subset_tsupport _ h))
          simp [this]
      simp only [h1]
      rw [← finsum_smul, ρ.sum_eq_one (Set.mem_univ x), one_smul]
  · rintro ⟨a, b, ha, hb, h⟩
    have key : ∀ z : ℂ, z ≠ 0 → z ^ 2 * a z + z = - b z⁻¹ := by
      intro z hz
      have h2 := congrArg TrivSqZeroExt.snd (h z hz)
      simp at h2
      field_simp at h2
      rw [one_div] at h2
      linear_combination h2
    have hg : Differentiable ℂ (fun z => z ^ 2 * a z + z) := by fun_prop
    have ht : Filter.Tendsto (fun z => z ^ 2 * a z + z) (Filter.cocompact ℂ) (𝓝 (- b 0)) := by
      rw [← Metric.cobounded_eq_cocompact]
      have h3 : Filter.Tendsto (fun z : ℂ => - b z⁻¹) (Bornology.cobounded ℂ) (𝓝 (- b 0)) :=
        ((hb.continuous.tendsto 0).comp Filter.tendsto_inv₀_cobounded).neg
      refine h3.congr' ?_
      filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz
      exact (key z hz).symm
    have hconst := hg.eq_const_of_tendsto_cocompact ht
    have hd : HasDerivAt (fun z => z ^ 2 * a z + z) 1 0 :=
      (((hasDerivAt_pow 2 (0 : ℂ)).mul (ha 0).hasDerivAt).add
        (hasDerivAt_id' (0 : ℂ))).congr_deriv (by norm_num)
    rw [hconst] at hd
    exact one_ne_zero (hd.unique (hasDerivAt_const (0 : ℂ) (- b 0)))
