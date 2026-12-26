import OMAReductions.R_Erdos1154_erdos_1154_parts_i_R1_H2_R1

namespace OMA.R_Erdos1154_erdos_1154_parts_i_R1_H2_R1_H2_R1

open Set MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

private theorem codes :
    ∃ decode : Set ℕ → Set ℝ, ∀ G : Set ℝ, IsGδ G → ∃ s, decode s = G := by
  let B := countableBasis ℝ
  letI : Countable B := (countable_countableBasis ℝ).to_subtype
  obtain ⟨f, hf⟩ := exists_injective_nat (ℕ × B)
  refine ⟨fun s => ⋂ n : ℕ, ⋃ b : B, ⋃ (_ : f (n,b) ∈ s), b.val, ?_⟩
  intro G hG
  obtain ⟨U, ho, rfl⟩ := hG.eq_iInter_nat
  refine ⟨f '' {p : ℕ × B | p.2.val ⊆ U p.1}, ?_⟩
  apply iInter_congr
  intro n
  apply Subset.antisymm
  · refine iUnion_subset fun b => iUnion_subset fun h => ?_
    exact (hf.mem_set_image.mp h : (n,b) ∈ {p : ℕ × B | p.2.val ⊆ U p.1})
  · intro y hy
    obtain ⟨b, hb, hyb, hbu⟩ :=
      (isBasis_countableBasis ℝ).exists_subset_of_mem_open hy (ho n)
    exact mem_iUnion.mpr ⟨⟨b,hb⟩, mem_iUnion.mpr ⟨mem_image_of_mem f
      (show (n, (⟨b,hb⟩ : B)) ∈ {p : ℕ × B | p.2.val ⊆ U p.1} from hbu), hyb⟩⟩

/-- Null sets for a fixed Hausdorff measure have null Gδ hulls. -/
def H1 : Prop :=
  ∀ (d : ℝ≥0) (E : Set ℝ), Measure.hausdorffMeasure d E = 0 →
    ∃ G : Set ℝ, E ⊆ G ∧ IsGδ G ∧ Measure.hausdorffMeasure d G = 0

/-- The continuum hypothesis in enumeration form. -/
def H2 : Prop :=
  ∃ (ι : Type) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (c : ι → Set ℕ),
    (∀ i : ι, (Iio i).Countable) ∧ Function.Surjective c

theorem main : H1 → H2 → OMA.R_Erdos1154_erdos_1154_parts_i_R1_H2_R1.H2 := by
  classical
  intro hull enum x hx _
  obtain ⟨ι, lo, wf, c, hc, hs⟩ := enum
  obtain ⟨decode, hd⟩ := codes
  let F (i : ι) := decode (c i)
  refine ⟨ι, lo, wf, fun i => if dimH (F i) < ENNReal.ofReal x then F i else ∅,
    hc, ?_, ?_⟩
  · intro i
    by_cases h : dimH (F i) < ENNReal.ofReal x
    · simpa only [if_pos h] using h
    · simp only [if_neg h, dimH_empty]
      exact ENNReal.ofReal_pos.mpr hx
  · intro E hE
    obtain ⟨r, hr, hrx⟩ := exists_between hE
    have heq := ENNReal.coe_toNNReal (hrx.ne_top)
    obtain ⟨G, hEG, hG, hz⟩ := hull r.toNNReal E
      (hausdorffMeasure_of_dimH_lt (by rwa [heq]))
    obtain ⟨s, hsg⟩ := hd G hG
    obtain ⟨i, hi⟩ := hs s
    have hiG : F i = G := by simp only [F, hi, hsg]
    have hg : dimH G < ENNReal.ofReal x :=
      (dimH_le_of_hausdorffMeasure_ne_top (hz.trans_ne ENNReal.zero_ne_top)).trans_lt
        (by rwa [heq])
    exact ⟨i, by simpa only [hiG, if_pos hg] using hEG⟩

end OMA.R_Erdos1154_erdos_1154_parts_i_R1_H2_R1_H2_R1
