import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1
import Mathlib

/-! Count the retained clusters with many neighbors of a given host vertex. -/

-- Credit: @bigdegenenergy

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H2

open OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1

private theorem links : H2 := by
  intro d δ n r m H instH V hd hδ hδmax hr hm hlarge hdis hsize hcov hdeg x
  classical
  let C : Finset (Fin n) := Finset.univ.biUnion V
  let X : Finset (Fin n) := Finset.univ \ C
  let W (i : Fin r) := (V i).filter (H.Adj x)
  let J : Finset (Fin r) := Finset.univ.filter fun i => d * (m : ℝ) ≤ ((W i).card : ℝ)
  have hC : C.card = r * m := by
    have hpair : (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint V :=
      fun _ _ _ _ hij => hdis hij
    dsimp only [C]
    rw [Finset.card_biUnion hpair]
    simp [hsize]
  have hCr : (C.card : ℝ) = (r : ℝ) * (m : ℝ) := by exact_mod_cast hC
  have hX : (X.card : ℝ) + (r : ℝ) * (m : ℝ) = (n : ℝ) := by
    have hpartition : X.card + C.card = n := by
      have hle : C.card ≤ n := (Finset.card_le_univ C).trans_eq (Fintype.card_fin n)
      simp only [X, Finset.card_sdiff_of_subset (Finset.subset_univ C),
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [← hCr, ← Nat.cast_add, hpartition]
  have hcovered : (r : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    linarith only [hX, (Nat.cast_nonneg X.card : (0 : ℝ) ≤ X.card)]
  have hXle : (X.card : ℝ) ≤ δ * (n : ℝ) := by linarith only [hX, hcov]
  have hNbrs : H.neighborFinset x ⊆ X ∪ Finset.univ.biUnion W := by
    intro y hy
    have hyadj := (SimpleGraph.mem_neighborFinset H x y).mp hy
    by_cases hyC : y ∈ C
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hyC
      exact Finset.mem_union_right X
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hi, hyadj⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyC⟩)
  have hcountNat : H.degree x ≤ X.card + ∑ i : Fin r, (W i).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hNbrs).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hcount : (H.degree x : ℝ) ≤ (X.card : ℝ) + ∑ i : Fin r, ((W i).card : ℝ) := by
    exact_mod_cast hcountNat
  have hsumJ : (∑ i : Fin r, if i ∈ J then (m : ℝ) else 0) = (J.card : ℝ) * (m : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  have hsum : (∑ i : Fin r, ((W i).card : ℝ)) ≤
      (J.card : ℝ) * (m : ℝ) + (r : ℝ) * (d * (m : ℝ)) := by
    calc
      (∑ i : Fin r, ((W i).card : ℝ)) ≤
          ∑ i : Fin r, ((if i ∈ J then (m : ℝ) else 0) + d * (m : ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ J
        · have hwi : ((W i).card : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans_eq (hsize i)
          rw [if_pos hi]
          exact hwi.trans (le_add_of_nonneg_right (mul_nonneg hd (Nat.cast_nonneg m)))
        · have hwi : ¬ d * (m : ℝ) ≤ ((W i).card : ℝ) := by
            simpa only [J, Finset.mem_filter, Finset.mem_univ, true_and] using hi
          rw [if_neg hi, zero_add]
          exact le_of_lt (lt_of_not_ge hwi)
      _ = _ := by rw [Finset.sum_add_distrib, hsumJ]; simp
  have hmin : 3 * (n : ℝ) ≤ 4 * (H.degree x : ℝ) + 1 := by exact_mod_cast hdeg x
  have hcoeff : 0 ≤ 3 / 4 - δ := by linarith only [hδmax]
  have hmin' := mul_le_mul_of_nonneg_left hcovered hcoeff
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hbuffer := mul_le_mul_of_nonneg_right hrR (mul_nonneg hδ.le (Nat.cast_nonneg m))
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨J, (mul_le_mul_iff_right₀ hmR).mp ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩
  nlinarith only [hmin, hcount, hsum, hXle, hmin', hlarge, hbuffer]

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H2

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1.H2 :=
  OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H2.links
