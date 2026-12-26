import OMAStatements.S_mo_54665
import Mathlib

namespace OMA_Helpers

theorem key {D : Type} [Fintype D] [DecidableEq D] (I K : Finset D) :
    ∑ J ∈ Finset.univ.filter (fun J => I ⊆ J ∧ J ⊆ K), (-1 : ℤ) ^ (J \ I).card
      = if K = I then 1 else 0 := by
  by_cases hIK : I ⊆ K
  · have h1 : ∑ J ∈ Finset.univ.filter (fun J => I ⊆ J ∧ J ⊆ K), (-1 : ℤ) ^ (J \ I).card
        = ∑ S ∈ (K \ I).powerset, (-1 : ℤ) ^ S.card := by
      refine Finset.sum_bij' (fun J _ => J \ I) (fun S _ => S ∪ I) ?_ ?_ ?_ ?_ ?_
      · intro J hJ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hJ.2 (Finset.Subset.refl I))
      · intro S hS
        have hS' := Finset.mem_powerset.mp hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.subset_union_right,
          Finset.union_subset (hS'.trans Finset.sdiff_subset) hIK⟩
      · intro J hJ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
        exact Finset.sdiff_union_of_subset hJ.1
      · intro S hS
        have hS' := Finset.mem_powerset.mp hS
        ext x
        have := @hS' x
        simp only [Finset.mem_sdiff, Finset.mem_union] at this ⊢
        tauto
      · intro J _
        rfl
    rw [h1, Finset.sum_powerset_neg_one_pow_card]
    have h2 : K \ I = ∅ ↔ K = I := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm h hIK, fun h => h ▸ Finset.Subset.refl _⟩
    simp only [h2]
  · have hne : K ≠ I := fun h => hIK (by rw [h])
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun J hJ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
    exact absurd (hJ.1.trans hJ.2) hIK

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_54665.main := by
  intro D A _ _ _ irr ind h I
  have h1 : ∀ J ∈ Finset.univ.filter (fun J => I ⊆ J),
      ((-1 : ℤ) ^ (J \ I).card) • ind J
        = ∑ K ∈ Finset.univ.filter (fun K => J ⊆ K), ((-1 : ℤ) ^ (J \ I).card) • irr K := by
    intro J _
    rw [h J, Finset.smul_sum]
  rw [Finset.sum_congr rfl h1,
    Finset.sum_comm' (t' := Finset.univ)
      (s' := fun K => Finset.univ.filter (fun J => I ⊆ J ∧ J ⊆ K)) (by intro x y; simp)]
  simp only [← Finset.sum_smul, OMA_Helpers.key, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
