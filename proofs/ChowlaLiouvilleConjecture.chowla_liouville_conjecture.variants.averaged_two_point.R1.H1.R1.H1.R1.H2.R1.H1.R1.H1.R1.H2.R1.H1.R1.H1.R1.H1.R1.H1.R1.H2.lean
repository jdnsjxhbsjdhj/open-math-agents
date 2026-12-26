import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

open Finset

theorem endpoint (c : ℕ → ℝ) (hc0 : ∀ p : ℕ, 0 ≤ c p) (hc2 : ∀ p : ℕ, c p ≤ 2) (K : ℕ) :
    ∑ p ∈ (Finset.Icc 1 K).filter Nat.Prime, c p ≤
      (∑ p ∈ (Finset.Icc 1 (K - 1)).filter Nat.Prime, c p) + 2 := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp
  · have hsub : (Finset.Icc 1 K).filter Nat.Prime ⊆
        insert K ((Finset.Icc 1 (K - 1)).filter Nat.Prime) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      by_cases hpK : p = K
      · exact Or.inl hpK
      · exact Or.inr ⟨⟨hp.1.1, by omega⟩, hp.2⟩
    have hnot : K ∉ (Finset.Icc 1 (K - 1)).filter Nat.Prime := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      omega
    calc ∑ p ∈ (Finset.Icc 1 K).filter Nat.Prime, c p
        ≤ ∑ p ∈ insert K ((Finset.Icc 1 (K - 1)).filter Nat.Prime), c p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hc0 p)
      _ = c K + ∑ p ∈ (Finset.Icc 1 (K - 1)).filter Nat.Prime, c p := Finset.sum_insert hnot
      _ ≤ _ := by linarith [hc2 K]

end OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.endpoint
