import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R2_H2_R1

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R3.H3.R2.H2.R1.H1
-- Shorter proof of the identical statement: port of the merged proof of Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R1.H2.R2.H2.R1.H1 on main.

import Mathlib
open Finset
namespace OMAProof90763H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R2_H2_R1.H1 := by
  intro η hη n V E hV hE hsym hcard
  have key : ∀ U : Finset ℝ², ∃ U' ⊆ U,
      ((E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)).card : ℝ) ≤
        ((E.filter (fun e => e.1 ∈ U' ∧ e.2 ∈ U')).card : ℝ) +
          η / 2 * n * ((U.card : ℝ) - U'.card) ∧
      ∀ v ∈ U', η / 4 * (n : ℝ) ≤
        (((E.filter (fun e => e.1 ∈ U' ∧ e.2 ∈ U')).filter (fun e => e.1 = v)).card : ℝ) := by
    intro U
    induction U using Finset.strongInduction with
    | H U ih =>
    by_cases hall : ∀ v ∈ U, η / 4 * (n : ℝ) ≤
        (((E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)).filter (fun e => e.1 = v)).card : ℝ)
    · exact ⟨U, subset_refl U, by simp, hall⟩
    · push Not at hall
      obtain ⟨v, hvU, hv⟩ := hall
      obtain ⟨U', hU'sub, hU'1, hU'2⟩ := ih (U.erase v) (erase_ssubset hvU)
      refine ⟨U', hU'sub.trans (erase_subset v U), ?_, hU'2⟩
      set EU := E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U) with hEU
      set D := EU.filter (fun e => e.1 = v) with hD
      set A := E.filter (fun e => e.1 ∈ U.erase v ∧ e.2 ∈ U.erase v) with hA
      have hsub : EU ⊆ A ∪ D ∪ D.image Prod.swap := by
        intro e he
        obtain ⟨heE, h1, h2⟩ := mem_filter.1 he
        by_cases hv1 : e.1 = v
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨he, hv1⟩))
        · by_cases hv2 : e.2 = v
          · apply mem_union_right
            refine mem_image.2 ⟨e.swap, mem_filter.2
              ⟨mem_filter.2 ⟨hsym e.1 e.2 heE, h2, h1⟩, hv2⟩, Prod.swap_swap e⟩
          · exact mem_union_left _ (mem_union_left _ (mem_filter.2
              ⟨heE, mem_erase.2 ⟨hv1, h1⟩, mem_erase.2 ⟨hv2, h2⟩⟩))
      have n1 := card_le_card hsub
      have n2 := card_union_le (A ∪ D) (D.image Prod.swap)
      have n3 := card_union_le A D
      have n4 : (D.image Prod.swap).card ≤ D.card := card_image_le
      have hc' : EU.card ≤ A.card + 2 * D.card := by omega
      have hc : (EU.card : ℝ) ≤ A.card + 2 * D.card := mod_cast hc'
      have hcU0 := card_erase_add_one hvU
      have hcU : ((U.erase v).card : ℝ) = U.card - 1 := by
        have : ((U.erase v).card : ℝ) + 1 = U.card := mod_cast hcU0
        linarith
      rw [hcU] at hU'1
      linarith
  obtain ⟨U', hU'V, h1, h2⟩ := key V
  refine ⟨U', hU'V, ?_⟩
  intro E'
  refine ⟨?_, h2⟩
  have hEV : E.filter (fun e => e.1 ∈ V ∧ e.2 ∈ V) = E := by
    apply filter_true_of_mem
    intro e he
    have h := mem_offDiag.1 (hE he)
    exact ⟨h.1, h.2.1⟩
  rw [hEV] at h1
  have hVn : (V.card : ℝ) ≤ n := mod_cast hV
  have hU'0 : (0 : ℝ) ≤ U'.card := by positivity
  have hm : η / 2 * n * ((V.card : ℝ) - U'.card) ≤ η / 2 * n * n :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  show (η / 2) * (n : ℝ) ^ 2 ≤ ((E.filter (fun e => e.1 ∈ U' ∧ e.2 ∈ U')).card : ℝ)
  nlinarith

end OMAProof90763H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R2_H2_R1.H1 := OMAProof90763H1.main
