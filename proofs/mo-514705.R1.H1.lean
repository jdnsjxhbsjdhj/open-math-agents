import OMAReductions.R_mo_514705_R1
import Mathlib
open Finset

-- Credit: @LordMike

theorem OMA.solution : OMA.R_mo_514705_R1.H1 := by
  intro n m 𝓕 x k g j l
  have a : ∀ A : Finset (Fin n), 0 ≤ ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i :=
    fun A => sum_nonneg (fun B _ => prod_nonneg (fun i _ => j i))
  have b : ∑ A ∈ 𝓕.filter (fun A => k ∉ A), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i
      = ∑ A ∈ 𝓕.filter (fun A => k ∉ A),
          ∑ B ∈ ((insert k A).erase k).powersetCard m, ∏ i ∈ B, x i := by
    apply sum_congr rfl
    intro A hA
    rw [mem_filter] at hA
    rw [erase_insert hA.2]
  have c : ∀ A ∈ 𝓕.filter (fun A => k ∉ A), ∀ A' ∈ 𝓕.filter (fun A => k ∉ A),
      insert k A = insert k A' → A = A' := by
    intro A hA A' hA' h
    simpa only [erase_insert (mem_filter.mp hA).2, erase_insert (mem_filter.mp hA').2] using
      congrArg (fun s => erase s k) h
  have d : (𝓕.filter (fun A => k ∉ A)).image (fun A => insert k A)
      ⊆ 𝓕.filter (fun A => k ∈ A) := by
    intro A' hA'
    rw [mem_image] at hA'
    obtain ⟨A, p, rfl⟩ := hA'
    rw [mem_filter] at p
    rw [mem_filter]
    refine ⟨?_, mem_insert_self k A⟩
    simpa only [insert_eq] using g {k} l A p.1
  have e : ∑ A ∈ (𝓕.filter (fun A => k ∉ A)).image (fun A => insert k A),
        ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i
      = ∑ A ∈ 𝓕.filter (fun A => k ∉ A),
          ∑ B ∈ ((insert k A).erase k).powersetCard m, ∏ i ∈ B, x i := by
    rw [sum_image (fun A hA A' hA' h => c A hA A' hA' h)]
  have f := sum_le_sum_of_subset_of_nonneg d (fun A _ _ => a A)
  rw [b, ← e]
  exact f
