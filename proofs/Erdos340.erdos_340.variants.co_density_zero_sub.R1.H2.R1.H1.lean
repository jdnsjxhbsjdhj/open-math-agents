import OMAReductions.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1_H2_R1.H1 := by
  have mem (i n : ℕ) (h : i ≤ n) : greedySidon i ∈ (greedySidon.aux n).1.val := by
    induction h with
    | refl =>
      cases i with
      | zero => exact mem_singleton_self _
      | succ i => exact mem_union_right _ (mem_singleton_self _)
    | step _ ih => exact mem_union_left _ ih
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
  let n := i + j + k + l
  exact (greedySidon.aux n).1.property
    _ (mem i n (by unfold n; omega)) _ (mem j n (by unfold n; omega))
    _ (mem k n (by unfold n; omega)) _ (mem l n (by unfold n; omega))
