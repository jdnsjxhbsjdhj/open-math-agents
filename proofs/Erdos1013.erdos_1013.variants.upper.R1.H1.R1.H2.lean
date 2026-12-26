import OMAReductions.R_Erdos1013_erdos_1013_variants_upper_R1_H1_R1

/-! Shorter proof (the first solve keeps its credit). Every colour class of a proper colouring
is a clique of the complement, so it has fewer than k vertices; the c classes cover all n. -/

open Finset in
theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_variants_upper_R1_H1_R1.H2 := by
  rintro n k c G hfree ⟨C⟩
  rw [mul_comm]
  simpa using card_le_mul_card_image_of_maps_to (s := univ) (t := univ) (f := C) (by simp) k
    fun i _ => by
      by_contra! h
      obtain ⟨t, hts, htc⟩ := exists_subset_card_eq h.le
      exact hfree t ⟨fun u hu v hv huv => ⟨huv, fun e => C.valid e
        (by grind [Finset.subset_iff, mem_filter])⟩, htc⟩
