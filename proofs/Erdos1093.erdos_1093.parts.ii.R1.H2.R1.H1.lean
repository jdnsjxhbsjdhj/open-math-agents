import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R1
import Mathlib

open OMA.R_Erdos1093_erdos_1093_parts_ii_R1 in
theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  apply (Set.finite_lt_nat K).subset
  rintro k ⟨n, hn, hd, hC⟩
  simp only [Set.mem_setOf_eq]
  by_contra! hkK
  have h3 := (Nat.pow_le_pow_right (by omega) hd).trans (pow_deficiency_le hn hC)
  unfold Erdos1093.deficiency at hd
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 3 ≤ _ from hd)
  have mem i := Finset.mem_filter.1 (hts (Finset.orderEmbOfFin_mem t htc i))
  have sm : ∀ i : Fin 3, ∀ p : ℕ, p.Prime → p ∣ n - t.orderEmbOfFin htc i → p ≤ k := by
    intro i p hp hpd
    have := (Nat.mem_smoothNumbers'.1 (mem i).2) p hp hpd
    omega
  have lt2 := Finset.mem_range.1 (mem 2).1
  exact hK k hkK n hn h3 hC _ _ _ ((t.orderEmbOfFin htc).strictMono (by decide))
    ((t.orderEmbOfFin htc).strictMono (by decide)) lt2 ⟨sm 0, sm 1, sm 2⟩
