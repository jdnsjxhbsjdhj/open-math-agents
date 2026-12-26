import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1_H2_R1.H2 := by
  intro j hj
  have sub : j.properDivisors ⊆ Finset.Ioc 0 (j / 2) := by
    intro d hd
    refine Finset.mem_Ioc.mpr ⟨Nat.pos_of_mem_properDivisors hd, ?_⟩
    obtain ⟨k, hk, he⟩ := (Nat.mem_properDivisors_iff_exists hj.ne').mp hd
    have h : d * 2 ≤ d * k := Nat.mul_le_mul_left d hk
    omega
  simpa using Finset.card_le_card sub
