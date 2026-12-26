import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R2_H2_R1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem only_candidate : ∀ i : Fin 406, 105 ≤ i.val → i.val % 2 = 1 →
    ¬ 3 ∣ i.val → 3 ≤ i.val.primeFactors.card → i.val = 385 := by
  decide +kernel

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R2_H2_R1.H1 := by
  intro n hn hmax hodd hthree _ hcard _ hgiuga
  have he : n = 385 := only_candidate ⟨n, by omega⟩ hn (Nat.odd_iff.mp hodd) hthree hcard
  subst n
  -- 385 / 5 = 77, but 5 does not divide 76.
  exact (by decide : ¬ 5 ∣ 385 / 5 - 1) (hgiuga 5 (Nat.mem_primeFactors.mpr (by decide)))
