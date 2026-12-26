import OMAReductions.R_oeis_a379724_R1_H1_R1_H2_R1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem no_candidate : ∀ k : Fin 303, 3 ≤ k.val.primeFactors.card →
    OMA.S_oeis_a379724.sigma k.val ≠ 2 * k.val - 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a379724_R1_H1_R1_H2_R1.H1 := by
  intro k _ hmax hcard heq
  exact (no_candidate ⟨k, by omega⟩ hcard heq).elim
