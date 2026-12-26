import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro p hp _ hsq _ _ _ _ hcard _
  exfalso
  have hne : p - 2 ≠ 0 := by
    rintro h
    rw [h] at hsq
    exact not_squarefree_zero hsq
  have hsub : (p - 2).primeFactors ⊆ (Finset.range 299).filter Nat.Prime := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hq.1⟩
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hq.2.1
    omega
  have h1 := Finset.card_le_card hsub
  have h2 : ((Finset.range 299).filter Nat.Prime).card = 62 := by decide +kernel
  omega
