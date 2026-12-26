import OMAReductions.R_oeis_a338790_R1_H2_R2_H2_R1_H2_R1

private theorem fewFactors :
    (List.range' 1 300).all (fun n => decide (n.primeFactors.card < 5)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a338790_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n hn hmax _ _ hcard
  have h := List.all_eq_true.mp fewFactors n (by rw [List.mem_range'_1]; omega)
  exact (not_lt_of_ge hcard (of_decide_eq_true h)).elim
