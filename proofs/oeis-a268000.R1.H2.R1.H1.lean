import OMAReductions.R_oeis_a268000_R1_H2_R1

-- The finite divisor test suffices without either oddness or squarefreeness.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check_divisors : ∀ k : Fin 303, 2 ≤ k.val →
    (∀ p ∈ k.val.primeFactors, (p - 1) ∣ (k.val - 1) ∧ p ∣ k.val / p - 1) → k.val.Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a268000_R1_H2_R1.H1 := by
  intro k hlo hhi _ _ h
  exact check_divisors ⟨k, by omega⟩ hlo h
