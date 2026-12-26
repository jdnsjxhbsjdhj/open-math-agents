import OMAReductions.R_oeis_a309132_R2_H2_R1

-- Even without squarefreeness, every composite in the interval fails at a prime divisor.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check_divisors : ∀ n : Fin 302, 1 < n.val → ¬ n.val.Prime →
    ¬ ∀ p ∈ n.val.primeFactors, (p - 1) ∣ (n.val - 1) ∧ p ∣ (n.val / p - 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a309132_R2_H2_R1.H1 := by
  intro n hn hmax hcomp _ h
  apply check_divisors ⟨n, by omega⟩ hn hcomp
  intro p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  exact h p hprime hdvd
