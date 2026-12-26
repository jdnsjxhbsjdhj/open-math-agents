import OMAReductions.R_oeis_a309268_R1_H2_R1_H2_R1
import Mathlib

-- Only 210 has four distinct prime factors in this range, and 11^209 ≡ 191 mod 210.
theorem OMA.solution : OMA.R_oeis_a309268_R1_H2_R1_H2_R1.H1 := by
  intro m hm hc hcard
  have only : ∀ n : Fin 301, 4 ≤ n.val.primeFactors.card → n.val = 210 := by
    decide +kernel
  have heq : m = 210 := only ⟨m, by omega⟩ hcard
  subst m
  have h := hc.2.2 11 (by decide)
  exact (by decide : ¬ (11 ^ (210 - 1) ≡ 1 [MOD 210])) h |>.elim
