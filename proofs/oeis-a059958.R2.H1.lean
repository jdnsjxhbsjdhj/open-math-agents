import OMAReductions.R_oeis_a059958_R2
import Mathlib

-- Proof of oeis-a059958.R2.H1
-- Credit: @justinehler

theorem OMA.solution : OMA.R_oeis_a059958_R2.H1 := by
  intro n
  obtain ⟨s, hs_sub, hs_card⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq n
  have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hs_sub (Finset.mem_coe.mpr hp)
  refine ⟨∏ p ∈ s, p, Finset.one_le_prod' fun p hp => (hs_prime p hp).pos, ?_⟩
  rw [Nat.primeFactors_prod hs_prime, hs_card]
  omega
