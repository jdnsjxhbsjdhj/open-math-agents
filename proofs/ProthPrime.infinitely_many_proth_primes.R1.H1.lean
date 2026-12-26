import OMAReductions.R_ProthPrime_infinitely_many_proth_primes_R1
import Mathlib

-- Step ProthPrime.infinitely_many_proth_primes.R1.H1: hypothesis H1 of reduction ProthPrime.infinitely_many_proth_primes.R1
-- Credit: @muhuuh
-- If the set S were finite, every S ∩ [0, N) would have at most #S elements, contradicting the
-- hypothesis at m = #S + 1.

theorem OMA.solution : OMA.R_ProthPrime_infinitely_many_proth_primes_R1.H1 := by
  intro h
  by_contra! hf
  obtain ⟨N, hN⟩ := h (hf.toFinset.card + 1)
  have := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hf
  simp only [Set.ncard_eq_toFinset_card _ hf] at *
  omega
