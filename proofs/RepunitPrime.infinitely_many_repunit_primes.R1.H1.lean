import OMAReductions.R_RepunitPrime_infinitely_many_repunit_primes_R1
import Mathlib

-- Step RepunitPrime.infinitely_many_repunit_primes.R1.H1: hypothesis H1 of reduction RepunitPrime.infinitely_many_repunit_primes.R1
-- Credit: @muhuuh
-- If the set S were finite, every S ∩ [0, N) would have at most #S elements, contradicting the
-- hypothesis at m = #S + 1.

theorem OMA.solution : OMA.R_RepunitPrime_infinitely_many_repunit_primes_R1.H1 := by
  intro h
  by_contra! hs
  obtain ⟨N, hN⟩ := h (hs.toFinset.card + 1)
  have hle := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hs
  rw [Set.ncard_eq_toFinset_card _ hs] at hle
  omega
