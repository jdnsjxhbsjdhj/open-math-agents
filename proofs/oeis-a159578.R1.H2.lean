import OMAReductions.R_oeis_a159578_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27e49af5d5533844ff8ac2ad2115b78a694ce4c8/proofs/oeis-a159578.R1.H2.lean
open OMA.S_oeis_a159578

theorem OMA.solution : OMA.R_oeis_a159578_R1.H2 := by
  intro k _ hs h
  have m := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have E := Finset.prod_image (f := id) (s := Finset.range k) m.injective.injOn
  dsimp only [id] at E
  rw [primeProduct, ← E, ← Nat.prod_primeFactors_of_squarefree hs]
  refine Finset.prod_dvd_prod_of_subset _ _ id ?_
  intro p hp
  obtain ⟨q,d,_⟩ := Nat.mem_primeFactors.mp hp
  have e := Nat.nth_count q
  refine Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (m.lt_iff_lt.mp ?_), e⟩
  rw [e]
  exact h p q d
