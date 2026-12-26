import OMAReductions.R_Erdos386_erdos_386_variants_two_R2
import Mathlib

open Nat Finset in
theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R2.H1 := by
  intro h
  refine Filter.frequently_atTop.2 fun N => ?_
  obtain ⟨n, hn, hs, a, b, hab⟩ := h N
  let c := count Nat.Prime
  refine ⟨n, le_of_max_le_left hn, by omega, c a, c (b + 1), ?_⟩
  have hi := infinite_setOfPred_prime
  rw [choose_two_right, ← prod_primeFactors_of_squarefree hs, ← prod_image (f := fun r => r) fun i _ j _ e => nth_injective hi e]
  congr 1
  ext r
  simp only [mem_image, mem_Ico, mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, -⟩
    obtain ⟨ha, hb⟩ := (hab r hp).1 hd
    exact ⟨c r, ⟨(count_le_iff_le_nth hi).2 (by rwa [nth_count hp]), (lt_nth_iff_count_lt hi).2 (by rw [nth_count hp]; omega)⟩, nth_count hp⟩
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    rw [count_le_iff_le_nth hi] at h1
    rw [lt_nth_iff_count_lt hi] at h2
    have hp := nth_mem_of_infinite hi i
    exact ⟨hp, (hab _ hp).2 ⟨h1, by omega⟩, hs.ne_zero⟩
