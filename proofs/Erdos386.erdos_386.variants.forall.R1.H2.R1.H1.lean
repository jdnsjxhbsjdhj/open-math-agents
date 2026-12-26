import OMAReductions.R_Erdos386_erdos_386_variants_forall_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_forall_R1_H2_R1.H1 := by
  intro s hs
  have hf : Squarefree (∏ p ∈ s, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun p hp => (hs p hp).squarefree)
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq)
  refine ⟨hf, fun r hr => ?_⟩
  have h := Nat.mem_primeFactors_of_ne_zero (p := r) hf.ne_zero
  rw [Nat.primeFactors_prod hs, and_iff_right hr] at h
  exact h.symm
