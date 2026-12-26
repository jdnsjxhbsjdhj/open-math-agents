import OMAReductions.R_oeis_a338790_R1_H2_R2_H2_R2_H4_R1

/-
Credit: @Energetix39

No n ≤ 300 has five distinct prime factors (the least such n is 2310), so this bounded case is empty.
The bound on the number of prime factors is checked in the kernel for every n ≤ 300.
-/

set_option maxRecDepth 100000 in
theorem OMA.few_prime_factors : ∀ n ∈ Finset.range 301, n.primeFactors.card < 5 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a338790_R1_H2_R2_H2_R2_H4_R1.H1 := by
  intro n _ hle _ h5
  have h := OMA.few_prime_factors n (Finset.mem_range.mpr (by omega))
  exact absurd h5 (by omega)
