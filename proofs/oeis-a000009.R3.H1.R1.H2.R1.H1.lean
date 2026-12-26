import OMAReductions.R_oeis_a000009_R3_H1_R1_H2_R1

-- Step oeis-a000009.R3.H1.R1.H2.R1.H1
-- Credit: @sturdy4days
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a000009.R3.H1.R1.H1.lean

/-!
A single prime value works whenever 222397 ≤ x < 444793, covering the
whole interval [379172, 380172] from reduction 133197.

The value q(100) appears in OEIS A000009 and the prime list in the comments
to A051044.

The seed at q(100) is due here to earlier work by faddat (receipt
111973). Cameron-Lyons also uses it in PR 366854. Both seed problems
ask for one value in a wider interval. Here the lower endpoint must
move with x and the upper bound is 2*x. We use the R3 recurrence of
Bondyboy2001, building on Jwolf52, to verify the prime witness.
-/

open OMA.S_oeis_a000009

theorem OMA.solution : OMA.R_oeis_a000009_R3_H1_R1_H2_R1.H1 := by
  have hq : strictPartitionCount 100 = 444793 := by
    rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 100 100 le_rfl]
    decide +kernel
  have hp : Nat.Prime 444793 := by norm_num
  intro x hx hy
  refine ⟨444793, ⟨100, by decide, hq.symm⟩, ?_, by omega, by omega⟩
  intro s _ hs hsmall hd
  have heq := (Nat.dvd_prime_two_le hp (show 2 ≤ s by omega)).mp hd
  omega
