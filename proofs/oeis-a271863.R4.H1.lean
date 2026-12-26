import OMAReductions.R_oeis_a271863_R4

-- Step oeis-a271863.R4.H1: hypothesis H1 of reduction oeis-a271863.R4
-- Credit: @mattdax
-- H1 := ∃ C : ℕ, ∀ n : ℕ, a n ≤ n + C * Nat.sqrt n + C

open OMA.S_oeis_a271863 OMA.R_oeis_a271863_R4

-- A triangular checkpoint with index 2(⌊√n⌋+1) already covers n.
-- The elementary linear bound below that index supplies the initial prefix.
theorem OMA.solution : OMA.R_oeis_a271863_R4.H1 := by
  refine ⟨4, fun n => ?_⟩
  let r := Nat.sqrt n
  have init : ∀ j < 2*(r+1), a j ≤ 4*r+4 := by
    intro j hj
    have h := OMA.R_oeis_a271863_R4.linear j j
    change a j ≤ max (j+1) (2*j+1) at h
    omega
  have hsq : n < (r+1)*(r+1) := Nat.lt_succ_sqrt n
  have htri : n ≤ 2*(r+1) * (2*(r+1)+1) / 2 := by
    have h : 2*n ≤ 2*(r+1) * (2*(r+1)+1) := by nlinarith
    omega
  have h := prefix_bound (T := fun k => k*(k+1)/2)
    (fun _ => rfl) (by omega : 0 < 4*r+4) init n htri
  simpa only [add_assoc] using h

