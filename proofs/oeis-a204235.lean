import OMAStatements.S_oeis_a204235

-- Original Lean proof by @bnb9001.
-- Previous shortening by @umarsxlim.
-- Credit: @StarrySky123123 (shortening)
-- Source: https://oeis.org/A204235
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/oeis-a204235.lean

open Matrix OMA.S_oeis_a204235 in
theorem OMA.solution : type_of% @OMA.S_oeis_a204235.main := by
  rintro (_|_|_|n) h
  · omega
  · decide
  · decide
  have e : (a (n+1+1+1) : ZMod 2) = ((toep (n+3)).map Nat.cast).det := by
    rw [a,permanent,det_apply',Nat.cast_sum]
    exact Finset.sum_congr rfl fun σ _ => by simp [← ZMod.natAbs_mod_two (σ.sign : ℤ)]
  rw [det_zero_of_row_eq (i:=0) (j:=⟨2,by omega⟩) (by intro h;cases h) ?_,ZMod.natCast_eq_zero_iff] at e
  · rw [Nat.odd_iff];omega
  funext j
  simp [toep,show (2:ZMod 2)=0 by decide]
