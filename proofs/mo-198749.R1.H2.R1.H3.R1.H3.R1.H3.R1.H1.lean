import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1

-- Credit: @maymeridian

/-
Concatenation acts by composition because evaluation uses a right fold.
Repeating the original word m times gives the required action, even when
the two generating maps are arbitrary functions.
-/
theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n p m fa fb word x hmove hreturn
  let step := fun (bit : Bool) (y : Fin n) => if bit then fb y else fa y
  let act := fun (w : List Bool) (y : Fin n) => w.foldr step y
  have represent (k : ℕ) : ∃ v : List Bool, act v = (act word)^[k] := by
    induction k with
    | zero => exact ⟨[], rfl⟩
    | succ k ih =>
      obtain ⟨v, hv⟩ := ih
      refine ⟨v ++ word, ?_⟩
      funext y
      rw [Function.iterate_succ_apply, ← hv]
      exact List.foldr_append (f := step) (l := v) (l' := word) (b := y)
  obtain ⟨v, hv⟩ := represent m
  refine ⟨v, ?_, ?_⟩
  · change act v x ≠ x
    rw [hv]
    exact hmove
  · change (act v)^[p] x = x
    rw [hv, ← Function.iterate_mul]
    exact hreturn
