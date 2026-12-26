import OMAStatements.S_mo_456061

/-!
Source: https://mathoverflow.net/questions/456061
Credit: @Kay0k1

Bordism transfer criterion. For additive pushforward f and transverse pullback t, local nilpotence of the degree-one error id − ft gives integral surjectivity and an explicit finite correction by successive transfers. The raw transfer works exactly on the error kernel. No geometric filtration or transversality theorem is assumed proved.
-/

open OMA.S_mo_456061

theorem OMA.solution : type_of% @OMA.S_mo_456061.main := by
  intro A B _ _ f t nil
  have formula : ∀ n b, f (liftSum f t n b) = b - (err f t)^[n] b := by
    intro n
    induction n with
    | zero => intro b; simp [liftSum]
    | succ n ih =>
      intro b
      rw [liftSum, map_add, ih, Function.iterate_succ_apply]
      unfold err
      abel
  refine ⟨?_, fun b => by rw [err, sub_eq_zero, eq_comm], formula⟩
  intro b
  obtain ⟨n, hn⟩ := nil b
  exact ⟨liftSum f t n b, by rw [formula, hn, sub_zero]⟩
