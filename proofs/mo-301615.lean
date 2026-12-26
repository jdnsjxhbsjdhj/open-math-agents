import OMAStatements.S_mo_301615

/-!
Source: https://mathoverflow.net/questions/301615
Credit: @Kay0k1

Conditional type A1 obstruction for PGL2 with dual SL2 over characteristic
zero. Take as inputs the two Weyl labels for unipotent character sheaves
and the orbit/local-system parametrization on the dual cone (one zero
label and regular labels given by one-dimensional characters of C2).
Compute the latter characters over the complex numbers and rule out any
bijection. The geometric classification inputs are not formalized.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_301615.main := by
  intro U P u p
  refine ⟨fun z => sq_eq_one_iff, ⟨fun e => ?_⟩⟩
  let f := (u.symm.trans e).trans p
  let a : {z : ℂ // z^2 = 1} := ⟨1,by simp⟩
  let b : {z : ℂ // z^2 = 1} := ⟨-1,by norm_num⟩
  have h : a ≠ b := fun h => by
    have t := congrArg Subtype.val h
    norm_num [a,b] at t
  have x := f.symm.injective.ne (show (none : Option _) ≠ some a by simp)
  have y := f.symm.injective.ne (show (none : Option _) ≠ some b by simp)
  have z := f.symm.injective.ne (show some a ≠ some b by simpa)
  exact (show ∀ i j k : Bool, i ≠ j → i ≠ k → j ≠ k → False by decide) _ _ _ x y z
