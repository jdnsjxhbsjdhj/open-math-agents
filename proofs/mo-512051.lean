import OMAStatements.S_mo_512051

-- Problem: relation lattices among generators of (ℤ/n)ˣ determine multiples of φ(n)
-- Source: https://mathoverflow.net/questions/512051
-- Idea: let L be the lattice spanned by the rows of M. Since det M ≠ 0, the rows are a basis of L,
-- so ℤᴺ ⧸ L has |det M| elements. The map e ↦ ∏ rᵢ ^ eᵢ kills L and is onto (ℤ/n)ˣ, so it
-- induces a surjection ℤᴺ ⧸ L → (ℤ/n)ˣ, and φ(n) = #(ℤ/n)ˣ divides #(ℤᴺ ⧸ L) = |det M|.
theorem OMA.solution : type_of% @OMA.S_mo_512051.main := by
  intro n N _ r M g h d
  -- #(ℤᴺ ⧸ L) = |det M|
  have e := Submodule.natAbs_det_basis_change (Pi.basisFun ℤ _) _
    (.span (Matrix.linearIndependent_rows_of_det_ne_zero d))
  simp only [Function.comp_def, Module.Basis.coe_span_apply, Pi.basisFun_det] at e
  rw [Int.natCast_dvd, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
  -- the induced surjection ℤᴺ ⧸ L → (ℤ/n)ˣ
  refine (AddSubgroup.card_dvd_of_surjective (Submodule.liftQ _
    (Fintype.linearCombination ℤ fun i => Additive.ofMul (r i))
    (Submodule.span_le.2 ?_)).toAddMonoidHom
    fun y => (g y).imp' Submodule.Quotient.mk fun _ => id).trans e.symm.dvd
  -- every row of M is a relation, so L is in the kernel
  rintro _ ⟨j, rfl⟩
  exact h j
