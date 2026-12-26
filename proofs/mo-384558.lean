import OMAStatements.S_mo_384558

/-!
Source: https://mathoverflow.net/questions/384558
Credit: @Kay0k1

Weight-one stalk obstruction under the identification with geometric units. Over an infinite algebraically closed field the stalk has infinitely many elements and every positive power map is onto. In particular no finite-valued stratification can contain this stalk. The motivic identification is an input and higher cohomology is outside scope.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_384558.main := by
  intro K S _ _ _ e
  constructor
  · let f : Option S → K := fun t => t.elim 0 fun s => (e s : K)
    have hf : Function.Surjective f := by
      intro y
      by_cases hy : y = 0
      · exact ⟨none,hy.symm⟩
      · exact ⟨some (e.symm (Units.mk0 y hy)), by simp [f]⟩
    exact ⟨fun h => Infinite.not_finite (α := K) (Finite.of_surjective f hf)⟩
  intro n hn s
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (e s : K) (Nat.pos_of_ne_zero hn)
  have h : z ≠ 0 := fun h => (e s).ne_zero (by rw [← hz,h,zero_pow hn])
  refine ⟨e.symm (Units.mk0 z h),?_⟩
  rw [e.apply_symm_apply]
  exact Units.ext hz
