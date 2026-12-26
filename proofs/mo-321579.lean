import OMAStatements.S_mo_321579

open OMA.S_mo_321579 Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_321579.main := by
  intro A _ _ _ M _ R _ _ alpha sM
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: partial divisor divides full Drinfeld divisor
    refine ⟨∏ a ∈ Finset.univ \ sM, (X - C (alpha a)), ?_⟩
    rw [drinfeldDivisor, drinfeldDivisor]
    have hsub : sM ⊆ Finset.univ := Finset.subset_univ _
    have hmul := Finset.prod_sdiff hsub (f := fun a => (X : R[X]) - C (alpha a))
    rw [mul_comm] at hmul
    exact hmul.symm
  · -- Part 2: partial divisor is monic
    exact monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C (alpha a))
  · -- Part 3: degree equals cardinality of M
    rw [drinfeldDivisor]
    rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C (alpha a))]
    simp [natDegree_X]
  · -- Part 4: shift invariance when alpha is additive
    intro hadd m hm
    rw [drinfeldDivisor, Polynomial.prod_comp]
    have hterm : ∀ x : A, (X - C (alpha x)).comp (X + C (alpha m)) = X - C (alpha (x - m)) := by
      intro x
      have hsub : alpha (x - m) = alpha x - alpha m := by
        have := hadd (x - m) m
        rw [sub_add_cancel] at this
        exact eq_sub_of_add_eq this.symm
      rw [sub_comp, X_comp, C_comp, hsub, map_sub]
      ring
    simp_rw [hterm]
    refine Finset.prod_nbij (fun x => x - m) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      simp only [sM, mem_filter, mem_univ, true_and] at hx ⊢
      exact M.sub_mem hx hm
    · intro x₁ _ x₂ _ h
      exact sub_left_injective h
    · intro y hy
      have hyM : y ∈ M := by
        simpa [sM] using hy
      refine ⟨y + m, ?_, by abel⟩
      simpa [sM] using M.add_mem hyM hm
  · -- Part 5: density vanishing principle for polynomials
    intro S K _ phi hdense P hP
    ext n
    apply hdense
    intro s
    have h := congrArg (fun q : (K s)[X] => q.coeff n) (hP s)
    simpa [coeff_map] using h
