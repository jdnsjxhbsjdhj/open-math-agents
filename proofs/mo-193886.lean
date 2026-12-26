import OMAStatements.S_mo_193886

/-!
# Etale cohomology of a field does not determine its integral K_1

Source: https://mathoverflow.net/questions/193886
Credit: @Kay0k1

For a field F the group K_1(F) is the unit group of F. We compare the algebraic closure of the
rationals with the complex numbers. Both have trivial absolute Galois group, so all positive
degree Galois cohomology vanishes for both, and both have divisible unit groups, so K_1 modulo n
is trivial for both. Their unit groups are nevertheless not isomorphic.
Etale cohomology of a field is taken here as cohomology of its absolute Galois group.
-/

theorem OMA.solution : type_of% @OMA.S_mo_193886.main := by
  have triv : ∀ (K : Type) [Field K] [IsAlgClosed K],
      Subsingleton (Field.absoluteGaloisGroup K) := by
    intro K _ _
    change Subsingleton (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    constructor
    intro a b
    apply AlgEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ :=
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := AlgebraicClosure K)).2 x
    rw [a.commutes, b.commutes]
  have div : ∀ (K : Type) [Field K] [IsAlgClosed K] (m : ℕ), m ≠ 0 →
      ∀ x : Kˣ, ∃ y : Kˣ, y ^ m = x := by
    intro K _ _ m hm x
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) (Nat.pos_of_ne_zero hm)
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_pow hm] at hz
      exact x.ne_zero hz.symm
    exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩
  have h1 := triv (AlgebraicClosure ℚ)
  have h2 := triv ℂ
  refine ⟨⟨h1, h2⟩, ⟨?_, ?_⟩, fun m hm => ⟨div _ m hm, div _ m hm⟩, ?_⟩
  · intro A n
    exact isZero_groupCohomology_succ_of_subsingleton A n
  · intro A n
    exact isZero_groupCohomology_succ_of_subsingleton A n
  · rintro ⟨e⟩
    have halg : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
    have hQ : Countable (AlgebraicClosure ℚ) := by
      rw [← Cardinal.mk_le_aleph0_iff]
      refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ (AlgebraicClosure ℚ)).trans ?_
      exact max_le Cardinal.mk_le_aleph0 le_rfl
    have hU : Countable (AlgebraicClosure ℚ)ˣ :=
      Function.Injective.countable (f := Units.val) fun _ _ h => Units.ext h
    have hC : Countable ℂˣ := Function.Injective.countable e.symm.injective
    apply Cardinal.not_countable_real
    have hsub : (Set.univ : Set ℂ) ⊆ insert 0 (Set.range (Units.val : ℂˣ → ℂ)) := by
      intro z _
      by_cases h : z = 0
      · exact Or.inl h
      · exact Or.inr ⟨Units.mk0 z h, rfl⟩
    have hCC : (Set.univ : Set ℂ).Countable := ((Set.countable_range _).insert 0).mono hsub
    have := hCC.preimage (f := Complex.ofReal) Complex.ofReal_injective
    simpa using this
