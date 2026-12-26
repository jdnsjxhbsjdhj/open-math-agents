import OMAStatements.S_mo_395553
/-- I ≤ J induces a surjection R^d → R^d, injective by Vasconcelos, giving J ≤ I; the divisibility facts use g cancellable; the coefficient formula is Vieta (Finset.prod_X_add_C_coeff). -/
theorem OMA.solution : type_of% @OMA.S_mo_395553.main := by
  intro d
  refine ⟨?_, ?_, ?_⟩
  · intro R A _ _ _ I J eI eJ
    constructor
    · intro h
      have hIJ : I ≤ J := fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp (h x hx)
      let g : (A ⧸ I) →ₗ[R] (A ⧸ J) := (Ideal.Quotient.factorₐ R hIJ).toLinearMap
      have gs : Function.Surjective g := by
        intro y
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk I a, rfl⟩
      let ψ : (Fin d → R) →ₗ[R] (Fin d → R) := eJ.toLinearMap ∘ₗ g ∘ₗ eI.symm.toLinearMap
      have ψs : Function.Surjective ψ := by
        simpa [ψ] using eJ.surjective.comp (gs.comp eI.symm.surjective)
      have ψi := OrzechProperty.injective_of_surjective_endomorphism ψ ψs
      have gi : Function.Injective g := by
        intro x y hxy
        have := @ψi (eI x) (eI y) (by simp [ψ, hxy])
        simpa using this
      refine le_antisymm hIJ (fun x hx => ?_)
      have : g (Ideal.Quotient.mk I x) = g 0 := by
        simp only [map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
      exact Ideal.Quotient.eq_zero_iff_mem.mp (gi this)
    · rintro rfl x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  · intro A _ g f hg
    refine ⟨fun x y => ?_, fun z => ?_⟩
    · constructor
      · rintro ⟨k, hk⟩
        exact ⟨k, hg _ _ (by rw [mul_sub, hk]; ring)⟩
      · rintro ⟨k, hk⟩
        exact ⟨k, by rw [← mul_sub, hk]; ring⟩
    · constructor
      · rintro ⟨w, rfl⟩
        exact ⟨w, by simp⟩
      · rintro ⟨x, k, hk⟩
        exact ⟨x + f * k, by linear_combination hk⟩
  · intro B _ r hr
    have key : ∀ roots : Fin d → B, OMA.S_mo_395553.pushClass r roots =
        ∑ t ∈ Finset.univ.powersetCard (d - r), ∏ i ∈ t, roots i := by
      intro roots
      unfold OMA.S_mo_395553.pushClass
      rw [Finset.prod_X_add_C_coeff _ _ (by simpa using hr)]
      simp
    exact ⟨key, fun l diag => key _⟩
