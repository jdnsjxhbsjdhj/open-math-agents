import OMAStatements.S_mo_385119

open OMA.S_mo_385119

private theorem ker_eq (R : Type*) [CommRing R] (I : Ideal R) :
    RingHom.ker (toFormalComp R I) = ⨅ n : ℕ, I ^ n := by
  ext x
  rw [Ideal.mem_iInf, RingHom.mem_ker]
  constructor
  · intro h n
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun a : formalComp R I => a.val n) h)
  · intro h
    exact Subtype.ext (funext fun n => Ideal.Quotient.eq_zero_iff_mem.mpr (h n))

theorem OMA.solution : type_of% @OMA.S_mo_385119.main := by
  refine ⟨ker_eq, ?_, ?_, ?_⟩
  · intro R _ _ _ I hI
    have h : Function.Injective (toFormalComp R I) := by
      apply (RingHom.injective_iff_ker_eq_bot _).mpr
      rw [ker_eq]
      exact Ideal.iInf_pow_eq_bot_of_isDomain I hI
    refine ⟨h, ?_⟩
    intro r s A B e
    ext i j
    exact h (congrFun (congrFun e i) j)
  · intro R _ _ _ I hI
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    rw [ker_eq]
    exact Ideal.iInf_pow_eq_bot_of_isLocalRing I (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top hI)
  · intro k L _ _ _ _ r s A
    classical
    constructor
    · intro h
      have hex (i : Fin r) (j : Fin s) : ∃ x : k, algebraMap k L x = A i j := by
        have hm : A i j ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[k] L)) := by
          intro σ
          exact h σ i j
        rwa [InfiniteGalois.fixedField_bot, IntermediateField.mem_bot] at hm
      choose B hB using hex
      refine ⟨B, Matrix.ext hB, ?_⟩
      intro C hC
      ext i j
      exact (algebraMap k L).injective ((congrFun (congrFun hC i) j).trans (hB i j).symm)
    · rintro ⟨B, rfl, _⟩ σ i j
      exact σ.commutes (B i j)
