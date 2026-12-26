import OMAStatements.S_mo_49642

open OMA.S_mo_49642

namespace OMA.S_mo_49642

private lemma prim_root_mem_relAlgClosure {k L : Type*} [Field k] [Field L] [Algebra k L]
    (l : ℕ) (hl : 0 < l) (ζ : L) (hζ : IsPrimitiveRoot ζ l) :
    ζ ∈ relAlgClosure k L ∧ IntermediateField.adjoin k ({ζ} : Set L) ≤ relAlgClosure k L := by
  have hmem : ζ ∈ relAlgClosure k L := by
    refine ⟨Polynomial.X ^ l - 1, ?_, ?_⟩
    · intro h0
      have hc : (Polynomial.X ^ l - 1 : Polynomial k).coeff l = 0 := by
        rw [h0]; simp
      simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one, hl.ne'] at hc
    · simp [map_sub, map_pow, hζ.pow_eq_one]
  refine ⟨hmem, ?_⟩
  rw [IntermediateField.adjoin_le_iff]
  rintro x rfl
  exact hmem

private lemma fixed_by_resHom {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [Normal K L] [Algebra.IsSeparable K L] [FiniteDimensional K L]
    (x : relAlgClosure k L) :
    (∀ σ : L ≃ₐ[K] L, resHom k K L σ x = x) ↔
    ∃ y : K, algebraMap K L y = x.1 := by
  haveI : IsGalois K L := ⟨⟩
  constructor
  · intro hfix
    have hmem : x.1 ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
      intro σ
      exact congrArg Subtype.val (hfix σ.1)
    have hbot : x.1 ∈ (⊥ : IntermediateField K L) := by
      rw [← IsGalois.fixedField_top (F := K) (E := L)]
      exact hmem
    exact IntermediateField.mem_bot.mp hbot
  · rintro ⟨y, hy⟩ σ
    apply Subtype.ext
    change σ x.1 = x.1
    rw [← hy]
    exact σ.commutes y

end OMA.S_mo_49642

theorem OMA.solution : type_of% @OMA.S_mo_49642.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k L _ _ _ l hl ζ hζ
    exact OMA.S_mo_49642.prim_root_mem_relAlgClosure l hl ζ hζ
  · intro k K L _ _ _ _ _ _ _ _ _ _ x
    exact OMA.S_mo_49642.fixed_by_resHom x
  · intro F _ g u v
    simp only [stdSympForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  · intro G F _ _ χ a b hab
    refine QuotientGroup.induction_on a (fun x hxy => ?_) hab
    refine QuotientGroup.induction_on b (fun y hxy => ?_) hxy
    apply QuotientGroup.eq.mpr
    change χ (x⁻¹ * y) = 1
    rw [map_mul, map_inv]
    have h : χ x = χ y := hxy
    rw [h, inv_mul_cancel]
