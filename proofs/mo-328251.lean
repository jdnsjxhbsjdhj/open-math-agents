import OMAStatements.S_mo_328251

open OMA.S_mo_328251

namespace OMA.P328251

theorem inv (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (v : AbsoluteValue L ℝ)
    (hv : ∀ a : K, v (algebraMap K L a) = ‖a‖) (σ : L ≃ₐ[K] L) (x : L) : v (σ x) = v x := by
  rw [spectralNorm_unique_field_norm_ext hv, spectralNorm_unique_field_norm_ext hv,
    ← spectralNorm_eq_of_equiv σ x]

theorem uniq (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (v : AbsoluteValue L ℝ)
    (hv : ∀ a : K, v (algebraMap K L a) = ‖a‖) (w : AbsoluteValue L ℝ)
    (hw : ∀ a : K, w (algebraMap K L a) = ‖a‖) : w = v := by
  ext x
  rw [spectralNorm_unique_field_norm_ext hv, spectralNorm_unique_field_norm_ext hw]

end OMA.P328251

open OMA.P328251 in
theorem OMA.solution : type_of% @OMA.S_mo_328251.main :=
  fun K _ _ _ L _ _ _ v hv =>
    ⟨uniq K L v hv, inv K L v hv, fun n σ x => by
      funext i
      simp only [trop]
      rw [inv K L v hv σ (x i)]⟩
