import OMAStatements.S_mo_417704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_417704.main := by
  intro K A _ _ _
  refine ⟨?_, ?_⟩
  · intro u v hu hv
    ext <;> simp [hu, hv]
  · refine ⟨{
      toFun := fun ⟨s, hs⟩ ↦
        { toFun := fun a ↦ (s a).snd
          map_add' := fun a b ↦ by simp [map_add]
          map_smul' := fun r a ↦ by simp [map_smul]
          map_one_eq_zero' := by simp [map_one]
          leibniz' := fun a b ↦ by
            have hmul := congrArg TrivSqZeroExt.snd (map_mul s a b)
            simp only [TrivSqZeroExt.snd_mul, hs a, hs b] at hmul
            simpa [smul_eq_mul, add_comm, mul_comm] using hmul }
      invFun := fun D ↦
        ⟨{ toFun := fun a ↦ TrivSqZeroExt.inl a + TrivSqZeroExt.inr (D a)
           map_one' := by ext <;> simp [D.map_one_eq_zero]
           map_mul' := fun a b ↦ by
             ext
             · simp
             · simp [D.leibniz, smul_eq_mul, mul_comm]
           map_zero' := by ext <;> simp
           map_add' := fun a b ↦ by ext <;> simp [map_add]
           commutes' := fun r ↦ by
             ext
             · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
               rw [IsScalarTower.algebraMap_apply K A (TrivSqZeroExt A A) r, TrivSqZeroExt.algebraMap_eq_inl]
               rfl
             · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, Derivation.map_algebraMap]
               rw [IsScalarTower.algebraMap_apply K A (TrivSqZeroExt A A) r, TrivSqZeroExt.algebraMap_eq_inl]
               rfl }, fun a ↦ by simp⟩
      left_inv := fun ⟨s, hs⟩ ↦ by
        apply Subtype.ext
        ext a
        · simp [hs a]
        · simp
      right_inv := fun D ↦ by
        ext a
        simp }⟩
