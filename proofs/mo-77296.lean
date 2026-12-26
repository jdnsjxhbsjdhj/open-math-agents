import OMAStatements.S_mo_77296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_77296.main := by
  intro K V _ _ _ _ N hN3
  have hN4 : N ^ 4 = 0 := by rw [pow_succ, hN3, zero_mul]
  have h1 : LinearMap.range (N ^ 2) ≤ LinearMap.ker N := fun _ ⟨v, h⟩ ↦ h ▸ LinearMap.congr_fun hN3 v
  have hr : LinearMap.range (N ^ 2) ≤ LinearMap.range N := fun _ ⟨v, h⟩ ↦ ⟨N v, h⟩
  refine ⟨fun h2 ↦ ?_, ⟨h1, fun v h ↦ by simp_all [sq], hr,
    fun _ ⟨v, h⟩ ↦ h ▸ LinearMap.congr_fun hN3 v⟩, Submodule.finrank_mono hr, ?_⟩
  · simp only [pow_three]
    simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, mul_zero, smul_mul_assoc,
      mul_smul_comm, ← sq N, ← pow_succ N, ← pow_succ' N, ← pow_add N, Nat.reduceAdd, hN3, hN4]
    exact ⟨by module, by linear_combination (norm := module) mul_inv_cancel₀ h2 • N ^ 2⟩
  · have := (N.domRestrict (LinearMap.range N)).finrank_range_add_finrank_ker
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
      LinearMap.range_domRestrict, ← LinearMap.range_comp, ← Module.End.mul_eq_comp, ← sq] at this
    linarith [Submodule.finrank_mono (le_inf hr h1), Submodule.finrank_mono h1,
      N.finrank_range_add_finrank_ker]
