import OMAStatements.S_mo_229860
import Mathlib

namespace OMA_Helpers

lemma ker_smul_zero : Module.finrank ℂ (LinearMap.ker ((0 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))) = 1 := by
  rw [zero_smul, LinearMap.ker_zero, finrank_top, Module.finrank_self]

lemma ker_smul_ne (c : ℂ) (hc : c ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))) = 0 := by
  rw [LinearMap.ker_smul _ _ hc, LinearMap.ker_id, finrank_bot]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_229860.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ db dbs h1 h2
    have h : (db + dbs) * (db + dbs) = db * dbs + dbs * db := by
      rw [add_mul, mul_add, mul_add, h1, h2, zero_add, add_zero]
    refine ⟨h, ?_, ?_⟩
    · change (db + dbs) * (db + dbs) * db = db * ((db + dbs) * (db + dbs))
      rw [h, add_mul, mul_add, mul_assoc dbs db db, h1, ← mul_assoc db db dbs, h1, mul_zero,
        zero_mul, add_zero, zero_add, mul_assoc]
    · change (db + dbs) * (db + dbs) * dbs = dbs * ((db + dbs) * (db + dbs))
      rw [h, add_mul, mul_add, mul_assoc db dbs dbs, h2, ← mul_assoc dbs dbs db, h2, mul_zero,
        zero_mul, add_zero, zero_add, mul_assoc]
  · intro E _ _ db dbs hadj u
    have h : (inner ℂ (db (dbs u) + dbs (db u)) u).re = ‖dbs u‖ ^ 2 + ‖db u‖ ^ 2 := by
      rw [inner_add_left, Complex.add_re, hadj (dbs u) u, ← inner_conj_symm (dbs (db u)) u,
        ← hadj u (db u), Complex.conj_re, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      norm_cast
    refine ⟨h, ?_⟩
    rw [h]
    constructor
    · intro h0
      constructor
      · rw [← norm_eq_zero]
        nlinarith [sq_nonneg ‖dbs u‖, sq_nonneg ‖db u‖]
      · rw [← norm_eq_zero]
        nlinarith [sq_nonneg ‖dbs u‖, sq_nonneg ‖db u‖]
    · rintro ⟨h1, h2⟩
      simp [h1, h2]
  · intro K _ V₀ V₁ _ _ _ _ _ _ D Ds h
    have h1 := LinearMap.finrank_range_add_finrank_ker D
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range D)
    omega
  · intro ε
    by_cases hε : ε = 0
    · subst hε
      refine ⟨?_, fun _ => OMA_Helpers.ker_smul_zero, fun h => absurd rfl h⟩
      rw [map_zero]
      exact sub_self _
    · refine ⟨?_, fun h => absurd h hε, fun _ => OMA_Helpers.ker_smul_ne ε hε⟩
      have hc : starRingEnd ℂ ε ≠ 0 := by simpa using hε
      rw [OMA_Helpers.ker_smul_ne _ hc, OMA_Helpers.ker_smul_ne ε hε]
      rfl
