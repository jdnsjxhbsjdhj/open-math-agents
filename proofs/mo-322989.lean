import OMAStatements.S_mo_322989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_322989.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ φ τ l hrel m
    induction m with
    | zero => simp
    | succ m ih =>
      calc φ ^ (m + 1) * τ * (φ ^ (m + 1))⁻¹
          = φ * (φ ^ m * τ * (φ ^ m)⁻¹) * φ⁻¹ := by
            rw [pow_succ', mul_inv_rev]; group
        _ = φ * (τ ^ (l ^ m)) * φ⁻¹ := by rw [ih]
        _ = (φ * τ * φ⁻¹) ^ (l ^ m) := by rw [conj_pow]
        _ = (τ ^ l) ^ (l ^ m) := by rw [hrel]
        _ = τ ^ (l ^ (m + 1)) := by rw [← pow_mul, pow_succ']
  · intro k _ p _ b hp hb
    dsimp only
    have hpow : ∀ m : ℕ, (!![1, b; 0, 1] : Matrix (Fin 2) (Fin 2) k) ^ m =
        !![1, (m : k) * b; 0, 1] := by
      intro m
      induction m with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ m ih =>
        rw [pow_succ, ih]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        push_cast; ring
    refine ⟨hpow, ?_, ?_⟩
    · rw [hpow p, CharP.cast_eq_zero k p, zero_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · intro m hm0 hmp heq
      rw [hpow m] at heq
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1) heq
      simp at h01
      have hm0' : (m : k) = 0 := h01.resolve_right hb
      have hdvd : p ∣ m := (CharP.cast_eq_zero_iff k p m).mp hm0'
      exact absurd (Nat.le_of_dvd hm0 hdvd) (by omega)
  · intro k _ α δ b l hα hδ hb heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1) heq
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    have h1 : α * b * δ⁻¹ = l * b := h01
    have h2 : α * δ⁻¹ = l := mul_right_cancel₀ hb (by linear_combination h1)
    calc α = (α * δ⁻¹) * δ := by field_simp [hδ]
      _ = l * δ := by rw [h2]
