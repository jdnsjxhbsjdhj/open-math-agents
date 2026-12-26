import OMAStatements.S_mo_272058

open OMA.S_mo_272058
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_272058.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d₁ d₂ r₁ r₂ h₁ h₂
    have p₁ : (0 : ℚ) < (r₁ : ℚ) := by exact_mod_cast h₁
    have p₂ : (0 : ℚ) < (r₂ : ℚ) := by exact_mod_cast h₂
    have p : (0 : ℚ) < (r₁ : ℚ) + (r₂ : ℚ) := add_pos p₁ p₂
    have hcast : ((r₂ : ℤ) * d₁ - (r₁ : ℤ) * d₂ ≤ 0) ↔
        ((r₂ : ℚ) * (d₁ : ℚ) - (r₁ : ℚ) * (d₂ : ℚ) ≤ 0) := by
      exact_mod_cast Iff.rfl
    push_cast
    rw [div_le_div_iff₀ p₁ p, div_le_div_iff₀ p p₂, hcast]
    constructor <;> constructor <;> intro h <;> nlinarith only [h]
  · intro K _ A
    have hs : (X - 1 : K[X]) ^ 2 = X ^ 2 - C (2 : K) * X + 1 := by
      rw [map_ofNat]
      ring
    have hp := Matrix.charpoly_fin_two A
    have equiv : A.charpoly = (X - 1) ^ 2 ↔ A.trace = 2 ∧ A.det = 1 := by
      rw [hp, hs]
      constructor
      · intro h
        have h₁ := congrArg (fun p : K[X] => p.coeff 1) h
        have h₀ := congrArg (fun p : K[X] => p.coeff 0) h
        exact ⟨by simpa [Polynomial.coeff_one] using h₁, by simpa using h₀⟩
      · rintro ⟨ht, hd⟩
        simp [ht, hd]
    refine ⟨equiv, ?_⟩
    intro ht hd
    have h := Matrix.aeval_self_charpoly A
    rw [equiv.mpr ⟨ht, hd⟩] at h
    simpa only [map_pow, map_sub, aeval_X, map_one] using h
  · intro R _ b₁ b₂
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    · rw [pow_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
