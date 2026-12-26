import OMAStatements.S_mo_511275
import Mathlib

open OMA.S_mo_511275

theorem OMA.solution : type_of% @OMA.S_mo_511275.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _
    refine ⟨?_, ?_, ?_⟩
    · intro r s
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [uMat, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · intro r s hrs
      have := congrFun (congrFun hrs 0) 1
      simpa [uMat] using this
    · intro a r
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [tMat, uMat, Matrix.mul_apply, Fin.sum_univ_two]
  · intro F _ ψ ⟨x, hx⟩ a b ha hb
    constructor
    · refine ⟨a⁻¹ * x, ?_⟩
      simpa [mul_inv_cancel_left₀ ha] using hx
    · refine ⟨a⁻¹ * b, mul_ne_zero (inv_ne_zero ha) hb, fun r => ?_⟩
      congr 2; rw [← mul_assoc, mul_inv_cancel_left₀ ha]
  · intro A _ _ ψ ⟨b, hb⟩
    set S : ℂ := ∑ a : A, (ψ a : ℂ)
    have hshift : (ψ b : ℂ) * S = S := by
      rw [Finset.mul_sum]
      calc ∑ a : A, (ψ b : ℂ) * (ψ a : ℂ)
          = ∑ a : A, (ψ (b * a) : ℂ) := by
            apply Finset.sum_congr rfl; intro a _
            rw [map_mul, Units.val_mul]
        _ = S := Equiv.sum_comp (Equiv.mulLeft b) (fun a : A => (ψ a : ℂ))
    have hne : (ψ b : ℂ) - 1 ≠ 0 := by
      intro h0
      exact hb (Units.ext (sub_eq_zero.mp h0))
    have h0 : ((ψ b : ℂ) - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left hne
  · intro A _ _ V _ _ ρ ψ v
    have heig : ∀ b : A, ρ b (whittakerProj ρ ψ v) = (ψ b : ℂ) • whittakerProj ρ ψ v := by
      intro b
      unfold whittakerProj
      rw [map_smul, map_sum, smul_comm]
      congr 1
      rw [Finset.smul_sum]
      calc ∑ a : A, ρ b (((ψ a : ℂ)⁻¹) • ρ a v)
          = ∑ a : A, ((ψ a : ℂ)⁻¹) • ρ (b * a) v := by
            apply Finset.sum_congr rfl; intro a _
            rw [map_smul, map_mul]; rfl
        _ = ∑ c : A, ((ψ (b⁻¹ * c) : ℂ)⁻¹) • ρ c v := by
            have := Equiv.sum_comp (Equiv.mulLeft b) (fun c : A => ((ψ (b⁻¹ * c) : ℂ)⁻¹) • ρ c v)
            simpa [inv_mul_cancel_left] using this
        _ = ∑ c : A, (ψ b : ℂ) • (((ψ c : ℂ)⁻¹) • ρ c v) := by
            apply Finset.sum_congr rfl; intro c _
            rw [smul_smul, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
              mul_inv_rev, inv_inv, mul_comm]
    refine ⟨heig, ?_⟩
    unfold whittakerProj
    have hsum : ∑ a : A, ((ψ a : ℂ)⁻¹) • ρ a (whittakerProj ρ ψ v) =
        ∑ _a : A, whittakerProj ρ ψ v := by
      apply Finset.sum_congr rfl; intro a _
      rw [heig a, smul_smul, inv_mul_cancel₀ (Units.ne_zero (ψ a)), one_smul]
    have h1 : ((Fintype.card A : ℂ)⁻¹) •
        ∑ a : A, ((ψ a : ℂ)⁻¹) • ρ a (whittakerProj ρ ψ v) = whittakerProj ρ ψ v := by
      rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      have hcard : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := A)
      rw [inv_mul_cancel₀ hcard, one_smul]
    exact h1
