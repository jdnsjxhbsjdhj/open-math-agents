import OMAStatements.S_mo_265476
import Mathlib

open OMA.S_mo_265476 in
theorem OMA.solution : type_of% @OMA.S_mo_265476.main := by
  intro N e₁ e₂ c t ħ v a₁ a₂ a σ
  have key : ∀ x y b₁ b₂ : ℂ, x ≠ 0 → y ≠ 0 → b₁ ≠ b₂ → (x + y) ^ 2 ≠ (b₁ - b₂) ^ 2 →
      nekrasov1 2 x y ![b₁, b₂] = 2 / (x * y * ((x + y) ^ 2 - (b₁ - b₂) ^ 2)) := by
    intro x y b₁ b₂ hx hy hb hs
    have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have h1 : b₁ - b₂ ≠ 0 := sub_ne_zero.2 hb
    have h1' : b₂ - b₁ ≠ 0 := sub_ne_zero.2 hb.symm
    have h2 : b₂ - b₁ + x + y ≠ 0 := fun h => hs (by linear_combination (x + y + b₁ - b₂) * h)
    have h3 : b₁ - b₂ + x + y ≠ 0 := fun h => hs (by linear_combination (x + y - b₁ + b₂) * h)
    have h4 : (x + y) ^ 2 - (b₁ - b₂) ^ 2 = (b₂ - b₁ + x + y) * (b₁ - b₂ + x + y) := by ring
    have h5 : b₂ - b₁ = -(b₁ - b₂) := by ring
    unfold nekrasov1
    rw [Fin.sum_univ_two, e0, e1, h4]
    simp only [Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [eq_div_iff (by simp [hx, hy, h2, h3])]
    have h6 : (x * y * ((b₂ - b₁) * (b₁ - b₂ + x + y)))⁻¹
        = -(x * y * ((b₁ - b₂) * (b₁ - b₂ + x + y)))⁻¹ := by
      rw [← inv_neg]; congr 1; ring
    rw [h6]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, key e₁ e₂ a₁ a₂, ?_, by decide +kernel⟩
  · unfold nekrasov1
    simp only [add_sub_add_right_eq_sub]
  · unfold nekrasov1
    rw [← Equiv.sum_comp σ (fun i => (e₁ * e₂ * ∏ j ∈ Finset.univ.erase i,
      (a i - a j) * (a j - a i + e₁ + e₂))⁻¹)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    refine Finset.prod_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
    · intro j hj
      simpa using hj
    · intro j _ k _ h
      exact σ.injective h
    · intro j hj
      exact ⟨σ.symm j, by simpa [Equiv.symm_apply_eq] using hj, by simp⟩
    · intro j _
      rfl
  · intro _
    unfold nekrasov1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_inv]
    congr 1
    have hp : ∏ j ∈ Finset.univ.erase i, (t * a i - t * a j) * (t * a j - t * a i + t * e₁ + t * e₂)
        = (t ^ 2) ^ (N - 1) * ∏ j ∈ Finset.univ.erase i, (a i - a j) * (a j - a i + e₁ + e₂) := by
      have hc : (Finset.univ.erase i).card = N - 1 := by simp
      rw [← hc, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by ring
    rw [hp]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := i.2; omega⟩
    rw [Nat.add_sub_cancel, pow_mul, pow_succ]
    ring
  · intro hh hv
    rw [key ħ (-ħ) v (-v) hh (neg_ne_zero.2 hh)]
    · have : ħ * -ħ * ((ħ + -ħ) ^ 2 - (v - -v) ^ 2) = 2 * (2 * ħ ^ 2 * v ^ 2) := by ring
      rw [this]
      field_simp
    · intro h
      exact hv (by linear_combination h / 2)
    · intro h
      have : v ^ 2 = 0 := by linear_combination -h / 4
      exact hv (pow_eq_zero_iff (two_ne_zero) |>.1 this)
