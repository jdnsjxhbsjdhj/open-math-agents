import OMAStatements.S_mo_209650
import Mathlib

section
open OMA.S_mo_209650 Complex

lemma oma209650_pne (p : ℕ) (hp : p.Prime) : (p:ℂ) ≠ 0 := mod_cast hp.ne_zero

lemma oma209650_shift (p : ℕ) (hp : p.Prime) (n m : ℤ) (α : ℂˣ) (s : ℂ) :
    unramEps p (n - m) α s = α ^ m * p ^ (-m * (s - 1 / 2)) * unramEps p n α s := by
  unfold unramEps
  rw [Int.cast_sub, sub_mul, cpow_sub _ _ (oma209650_pne p hp), neg_mul, cpow_neg, neg_sub,
    zpow_sub₀ α.ne_zero, zpow_neg]
  ring

lemma oma209650_dual (p : ℕ) (hp : p.Prime) (n : ℤ) (α : ℂˣ) (s : ℂ) :
    unramEps p n α s * unramEps p n α⁻¹ (1 - s) = 1 := by
  unfold unramEps
  rw [mul_mul_mul_comm, ← cpow_add _ _ (oma209650_pne p hp), ← mul_zpow]
  ring_nf; simp

theorem OMA.solution : type_of% @OMA.S_mo_209650.main := by
  refine ⟨?_, ?_, oma209650_dual, ?_, ?_, ?_⟩
  · intro p hp n α s h1 h2
    refine ⟨tsum_geometric_of_norm_lt_one h1, ?_⟩
    simp_rw [pow_add, tsum_mul_right, tsum_geometric_of_norm_lt_one h2]
    rw [localL, unramEps, Units.val_inv_eq_inv_val, mul_pow, ← cpow_nat_mul, zpow_neg, zpow_natCast,
      show ((n:ℤ):ℂ) * (s - 1/2) = n/2 + n * -(1-s) by push_cast; ring,
      cpow_add _ _ (oma209650_pne p hp)]
    ring
  · intro p hp n m α s
    refine ⟨?_, oma209650_shift p hp n m α s, ?_, ?_, ?_,
      fun h => by constructor <;> simpa [unramEps, cpow_neg, -neg_sub] using h⟩ <;> simp [unramEps]
  · intro p hp n m α₁ α₂ s
    simp only [Units.val_mul, mul_zpow]
    refine ⟨?_, by simp [unramEps], ?_, ?_⟩
    · unfold unramEps
      rw [two_mul, add_mul, cpow_add _ _ (oma209650_pne p hp)]
      ring
    · rw [oma209650_shift p hp, oma209650_shift p hp,
        show (2*s-1:ℂ) = s-1/2 + (s-1/2) by ring, mul_add, cpow_add _ _ (oma209650_pne p hp)]
      ring
    · rw [mul_mul_mul_comm, oma209650_dual p hp, oma209650_dual p hp, one_mul]
  · intro p h n χ hχ α ψ hψ a s
    have hp := oma209650_pne p h.out
    have h1 := oma209650_dual p h.out (1 + n) α s
    have key : gaussSum χ⁻¹ ψ * gaussSum χ ψ = χ (-1) * p := by
      rw [← mul_gaussSum_inv_eq_gaussSum χ, mul_left_comm]
      congr 1
      simpa using gaussSum_mul_gaussSum_eq_card (inv_ne_one.2 hχ) hψ
    unfold ramEps unramEps at *
    refine ⟨by simp [gaussSum_mulShift_eq]; ring, ?_⟩
    rw [mul_mul_mul_comm, inv_inv]
    nth_rw 2 [mul_mul_mul_comm]
    rw [h1, one_mul, key, ← cpow_add _ _ hp]
    norm_num [cpow_neg_one]
    field_simp
  · intro S hS n m ω s
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p h => oma209650_shift p (hS p h) _ _ _ _

end
