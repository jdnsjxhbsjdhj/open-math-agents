import OMAStatements.S_mo_284115
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284115.main := by
  intro R _
  dsimp only
  let qPoch := fun (a q : R) (N : ℕ) ↦ ∏ k ∈ Finset.range N, (1 - a * q ^ k)
  refine ⟨?_, ?_, ?_⟩
  · intro f z
    refine ⟨by rw [inv_inv, mul_comm], ?_⟩
    have h1 : (-z) ^ 2 = z ^ 2 := by rw [sq, sq, neg_mul_neg]
    have h2 : (-z)⁻¹ ^ 2 = z⁻¹ ^ 2 := by rw [inv_neg, sq, sq, neg_mul_neg]
    rw [h1, h2]
  · intro z q m
    have h1 : (-z) ^ 2 = z ^ 2 := by rw [sq, sq, neg_mul_neg]
    have h2 : (-z)⁻¹ ^ 2 = z⁻¹ ^ 2 := by rw [inv_neg, sq, sq, neg_mul_neg]
    refine ⟨by rw [inv_inv, mul_comm], by rw [h1, h2], fun hm ↦ ?_, fun hm ↦ ?_⟩
    · rw [zero_pow (by omega)]; simp
    · subst hm; simp only [pow_zero, mul_one]
      have hmul : (z : R) ^ 2 * ((z⁻¹ : Rˣ) : R) ^ 2 = 1 := by
        rw [← mul_pow, Units.mul_inv, one_pow]
      calc (1 - (z : R) ^ 2) * (1 - ((z⁻¹ : Rˣ) : R) ^ 2)
          = 1 - (z : R) ^ 2 - ((z⁻¹ : Rˣ) : R) ^ 2 + (z : R) ^ 2 * ((z⁻¹ : Rˣ) : R) ^ 2 := by ring
        _ = 1 - (z : R) ^ 2 - ((z⁻¹ : Rˣ) : R) ^ 2 + 1 := by rw [hmul]
        _ = 2 - ((z : R) ^ 2 + ((z⁻¹ : Rˣ) : R) ^ 2) := by ring
  · intro a q N
    refine ⟨by simp, by simp [Finset.prod_range_succ], fun hN ↦ ?_, fun hN ↦ ?_⟩
    · exact Finset.prod_eq_zero (Finset.mem_range.mpr hN) (by simp)
    · rw [show N = (N - 1) + 1 by omega]
      have : ∀ k ∈ Finset.range (N - 1 + 1), (1 - a * (0 : R) ^ k) = if k = 0 then 1 - a else 1 := by
        intro k _
        by_cases hk : k = 0
        · subst hk; simp
        · rw [if_neg hk, zero_pow hk]; simp
      calc qPoch a 0 (N - 1 + 1)
          = ∏ k ∈ Finset.range (N - 1 + 1), if k = 0 then 1 - a else 1 :=
            Finset.prod_congr rfl this
        _ = 1 - a := by
            rw [Finset.prod_ite_eq']
            simp
