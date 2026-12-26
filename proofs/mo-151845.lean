import OMAStatements.S_mo_151845
import Mathlib

open OMA.S_mo_151845 in
theorem OMA.solution : type_of% @OMA.S_mo_151845.main := by
  refine ⟨?_, ?_⟩
  · intro I K _ _ _ i0 S Sinv h1 h2 h0
    have comm : ∀ i j k : I, verlindeCoeff i0 S Sinv i j k = verlindeCoeff i0 S Sinv j i k := by
      intro i j k
      unfold verlindeCoeff
      exact Finset.sum_congr rfl fun m _ => by ring
    have unit : ∀ j k : I, verlindeCoeff i0 S Sinv i0 j k = if j = k then 1 else 0 := by
      intro j k
      rw [← Matrix.one_apply, ← h1, Matrix.mul_apply]
      unfold verlindeCoeff
      refine Finset.sum_congr rfl fun m _ => ?_
      have := h0 m
      field_simp
    have key : ∀ i j m : I, ∑ k, verlindeCoeff i0 S Sinv i j k * S k m
        = S i m * S j m * (S i0 m)⁻¹ := by
      intro i j m
      simp only [verlindeCoeff, Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ n : I, ∑ k, S i n * S j n * Sinv n k * (S i0 n)⁻¹ * S k m
          = S i n * S j n * (S i0 n)⁻¹ * (1 : Matrix I I K) n m := by
        intro n
        rw [← h2, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp [this, Matrix.one_apply]
    have key2 : ∀ (c : I → K) (k l : I), ∑ r, c r * verlindeCoeff i0 S Sinv r k l
        = ∑ m, (∑ r, c r * S r m) * (S k m * Sinv m l * (S i0 m)⁻¹) := by
      intro c k l
      simp only [verlindeCoeff, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => by ring
    refine ⟨comm, unit, fun i k => by rw [comm, unit], ?_, ?_⟩
    · intro i j k l
      simp only [comm i _ l]
      rw [key2, key2]
      simp only [key]
      exact Finset.sum_congr rfl fun m _ => by ring
    · intro i j m
      simp only [← mul_assoc]
      rw [← Finset.sum_mul, key]
      ring
  · intro K _ r i hr hr2 hi z S T
    have hq : r⁻¹ ^ 2 * 2 = 1 := by
      rw [← hr2]
      field_simp
    have hz : z ^ 2 = i := by
      show ((1 + i) * r⁻¹) ^ 2 = i
      linear_combination (r⁻¹ ^ 2) * hi + i * hq
    have hS : S * S = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two] <;>
        linear_combination hq
    refine ⟨hz, ?_, hS, ?_, ?_, ?_⟩
    · have : z ^ 8 = (z ^ 2) ^ 4 := by ring
      rw [this, hz]
      linear_combination (i ^ 2 - 1) * hi
    · rw [hS, one_mul, hS]
    · rw [hS]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [S, T, z, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination (1 + i) * r⁻¹ * hq - r⁻¹ ^ 3 * hi
      · linear_combination r⁻¹ ^ 3 * i * hi
      · linear_combination r⁻¹ ^ 3 * hi
      · linear_combination (1 + i) * r⁻¹ * hq - (2 + i) * r⁻¹ ^ 3 * hi
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [T, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (i ^ 2 - 1) * hi
