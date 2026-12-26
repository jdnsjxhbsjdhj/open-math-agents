import OMAStatements.S_mo_317544
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_317544.main := by
  constructor
  · intro Y A _ aj S n y p₀ p₁ hdeg
    have hsub : ∀ p : Y, ∑ i ∈ S, n i • (aj (y i) - aj p) = ∑ i ∈ S, n i • aj (y i) := by
      intro p
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hdeg, zero_zsmul, sub_zero]
    rw [hsub p₀, hsub p₁]
  · intro R _ a b c d e x y z t h
    calc (t ^ 2 * z) ^ 2 = t ^ 4 * z ^ 2 := by ring
      _ = t ^ 4 * (a * x ^ 4 + b * x ^ 3 * y + c * x ^ 2 * y ^ 2 + d * x * y ^ 3 + e * y ^ 4) := by rw [h]
      _ = a * (t * x) ^ 4 + b * (t * x) ^ 3 * (t * y) + c * (t * x) ^ 2 * (t * y) ^ 2 +
          d * (t * x) * (t * y) ^ 3 + e * (t * y) ^ 4 := by ring
