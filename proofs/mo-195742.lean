import OMAStatements.S_mo_195742
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_195742.main := by
  dsimp only
  constructor
  · intro a0 a1 b0 b1 b0' b1' c ha0
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [ha0]; ring
    · field_simp [ha0]; ring
    · field_simp [ha0]; ring
    · intro h1 h2
      have hneg : (a1 * (-b0) - a0 * (-b1)) / a0 ^ 2 = -((a1 * b0 - a0 * b1) / a0 ^ 2) := by
        field_simp [ha0]; ring
      linarith
  · intro ι s μ x hpos
    have hne : ∑ i ∈ s, μ i ≠ 0 := hpos.ne'
    constructor
    · refine ⟨(∑ i ∈ s, μ i * x i) / (∑ i ∈ s, μ i), ?_, ?_⟩
      · simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_div_cancel₀ _ hne, sub_self]
      · intro b hb
        simp_rw [mul_sub] at hb
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sub_eq_zero] at hb
        exact (eq_div_iff hne).mpr (by linarith)
    · exact ⟨fun h ↦ by rw [h, zero_div], fun h ↦ by rwa [div_eq_zero_iff, or_iff_left hne] at h⟩
