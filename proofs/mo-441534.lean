import OMAStatements.S_mo_441534
import Mathlib

namespace OMA.P_mo_441534

open OMA.S_mo_441534

end OMA.P_mo_441534

open OMA.P_mo_441534 OMA.S_mo_441534 in
theorem OMA.solution : type_of% @OMA.S_mo_441534.main := by
  intro ι A _ f g α β m i j k l B₀ B₁ B₂ B₃ _ _ _ _ d₀ δ₀ d₁ δ₁ d₂ δ₂ x u v
  refine ⟨by unfold cechD1 cechD0; abel, by unfold cechD2 cechD1; abel, ?_, ?_, ?_, ?_⟩
  · intro hcoc
    constructor
    · have h := hcoc i j k
      rw [← Complex.exp_add] at h
      have hdiv : Complex.exp (2 * Real.pi * Complex.I * ((α i j + α j k - α i k : ℝ) : ℂ)) = 1 := by
        have hsum : 2 * Real.pi * Complex.I * (α i j : ℂ) + 2 * Real.pi * Complex.I * (α j k : ℂ) =
            2 * Real.pi * Complex.I * ((α i j + α j k - α i k : ℝ) : ℂ) +
              2 * Real.pi * Complex.I * (α i k : ℂ) := by push_cast; ring
        rw [hsum, Complex.exp_add] at h
        have hne : Complex.exp (2 * Real.pi * Complex.I * (α i k : ℂ)) ≠ 0 := Complex.exp_ne_zero _
        exact mul_right_cancel₀ hne (by simpa using h)
      rw [Complex.exp_eq_one_iff] at hdiv
      rcases hdiv with ⟨n, hn⟩
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hceq : ((α i j + α j k - α i k : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
        apply mul_left_cancel₀ h2pi
        rw [hn]; push_cast; ring
      refine ⟨n, ?_⟩
      unfold cechD1
      have hreq : α i j + α j k - α i k = (n : ℝ) := by exact_mod_cast hceq
      linarith
    · unfold cechD2 cechD1; ring
  · unfold cechD1; push_cast; ring
  · unfold cechD1; ring
  · intro hd10 hδ10 hd21 hδ21 hcm1 hcm2
    have h0_d : d₁ (d₀ x) = 0 := DFunLike.congr_fun hd10 x
    have h0_δ : δ₁ (δ₀ x) = 0 := DFunLike.congr_fun hδ10 x
    have hc1 : d₁ (δ₀ x) = δ₁ (d₀ x) := DFunLike.congr_fun hcm1 x
    have h1_d : ∀ w, d₂ (d₁ w) = 0 := fun w => DFunLike.congr_fun hd21 w
    have h1_δ : ∀ w, δ₂ (δ₁ w) = 0 := fun w => DFunLike.congr_fun hδ21 w
    have hc2 : ∀ w, d₂ (δ₁ w) = δ₂ (d₁ w) := fun w => DFunLike.congr_fun hcm2 w
    refine ⟨⟨h0_δ, ?_, ?_⟩, ⟨h1_δ u, ?_, ?_, ?_⟩⟩
    · rw [map_neg, hc1]; abel
    · rw [map_neg, neg_neg, h0_d]
    · rw [map_add, h1_δ v, zero_add, hc2 u, sub_self]
    · rw [map_neg, map_add, h1_d u, add_zero, hc2 v]; abel
    · rw [map_neg, neg_neg, h1_d v]
