import OMAStatements.S_mo_342805
import Mathlib

open OMA.S_mo_342805 in
theorem OMA.solution : type_of% @OMA.S_mo_342805.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r a b c d p hr
    simp only [rescale, actSL, Prod.mk.injEq, true_and]
    rw [mul_sub, one_mul, ← mul_div_assoc, mul_div_mul_left _ _ hr]
  · intro r lam mu p hr
    simp only [rescale, actHeis, Prod.mk.injEq, true_and]
    rw [mul_add, mul_div_cancel₀ _ hr, div_one]
  · intro r a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ p hr h1 h2 hD hE
    obtain ⟨t, z, s⟩ := p
    simp only at hD hE
    have key : c₁ * ((a₂ * t + b₂) / (c₂ * t + d₂)) + d₁ =
        ((c₁ * a₂ + d₁ * c₂) * t + (c₁ * b₂ + d₁ * d₂)) / (c₂ * t + d₂) := by
      rw [eq_div_iff hD, add_mul, mul_assoc, div_mul_cancel₀ _ hD]
      ring
    have key2 : a₁ * ((a₂ * t + b₂) / (c₂ * t + d₂)) + b₁ =
        ((a₁ * a₂ + b₁ * c₂) * t + (a₁ * b₂ + b₁ * d₂)) / (c₂ * t + d₂) := by
      rw [eq_div_iff hD, add_mul, mul_assoc, div_mul_cancel₀ _ hD]
      ring
    simp only [actSL, Prod.mk.injEq]
    rw [key, key2]
    have h3 : c₂ * ((c₁ * a₂ + d₁ * c₂) * t + (c₁ * b₂ + d₁ * d₂)) + c₁ =
        (c₁ * a₂ + d₁ * c₂) * (c₂ * t + d₂) := by
      linear_combination (-c₁) * h2
    generalize (c₁ * a₂ + d₁ * c₂) * t + (c₁ * b₂ + d₁ * d₂) = E at *
    generalize c₂ * t + d₂ = D at *
    refine ⟨div_div_div_cancel_right₀ hD _ _, div_div_div_cancel_right₀ hD _ _, ?_⟩
    have h4 : c₂ * z ^ 2 / (r * D) + c₁ * (z / D) ^ 2 / (r * (E / D)) =
        (c₁ * a₂ + d₁ * c₂) * z ^ 2 / (r * E) := by
      have e1 : c₂ * z ^ 2 / (r * D) + c₁ * (z / D) ^ 2 / (r * (E / D)) =
          (c₂ * E + c₁) * z ^ 2 / (r * D * E) := by
        field_simp
      rw [e1, h3]
      field_simp
    rw [← h4]
    ring
  · intro r k mu hr
    refine ⟨k * mu, ?_⟩
    have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    push_cast
    rw [mul_assoc, mul_div_cancel_left₀ _ this]
  · intro r a b c d p hr hr1 hc hz hD h
    simp only [actSL, Prod.mk.injEq, true_and] at h
    have h' := sub_right_injective h
    rw [div_eq_div_iff (mul_ne_zero hr hD) (mul_ne_zero one_ne_zero hD)] at h'
    have h5 := mul_left_cancel₀ (mul_ne_zero hc (pow_ne_zero 2 hz)) h'
    exact hr1 (mul_right_cancel₀ hD h5).symm
