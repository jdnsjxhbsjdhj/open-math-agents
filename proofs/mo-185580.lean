import OMAStatements.S_mo_185580
import Mathlib

open OMA.S_mo_185580

theorem OMA.solution : type_of% @OMA.S_mo_185580.main := by
  have htw : ∀ (d l : ℤ) (r : ℕ), 1 ≤ r → OMA.S_mo_185580.slope (d + (r : ℤ) * l) r = OMA.S_mo_185580.slope d r + (l : ℚ) := by
    intro d l r hr
    unfold OMA.S_mo_185580.slope
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    push_cast
    field_simp [hr0]
  refine ⟨?_, htw, ?_, ?_, ?_⟩
  · intro d₁ d₂ r₁ r₂ hr₁ hr₂
    unfold OMA.S_mo_185580.slope
    have h1 : (0 : ℚ) < r₁ := by exact_mod_cast (by omega : 0 < r₁)
    have h2 : (0 : ℚ) < r₂ := by exact_mod_cast (by omega : 0 < r₂)
    have h12 : (0 : ℚ) < (r₁ : ℚ) + (r₂ : ℚ) := by linarith
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · rw [le_div_iff₀ h12]
      by_cases hle : (d₁ : ℚ) / (r₁ : ℚ) ≤ (d₂ : ℚ) / (r₂ : ℚ)
      · rw [min_eq_left hle]
        have hmul : (d₁ : ℚ) * (r₂ : ℚ) ≤ (d₂ : ℚ) * (r₁ : ℚ) := by
          rw [div_le_div_iff₀ h1 h2] at hle; exact hle
        rw [div_mul_eq_mul_div, div_le_iff₀ h1]; linarith
      · push Not at hle
        rw [min_eq_right hle.le]
        have hmul : (d₂ : ℚ) * (r₁ : ℚ) ≤ (d₁ : ℚ) * (r₂ : ℚ) := by
          rw [div_lt_div_iff₀ h2 h1] at hle; linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ h2]; linarith
    · rw [div_le_iff₀ h12]
      by_cases hle : (d₁ : ℚ) / (r₁ : ℚ) ≤ (d₂ : ℚ) / (r₂ : ℚ)
      · rw [max_eq_right hle]
        have hmul : (d₁ : ℚ) * (r₂ : ℚ) ≤ (d₂ : ℚ) * (r₁ : ℚ) := by
          rw [div_le_div_iff₀ h1 h2] at hle; exact hle
        rw [div_mul_eq_mul_div, le_div_iff₀ h2]; linarith
      · push Not at hle
        rw [max_eq_left hle.le]
        have hmul : (d₂ : ℚ) * (r₁ : ℚ) ≤ (d₁ : ℚ) * (r₂ : ℚ) := by
          rw [div_lt_div_iff₀ h2 h1] at hle; linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ h1]; linarith
    · intro hlt
      rw [div_lt_div_iff₀ h1 h2] at hlt
      exact ⟨(div_lt_div_iff₀ h1 h12).mpr (by linarith),
             (div_lt_div_iff₀ h12 h2).mpr (by linarith)⟩
  · intro d d' l r r' hr hr'
    rw [htw d' l r' hr', htw d l r hr]
    constructor <;> intro h <;> linarith
  · intro D R _ hneg hle
    simp only [OMA.S_mo_185580.slope, Int.cast_zero, Nat.cast_one, zero_div] at hle hneg
    linarith
  · intro g d r hr
    unfold curveChi OMA.S_mo_185580.slope
    have hrpos : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
    rw [div_le_iff₀ hrpos]
    constructor
    · intro h
      have hq : (d : ℚ) + (r : ℚ) * (1 - (g : ℚ)) ≤ 0 := by exact_mod_cast h
      linarith
    · intro h
      have hq : (d : ℚ) + (r : ℚ) * (1 - (g : ℚ)) ≤ 0 := by linarith
      exact_mod_cast hq
