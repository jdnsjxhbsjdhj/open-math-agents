import OMAStatements.S_mo_319130
import Mathlib

namespace OMA.R_mo_319130_R1

def H1 : Prop :=
  ∀ (R : ℝ) (c : ℝ × ℝ), 1 ≤ R → R ≤ 2 →
    ({z : ℤ × ℤ | R ^ 2 ≤ ((z.1 : ℝ) - c.1) ^ 2 + ((z.2 : ℝ) - c.2) ^ 2 ∧
        ((z.1 : ℝ) - c.1) ^ 2 + ((z.2 : ℝ) - c.2) ^ 2 ≤ R ^ 2 + 1 / Real.pi}.ncard) ≤ 49

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (R : ℝ) (c : ℝ × ℝ), 2 < R →
    (({z : ℤ × ℤ | R ^ 2 ≤ ((z.1 : ℝ) - c.1) ^ 2 + ((z.2 : ℝ) - c.2) ^ 2 ∧
        ((z.1 : ℝ) - c.1) ^ 2 + ((z.2 : ℝ) - c.2) ^ 2 ≤ R ^ 2 + 1 / Real.pi}.ncard : ℕ) : ℝ) ≤
      C * R ^ ε

theorem main : H1 → H2 → type_of% @OMA.S_mo_319130.main := by
  intro h1 h2 ε hε
  obtain ⟨C₂, hC₂⟩ := h2 ε hε
  refine ⟨max 49 C₂, fun R c hR => ?_⟩
  rcases le_or_gt R 2 with hR2 | hR2
  · have hcard : (({z : ℤ × ℤ | R ^ 2 ≤ ((z.1 : ℝ) - c.1) ^ 2 + ((z.2 : ℝ) - c.2) ^ 2 ∧
        ((z.1 : ℝ) - c.1) ^ 2 + ((z.2 : ℝ) - c.2) ^ 2 ≤ R ^ 2 + 1 / Real.pi}.ncard : ℕ) : ℝ) ≤ 49 := by
      exact_mod_cast h1 R c hR hR2
    have hrpow : (1 : ℝ) ≤ R ^ ε := Real.one_le_rpow hR hε.le
    have hmax : (49 : ℝ) ≤ max 49 C₂ := le_max_left 49 C₂
    nlinarith
  · have hgt := hC₂ R c hR2
    have hrpow : (0 : ℝ) ≤ R ^ ε := Real.rpow_nonneg (by linarith) ε
    have hmax : C₂ ≤ max 49 C₂ := le_max_right 49 C₂
    nlinarith

end OMA.R_mo_319130_R1
