import OMAReductions.R_Erdos967_erdos_967_variants_finite_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Erdos967_erdos_967_variants_finite_R2_H1_R1

open MvPolynomial

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → p.Prime → q.Prime → p ≠ q → ∀ t : ℝ, t ≠ 0 →
    ¬ (IsAlgebraic ℚ ((p : ℂ) ^ ((t : ℂ) * Complex.I)) ∧
      IsAlgebraic ℚ ((q : ℂ) ^ ((t : ℂ) * Complex.I)))

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → p.Prime → q.Prime → p ≠ q → ∀ t : ℝ, t ≠ 0 →
    ¬ (IsAlgebraic ℚ ((p : ℂ) ^ ((t : ℂ) * Complex.I)) ∧
      IsAlgebraic ℚ ((q : ℂ) ^ ((t : ℂ) * Complex.I)))

theorem main : H1 → H2 → OMA.R_Erdos967_erdos_967_variants_finite_R2.H1 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_Erdos967_erdos_967_variants_finite_R2_H1_R1
