import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H2_R1

/-!
Split tail 3 ≤ n at n = 303.
-/

namespace OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H2_R1_H2_R1

open MeasureTheory Mandelbrot Metric Set Complex Real

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 303 → volume {c : ℂ | c ∈ frontier (multibrotSet n) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z ^ n + c)^[k] 0‖ < ε) ∧
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / ((n : ℝ) - 1) ∧
        c = (‖c‖ : ℂ) * Complex.exp (θ * Complex.I)} = 0

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → volume {c : ℂ | c ∈ frontier (multibrotSet n) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z ^ n + c)^[k] 0‖ < ε) ∧
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / ((n : ℝ) - 1) ∧
        c = (‖c‖ : ℂ) * Complex.exp (θ * Complex.I)} = 0

theorem main : H1 → H2 → OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 303
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H2_R1_H2_R1
