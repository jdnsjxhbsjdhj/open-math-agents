import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R3

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R3_H2_R1

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 300 → ∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ),
    (∀ i : Fin N, 0 ≤ r i) ∧
    (frontier (Mandelbrot.multibrotSet n) ∩ {c : ℂ | 0 ≤ c.im} ⊆
      ⋃ i : Fin N, Metric.closedBall (z i) (r i)) ∧
    (∑ i : Fin N, r i ^ 2 ≤ 1 / ((m : ℝ) + 1))

def H2 : Prop :=
  ∀ n m : ℕ, 300 < n → ∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ),
    (∀ i : Fin N, 0 ≤ r i) ∧
    (frontier (Mandelbrot.multibrotSet n) ∩ {c : ℂ | 0 ≤ c.im} ⊆
      ⋃ i : Fin N, Metric.closedBall (z i) (r i)) ∧
    (∑ i : Fin N, r i ^ 2 ≤ 1 / ((m : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R3.H2 := by
  intro h1 h2 n m
  by_cases hle : n ≤ 300
  · exact h1 n m hle
  · exact h2 n m (by omega)

end OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R3_H2_R1
