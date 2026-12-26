import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1_H1_R1

/-!
Split H1 interval 2 ≤ n at n = 302.
-/

namespace OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1_H1_R1_H1_R1

open Mandelbrot

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → ∀ x ∈ frontier (multibrotSet n), ∀ t : ℝ, 0 < t →
    ∃ (a : ℂ) (p : ℕ), 0 < p ∧ (fun z : ℂ => z ^ n + a)^[p] 0 = 0 ∧ dist a x < t

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → ∀ x ∈ frontier (multibrotSet n), ∀ t : ℝ, 0 < t →
    ∃ (a : ℂ) (p : ℕ), 0 < p ∧ (fun z : ℂ => z ^ n + a)^[p] 0 = 0 ∧ dist a x < t

theorem main : H1 → H2 → OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1_H1_R1_H1_R1
