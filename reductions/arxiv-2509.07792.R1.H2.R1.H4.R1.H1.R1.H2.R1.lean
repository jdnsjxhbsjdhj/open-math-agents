import OMAReductions.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1_H2_R1

open Complex Filter Asymptotics Topology MeasureTheory

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ T : ℝ, 8 ≤ T →
    ‖(∫ t : ℝ in (2 : ℝ)..T, (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I)) *
          (n : ℂ) ^ (-(5 / 4 - t * I)) * (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) / (2 * Real.pi) -
        (if 2 * Real.pi * n ≤ T then (Real.log n : ℂ) ^ m else 0)‖ ≤
      C * ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m +
        (if Real.pi * n ≤ T then (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
          (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) else 0))

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ T : ℝ, 8 ≤ T →
    ‖(∫ t : ℝ in (2 : ℝ)..T, (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I)) *
          (n : ℂ) ^ (-(5 / 4 - t * I)) * (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) / (2 * Real.pi) -
        (if 2 * Real.pi * n ≤ T then (Real.log n : ℂ) ^ m else 0)‖ ≤
      C * ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m +
        (if Real.pi * n ≤ T then (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
          (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) else 0))

theorem main : H1 → H2 → OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1_H2_R1
