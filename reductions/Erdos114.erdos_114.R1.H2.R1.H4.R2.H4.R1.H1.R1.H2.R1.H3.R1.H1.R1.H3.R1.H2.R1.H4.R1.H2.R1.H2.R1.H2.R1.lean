import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
open Polynomial MeasureTheory Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ p : ℂ[X], p.Monic → p.natDegree = 8 →
    Erdos114.lemniscateLength p ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) /
      Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2)

def H2 : Prop :=
  ∀ p : ℂ[X], p.Monic → 0 < p.natDegree →
    Continuous (fun t : ℂ => μH[1] {z : ℂ | ‖(p.scaleRoots t).eval z‖ = 1})

def H3 : Prop :=
  (∀ p : ℂ[X], p.Monic → p.natDegree = 8 →
    Erdos114.lemniscateLength p ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) /
      Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2)) →
  (∀ p : ℂ[X], p.Monic → 0 < p.natDegree →
    Continuous (fun t : ℂ => μH[1] {z : ℂ | ‖(p.scaleRoots t).eval z‖ = 1})) →
  ∀ (τ : ℝ) (p : ℂ[X]), 0 < τ → τ ≤ 1/790 →
    p.Monic → p.natDegree = 8 → p.coeff 7 = 0 →
    (∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ ≤ 1) →
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    (∫ ρ in Set.Ioo s τ⁻¹,
        ((S (p) ((ρ : ℂ) * Complex.exp (Complex.I * (Real.arcsin (τ * ρ) : ℂ))) -
            ρ ^ (1 / (8 : ℝ) - 1)) +
         (S (p) ((ρ : ℂ) * Complex.exp
            (Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
            ρ ^ (1 / (8 : ℝ) - 1))) /
          Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
      (∫ r in Set.Ioi (3 : ℝ),
        ((S (p) (r : ℂ) - r ^ (1 / (8 : ℝ) - 1)) +
         (S (p) ((-r : ℝ) : ℂ) - r ^ (1 / (8 : ℝ) - 1)))) ≤ (1/2:ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
