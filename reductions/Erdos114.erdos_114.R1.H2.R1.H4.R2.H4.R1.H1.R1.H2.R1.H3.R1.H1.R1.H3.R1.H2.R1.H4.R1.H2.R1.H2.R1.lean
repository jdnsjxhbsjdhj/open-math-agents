import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
open Polynomial MeasureTheory Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ (τ : ℝ) (p : ℂ[X]), 0 < τ →
    p.Monic → p.natDegree = 8 → p.coeff 7 = 0 →
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let D : (ℝ → ℝ → ℝ) → ℝ := fun g =>
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    let Mb : ℂ → ℂ := fun w => w / (1 - Complex.I * (τ : ℂ) * w)
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    D (fun θ h => N (X ^ 8) Jr θ h - N (p) Jr θ h - N (X ^ 8) (Mb '' Jr) θ h +
        N (p) (Mb '' Jr) θ h) =
      (∫ ρ in Set.Ioo s τ⁻¹,
        ((S (p) ((ρ : ℂ) * Complex.exp (Complex.I * (Real.arcsin (τ * ρ) : ℂ))) -
            ρ ^ (1 / (8 : ℝ) - 1)) +
         (S (p) ((ρ : ℂ) * Complex.exp
            (Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
            ρ ^ (1 / (8 : ℝ) - 1))) /
          Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
      (∫ r in Set.Ioi (3 : ℝ),
        ((S (p) (r : ℂ) - r ^ (1 / (8 : ℝ) - 1)) +
         (S (p) ((-r : ℝ) : ℂ) - r ^ (1 / (8 : ℝ) - 1))))

def H2 : Prop :=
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

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 τ p hτ hs hm hd hc hcv
  have he := h1 τ p hτ hm hd hc
  dsimp only at he ⊢
  rw [he]
  exact h2 τ p hτ hs hm hd hc hcv

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
