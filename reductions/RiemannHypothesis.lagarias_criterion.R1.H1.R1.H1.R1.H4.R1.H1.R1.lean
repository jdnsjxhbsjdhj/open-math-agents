import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Reduction R1 of `RiemannHypothesis.lagarias_criterion.R1.H1.R1.H1.R1.H4.R1.H1`

Reduces the conditional upper estimate for the finite prime benchmark under RH via
exact Abel summation for the first Mertens weight `(log t + 1) / (t ^ 2 * (log t) ^ 2)`
and the Euler-product correction series `∑' p, -(log (1 - 1/p) + 1/p)`:
* `H1`: Unconditional exact finite Abel identity on `[2, H]`.
* `H2`: Mertens-Abel constant identity and `Ioi 2` integrability under RH.
* `H3`: First weighted Chebyshev `theta` tail upper bound on `Ioi H` under RH.
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H4_R1_H1_R1

open Real Finset MeasureTheory

/-- Unconditional exact finite Abel identity on `[2, H]` for the first Mertens kernel. -/
def H1 : Prop := ∀ H : ℝ, 2 ≤ H →
  (∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ) - log p / (H * log H))) + H / (H * log H) =
    log (log H) + ((log 2)⁻¹ - log (log 2)) +
      ∫ t in Set.Ioc 2 H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (Chebyshev.theta t - t)

/-- Mertens-Abel constant identity and integrability of the weighted `theta(t) - t` kernel on `(2, ∞)` under RH. -/
def H2 : Prop := RiemannHypothesis →
  (∑' p : ℕ, if p.Prime then -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) else 0) +
    ((log 2)⁻¹ - log (log 2)) +
    (∫ t in Set.Ioi (2 : ℝ), ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (Chebyshev.theta t - t)) =
    eulerMascheroniConstant ∧
  IntegrableOn (fun t : ℝ => ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (Chebyshev.theta t - t)) (Set.Ioi 2)

/-- First weighted Chebyshev `theta` tail upper bound on `(H, ∞)` under RH. -/
def H3 : Prop := RiemannHypothesis → ∀ H : ℝ, exp 30 < H →
  (∫ t in Set.Ioi H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (t - Chebyshev.theta t)) <
    (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (log H)⁻¹)

section Helpers

private lemma euler_term_nonneg (p : ℕ) :
    0 ≤ (if p.Prime then -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) else 0) := by
  split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hpos : 0 < 1 - 1 / (p : ℝ) := by
      have h1 : 1 / (p : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hlog := Real.log_le_sub_one_of_pos hpos
    linarith
  · exact le_rfl

private lemma euler_term_le_two_div_sq (p : ℕ) :
    (if p.Prime then -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) else 0) ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := by
  split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hx_le : 1 / (p : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hp2
    have h1mx : (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by linarith
    have hinv_pos : 0 < (1 - 1 / (p : ℝ))⁻¹ := inv_pos.mpr (by linarith)
    have hlog := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hlog
    have halg : (1 - 1 / (p : ℝ))⁻¹ - 1 - 1 / (p : ℝ) =
        ((1 / (p : ℝ)) ^ 2) / (1 - 1 / (p : ℝ)) := by
      set x : ℝ := 1 / (p : ℝ)
      have hne1 : 1 - x ≠ 0 := by linarith
      field_simp [hne1]
      ring
    have hbound : ((1 / (p : ℝ)) ^ 2) / (1 - 1 / (p : ℝ)) ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := by
      rw [div_le_iff₀ (by linarith)]
      have : (1 / (p : ℝ)) ^ 2 = ((p : ℝ) ^ 2)⁻¹ := by rw [one_div, inv_pow]
      rw [this]
      nlinarith [inv_nonneg.mpr (sq_nonneg (p : ℝ))]
    linarith
  · positivity

private lemma summable_euler_term :
    Summable (fun p : ℕ => if p.Prime then -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) else 0) := by
  have hdom : Summable (fun p : ℕ => 2 * ((p : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 2
  exact Summable.of_nonneg_of_le euler_term_nonneg euler_term_le_two_div_sq hdom

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro hAbel hMertens hTail rh H hH T hT
  have h2H : (2 : ℝ) ≤ H := by
    have := Real.add_one_le_exp (30 : ℝ)
    linarith
  let g : ℕ → ℝ := fun p => if p.Prime then -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) else 0
  have hT_eq : (∑ p ∈ T, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) = ∑ p ∈ T, g p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    dsimp [g]
    rw [if_pos (hT p hp)]
  have hT_le : (∑ p ∈ T, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) ≤ ∑' p : ℕ, g p := by
    rw [hT_eq]
    exact summable_euler_term.sum_le_tsum T (fun p _ => euler_term_nonneg p)
  obtain ⟨hconst, hint⟩ := hMertens rh
  let f : ℝ → ℝ := fun t => ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (Chebyshev.theta t - t)
  have hsplit : (∫ t in Set.Ioi (2 : ℝ), f t) - (∫ t in Set.Ioi H, f t) =
      ∫ t in Set.Ioc 2 H, f t := by
    simpa only [intervalIntegral.integral_of_le h2H] using
      intervalIntegral.integral_Ioi_sub_Ioi hint h2H
  have hneg : -(∫ t in Set.Ioi H, f t) =
      ∫ t in Set.Ioi H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (t - Chebyshev.theta t) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    dsimp [f]
    ring
  have hab := hAbel H h2H
  have ht := hTail rh H hH
  change (∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ) - log p / (H * log H))) + H / (H * log H) =
    log (log H) + ((log 2)⁻¹ - log (log 2)) + ∫ t in Set.Ioc 2 H, f t at hab
  change (∑' p : ℕ, g p) + ((log 2)⁻¹ - log (log 2)) + (∫ t in Set.Ioi (2 : ℝ), f t) =
    eulerMascheroniConstant at hconst
  linarith only [hT_le, hab, hconst, hsplit, hneg, ht]

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H4_R1_H1_R1
