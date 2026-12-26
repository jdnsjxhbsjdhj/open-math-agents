import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3
import Mathlib

/-
Credit: @Rexarrior.

At order n and integral radius R, the only cancellation needed is in a
finite interval of Dirichlet indices. Both omitted ends are controlled by
2^(-n) times the absolute sum at s = 3. In particular the remaining signed
estimate requires no infinite sums or continuation of an L-function.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R2

open NumberField Filter

/-- Eventual cancellation in the finite middle interval, at each integer radius. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    ∀ R : ℕ, 0 < R → ∀ᶠ n : ℕ in atTop,
      let a := fun k : ℕ => (E.LFunction k : ℂ)
      let W := (Finset.range ((4*R)^(2*n))).filter (fun j => 2^n < j^(4*R))
      ‖(∑ m ∈ W, LSeries.term (LSeries.logMul^[n] a) 4 m) / (n.factorial : ℂ)‖ *
        (R : ℝ)^n ≤ 1

/-- Exponentially accurate truncation at both ends, over every number field. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∀ R : ℕ, 0 < R → ∀ n : ℕ,
      let a := fun k : ℕ => (E.LFunction k : ℂ)
      let W := (Finset.range ((4*R)^(2*n))).filter (fun j => 2^n < j^(4*R))
      ‖(LSeries (LSeries.logMul^[n] a) 4 -
        ∑ m ∈ W, LSeries.term (LSeries.logMul^[n] a) 4 m) / (n.factorial : ℂ)‖ *
        (R : ℝ)^n ≤ (1/2:ℝ)^n * ∑' m, ‖LSeries.term a 3 m‖

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3.H4 := by
  intro middle outside K _ _ _ E _ hr hc r
  let a := fun k : ℕ => (E.LFunction k : ℂ)
  let A (n : ℕ) := LSeries (LSeries.logMul^[n] a) 4 / (n.factorial : ℂ)
  let T := ∑' m, ‖LSeries.term a 3 m‖
  have ht : 0 ≤ T := tsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨R,hR⟩ := exists_nat_gt (r : ℝ)
  have hRp : 0 < R := by exact_mod_cast (r.coe_nonneg.trans_lt hR)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (middle K E hr hc R hRp)
  obtain ⟨D,hD⟩ := (((Finset.range N).finite_toSet).image
    (fun n => ‖A n‖ * (r:ℝ)^n)).bddAbove
  refine ⟨max D (1+T), fun n => ?_⟩
  change ‖A n‖ * (r:ℝ)^n ≤ _
  rcases lt_or_ge n N with hn | hn
  · exact (hD ⟨n,Finset.mem_range.mpr hn,rfl⟩).trans (le_max_left _ _)
  let W := (Finset.range ((4*R)^(2*n))).filter (fun j => 2^n < j^(4*R))
  let B := (∑ m ∈ W, LSeries.term (LSeries.logMul^[n] a) 4 m) / (n.factorial : ℂ)
  have hmid : ‖B‖ * (R:ℝ)^n ≤ 1 := hN n hn
  have hout : ‖A n - B‖ * (R:ℝ)^n ≤ (1/2:ℝ)^n * T := by
    dsimp only [A, B]
    rw [← sub_div]
    exact outside K E R hRp n
  apply le_trans _ (le_max_right _ _)
  calc
    _ ≤ ‖A n‖ * (R:ℝ)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.coe_nonneg hR.le _) (norm_nonneg _)
    _ ≤ (‖B‖ + ‖A n - B‖) * (R:ℝ)^n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [add_sub_cancel] using norm_add_le B (A n - B)
    _ ≤ 1 + T := by
      rw [add_mul]
      exact add_le_add hmid (hout.trans (mul_le_of_le_one_left ht
        (pow_le_one₀ (by norm_num) (by norm_num))))

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R2
