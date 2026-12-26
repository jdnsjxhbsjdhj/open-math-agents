import OMAReductions.R_oeis_a379151_R2_H1_R1
import Mathlib

/-!
# Paired dyadic phases for the Catalan sine sums
Credit: @Zihanbubu. Source: https://oeis.org/A379151.
We use the odd frequencies of the R2 reduction by @wwise657.

Cauchy-Schwarz over rows costs a factor of n. The double cosine sum for a row
is the squared modulus of the row exponential sum, dominating
the squared imaginary part. Only differences of dyadic phases
remain. The diagonal contributes just n(n+1), and we do not
require uniformity in the frequency or row-by-row cancellation.
-/

namespace OMA.R_oeis_a379151_R2_H1_R1_H1_R1
open Filter Finset OMA.S_oeis_a379151
open scoped Topology

def H1 : Prop :=
  ∀ (f : ℕ → ℕ → ℝ) (n : ℕ),
    (∑ k ∈ Icc 1 n, ∑ j ∈ range (2*k), Real.sin (f k j))^2 ≤
    (n : ℝ) * ((∑ k ∈ Icc 1 n, ∑ j ∈ range (2*k), ∑ l ∈ range (2*k),
       Real.cos (f k j - f k l)))

def H2 : Prop :=
  ∀ m : ℕ, m ≤ 300 →
    let f := fun k j : ℕ =>
      2 * Real.pi * (2 * m + 1 : ℝ) *
        ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1)
    Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, ∑ j ∈ range (2*k), ∑ l ∈ range (2*k),
       Real.cos (f k j - f k l)) / (n : ℝ)^3)
      atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_oeis_a379151_R2_H1_R1.H1 := by
  intro cs hd m hm
  let f := fun k j : ℕ =>
      2 * Real.pi * (2 * m + 1 : ℝ) *
        ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1)
  let D := fun n : ℕ => (∑ k ∈ Icc 1 n, ∑ j ∈ range (2*k), ∑ l ∈ range (2*k),
       Real.cos (f k j - f k l))
  let S := fun n : ℕ => ∑ k ∈ Icc 1 n, ∑ j ∈ range (2*k), Real.sin (f k j)
  have d : Tendsto (fun n => D n / (n : ℝ)^3) atTop (𝓝 0) := hd m hm
  have b := d.sqrt
  rw [Real.sqrt_zero] at b
  change Tendsto (fun n => S n / (n : ℝ)^2) atTop (𝓝 0)
  apply squeeze_zero_norm' _ b
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have key : S n ^ 2 ≤ (n : ℝ) * D n := cs f n
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  field_simp
  <;> nlinarith

end OMA.R_oeis_a379151_R2_H1_R1_H1_R1
