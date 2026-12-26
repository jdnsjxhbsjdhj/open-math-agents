import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3
import Mathlib

-- Credit: @bigdegenenergy

/-!
Major arc / minor arc split of the short exponential sum bound for
non-pretentious multiplicative functions (Matomaki, Radziwill and Tao,
arXiv:1503.05121, proof of Theorem 1.3).

A frequency `α` lies on the major arcs when `‖q α‖ ≤ Q / L`
for some `1 ≤ q ≤ Q`.

* `H1` (major arcs): for every fixed `Q`, the bound holds on the major arcs
  for multiplicative functions that are far from all twisted characters.
  This is where the non-pretentiousness hypothesis is used.
* `H2` (minor arcs): for a large enough `Q`, the bound holds off the major
  arcs for every 1-bounded completely multiplicative function, with no
  pretentiousness hypothesis (Daboussi / Montgomery-Vaughan type estimate).

The glue picks `Q` from `H2`, then `K` from `H1` at that `Q`, and splits on
whether `α` lies on the major arcs.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1

open Finset Filter Topology
open scoped ComplexConjugate

/-- Major arcs: the bound for non-pretentious multiplicative functions. -/
def H1 : Prop :=
  ∀ e : ℝ, 0 < e → ∀ Q : ℕ, ∃ K : ℝ, ∃ M : ℕ, ∀ᶠ X : ℕ in atTop,
    ∀ L : ℕ, M ≤ L → L ≤ X → ∀ f : ℕ → ℂ,
    (∀ n, ‖f n‖ ≤ 1) → (∀ a b, f (a*b) = f a * f b) →
    (∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1/125 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ X →
      K ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \ ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)), (1 - (f p * conj (χ (p : ZMod q) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ)) →
    ∀ α : ℝ, (∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ a : ℤ, |(q : ℝ) * α - (a : ℝ)| ≤ (Q : ℝ) / (L : ℝ)) → (∑ v ∈ range X, ‖∑ r ∈ range L,
      f (v+r+1) * Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖) ≤
      e * (L : ℝ) * (X : ℝ)

/-- Minor arcs: the bound for every 1-bounded completely multiplicative function. -/
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ Q : ℕ, ∃ M : ℕ, ∀ᶠ X : ℕ in atTop,
    ∀ L : ℕ, M ≤ L → L ≤ X → ∀ f : ℕ → ℂ,
    (∀ n, ‖f n‖ ≤ 1) → (∀ a b, f (a*b) = f a * f b) →
    ∀ α : ℝ, ¬ (∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ a : ℤ, |(q : ℝ) * α - (a : ℝ)| ≤ (Q : ℝ) / (L : ℝ)) → (∑ v ∈ range X, ‖∑ r ∈ range L,
      f (v+r+1) * Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖) ≤
      e * (L : ℝ) * (X : ℝ)

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3.H1 := by
  intro hmaj hmin e he
  obtain ⟨Q, M2, h2⟩ := hmin e he
  obtain ⟨K, M1, h1⟩ := hmaj e he Q
  refine ⟨K, max M1 M2, ?_⟩
  filter_upwards [h1, h2] with X hx1 hx2
  intro L hL hLX f hf hmul hK α
  by_cases hm : (∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ a : ℤ, |(q : ℝ) * α - (a : ℝ)| ≤ (Q : ℝ) / (L : ℝ))
  · exact hx1 L (le_trans (le_max_left _ _) hL) hLX f hf hmul hK α hm
  · exact hx2 L (le_trans (le_max_right _ _) hL) hLX f hf hmul α hm

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1
