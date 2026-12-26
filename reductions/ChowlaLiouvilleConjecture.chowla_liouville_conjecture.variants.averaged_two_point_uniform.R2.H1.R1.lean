import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Short-interval Fourier energy for Liouville: L¹ major/minor arc split

The parent leaf asks for a uniform bound
`∑_{x<N} ‖∑_{r<2m} λ(b+x+r+1) e(α r)‖² ≤ ε m² N`.
Each inner sum has norm at most `2m`, so `‖S‖² ≤ 2m ‖S‖` and it suffices to bound the
L¹ sum `∑_{x<N} ‖S_x(α)‖` by `(ε/2) m N`. This is the shape of
Matomäki–Radziwiłł–Tao (arXiv:1503.05121), Theorem 1.3, whose proof splits the
frequencies `α` into major arcs (near `a/q` with `q ≤ Q`, at distance `≤ Q/(q m)`) and
minor arcs. We record that split.

* `H1` (minor arcs): for every `ε > 0` there is an arc parameter `Q` such that the L¹
  bound holds uniformly for all `α` that are NOT within `Q/m` of `ℤ/q` for any `q ≤ Q`.
* `H2` (major arcs): for every `ε > 0` and every fixed `Q`, the L¹ bound holds for all
  `α` with `|q α - a| ≤ Q/m` for some `1 ≤ q ≤ Q`, `a ∈ ℤ`, once `m` is large.

Both are consequences of the parent statement itself (Cauchy–Schwarz turns the L² bound
into an L¹ bound), so neither is false; together they give the parent by the trivial
pointwise bound `‖S‖ ≤ 2m`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1

open Finset Filter

/-- Minor arcs: L¹ short-interval cancellation of Liouville twisted by `e(α r)`. -/
def H1 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ Q M : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ m : ℕ, M ≤ m → 0 < m → m*m ≤ N → ∀ b : ℕ, b ≤ N → ∀ α : ℝ, ¬ (∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ a : ℤ, |(q : ℝ) * α - (a : ℝ)| ≤ (Q : ℝ) / (m : ℝ)) →
      (∑ x ∈ range N, ‖∑ r ∈ range (2*m),
        (ArithmeticFunction.liouville (b+x+r+1) : ℂ) *
          Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖) ≤
        e * (m : ℝ) * (N : ℝ)

/-- Major arcs: L¹ short-interval cancellation of Liouville twisted by `e(α r)`. -/
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → ∀ Q : ℕ, ∃ M : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ m : ℕ, M ≤ m → 0 < m → m*m ≤ N → ∀ b : ℕ, b ≤ N → ∀ α : ℝ, (∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ a : ℤ, |(q : ℝ) * α - (a : ℝ)| ≤ (Q : ℝ) / (m : ℝ)) →
      (∑ x ∈ range N, ‖∑ r ∈ range (2*m),
        (ArithmeticFunction.liouville (b+x+r+1) : ℂ) *
          Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖) ≤
        e * (m : ℝ) * (N : ℝ)

theorem norm_liouville_le_one (n : ℕ) : ‖(ArithmeticFunction.liouville n : ℂ)‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.liouville_apply hn]
    rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors n) with h | h <;>
      simp [h]

theorem norm_inner_le (m b x : ℕ) (α : ℝ) :
    ‖∑ r ∈ range (2*m), (ArithmeticFunction.liouville (b+x+r+1) : ℂ) *
        Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖ ≤ 2 * (m : ℝ) := by
  calc
    _ ≤ ∑ r ∈ range (2*m), ‖(ArithmeticFunction.liouville (b+x+r+1) : ℂ) *
        Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ range (2*m), (1 : ℝ) := by
      apply sum_le_sum
      intro r _
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact norm_liouville_le_one _
    _ = 2 * (m : ℝ) := by simp

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2.H1 := by
  intro hminor hmajor e he
  obtain ⟨Q, M1, h1⟩ := hminor (e/2) (by positivity)
  obtain ⟨M2, h2⟩ := hmajor (e/2) (by positivity) Q
  refine ⟨max M1 M2, ?_⟩
  filter_upwards [h1, h2] with N hN1 hN2
  intro m hm hm0 hmN b hb α
  have hL1 : (∑ x ∈ range N, ‖∑ r ∈ range (2*m),
        (ArithmeticFunction.liouville (b+x+r+1) : ℂ) *
          Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖) ≤
        (e/2) * (m : ℝ) * (N : ℝ) := by
    by_cases hα : (∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ a : ℤ, |(q : ℝ) * α - (a : ℝ)| ≤ (Q : ℝ) / (m : ℝ))
    · exact hN2 m ((le_max_right _ _).trans hm) hm0 hmN b hb α hα
    · exact hN1 m ((le_max_left _ _).trans hm) hm0 hmN b hb α hα
  have hmR : (0 : ℝ) ≤ m := by positivity
  calc
    _ ≤ ∑ x ∈ range N, (2 * (m : ℝ)) * ‖∑ r ∈ range (2*m),
        (ArithmeticFunction.liouville (b+x+r+1) : ℂ) *
          Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖ := by
      apply sum_le_sum
      intro x _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (norm_inner_le m b x α) (norm_nonneg _)
    _ = (2 * (m : ℝ)) * ∑ x ∈ range N, ‖∑ r ∈ range (2*m),
        (ArithmeticFunction.liouville (b+x+r+1) : ℂ) *
          Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖ := by
      rw [mul_sum]
    _ ≤ (2 * (m : ℝ)) * ((e/2) * (m : ℝ) * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hL1 (by positivity)
    _ = e * (m : ℝ)^2 * (N : ℝ) := by ring

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2_H1_R1
