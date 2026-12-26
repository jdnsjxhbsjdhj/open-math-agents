import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_nonsingular_nsmul_eq_zero_and_two_nsmul_ne_zero_of_eval_prePsi_eq_zero.lean
-- The quadratic lifting argument is adapted from Fermat's Last Theorem in Lean 4,
-- copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# A point of order five via the duplication map

The x-coordinate of doubling is x − u/d, where u is the 3-division
polynomial and d is the square of the tangent denominator. The polynomial
d⁴ − l u d² + u³ has degree twelve and every root has exact period two
under this map. Thus 4P has the same abscissa as P. The positive sign
would give 3P = 0 and make the abscissa fixed, so 4P = −P.
-/

namespace PeriodTwo

open Polynomial WeierstrassCurve

noncomputable section

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
variable (E : WeierstrassCurve K) [E.IsElliptic]

private def tangent (x : K) := 6 * x ^ 2 + E.b₂ * x + E.b₄

private lemma relation (x : K) :
    4 * E.Ψ₃.eval x = (12 * x + E.b₂) * E.Ψ₂Sq.eval x - tangent E x ^ 2 := by
  simp only [Ψ₃, Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  linear_combination E.b_relation

private lemma liftX (x : K) : ∃ y : K, E.toAffine.Nonsingular x y := by
  let q : K[X] := X ^ 2 + C (E.a₁ * x + E.a₃) * X - C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)
  have hq : q.degree = 2 := by unfold q; compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q (by rw [hq]; norm_num)
  refine ⟨y, Affine.equation_iff_nonsingular.mp ?_⟩
  rw [Affine.equation_iff]
  simp only [q, IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hy
  linear_combination hy

private lemma denom {x y : K} (h : E.toAffine.Nonsingular x y) :
    E.Ψ₂Sq.eval x = (y - E.toAffine.negY x y) ^ 2 := by
  have he := (Affine.equation_iff ..).mp h.1
  simp only [Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_X, eval_C, b₂, b₄, b₆, Affine.negY]
  linear_combination -4 * he

private lemma no_common (x : K) (hd : E.Ψ₂Sq.eval x = 0) (hu : E.Ψ₃.eval x = 0) :
    False := by
  obtain ⟨y, hy⟩ := liftX E x
  have hr := relation E x
  rw [hd, hu] at hr
  have hl : tangent E x = 0 := sq_eq_zero_iff.mp (by linear_combination hr)
  rw [denom E hy] at hd
  have he := sub_eq_zero.mp (sq_eq_zero_iff.mp hd)
  rcases ((Affine.nonsingular_iff ..).mp hy).2 with hn | hn
  · apply hn
    simp only [tangent, b₂, b₄] at hl
    unfold Affine.negY at he
    linear_combination (1 / 2 : K) * (E.a₁ * he - hl)
  · exact hn he

variable [DecidableEq K]

private lemma double_x {x y : K} (h : E.toAffine.Nonsingular x y) (hd : E.Ψ₂Sq.eval x ≠ 0) :
    ∃ (z : K) (hz : E.toAffine.Nonsingular (x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x) z),
      Affine.Point.some x y h + Affine.Point.some x y h = Affine.Point.some _ z hz := by
  have hy : y ≠ E.toAffine.negY x y := fun he => hd (by rw [denom E h, sub_eq_zero.mpr he]; norm_num)
  have hg : y - E.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have hx : E.toAffine.addX x x (E.toAffine.slope x x y y) =
      x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x := by
    rw [Affine.addX, Affine.slope_of_Y_ne rfl hy, denom E h]
    have hr := relation E x
    rw [denom E h] at hr
    simp only [tangent, b₂, b₄, Affine.negY] at hr
    field_simp
    unfold Affine.negY
    linear_combination (1 / 4 : K) * hr
  rw [← hx]
  exact ⟨_, _, Affine.Point.add_self_of_Y_ne (h₁ := h) hy⟩

private lemma cycle :
    ∃ x : K, E.Ψ₂Sq.eval x ≠ 0 ∧
      let z := x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x
      z ≠ x ∧ E.Ψ₂Sq.eval z ≠ 0 ∧ z - E.Ψ₃.eval z / E.Ψ₂Sq.eval z = x := by
  let l : K[X] := 6 * X ^ 2 + C E.b₂ * X + C E.b₄
  let g := E.Ψ₂Sq ^ 4 - l * E.Ψ₃ * E.Ψ₂Sq ^ 2 + E.Ψ₃ ^ 3
  have hg : g.degree = 12 := by
    unfold g l
    rw [Ψ₂Sq, Ψ₃]
    compute_degree!
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root g (by rw [hg]; norm_num)
  have he : E.Ψ₂Sq.eval x ^ 4 - tangent E x * E.Ψ₃.eval x * E.Ψ₂Sq.eval x ^ 2 +
      E.Ψ₃.eval x ^ 3 = 0 := by
    simpa only [IsRoot, g, l, tangent, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_C, eval_ofNat] using hx
  have hd : E.Ψ₂Sq.eval x ≠ 0 := by
    intro h
    apply no_common E x h
    simpa [h] using he
  have hu : E.Ψ₃.eval x ≠ 0 := by
    intro h
    apply hd
    simpa [h] using he
  refine ⟨x, hd, ?_⟩
  let t := -(E.Ψ₃.eval x / E.Ψ₂Sq.eval x)
  have hshift (r : K) : E.Ψ₃.eval (x + r) - r * E.Ψ₂Sq.eval (x + r) =
      E.Ψ₃.eval x + 2 * E.Ψ₂Sq.eval x * r + tangent E x * r ^ 2 - r ^ 4 := by
    simp only [Ψ₃, Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  have hh : E.Ψ₃.eval (x + t) = t * E.Ψ₂Sq.eval (x + t) := by
    rw [← sub_eq_zero, hshift]
    unfold t
    field_simp
    linear_combination -E.Ψ₃.eval x * he
  have hd' : E.Ψ₂Sq.eval (x + t) ≠ 0 := fun h =>
    no_common E _ h (by rw [hh, h, mul_zero])
  simp only [sub_eq_add_neg]
  change x + t ≠ x ∧ E.Ψ₂Sq.eval (x + t) ≠ 0 ∧
    x + t + -(E.Ψ₃.eval (x + t) / E.Ψ₂Sq.eval (x + t)) = x
  refine ⟨fun h => (neg_ne_zero.mpr (div_ne_zero hu hd)) (add_left_cancel (h.trans (add_zero x).symm)), hd', ?_⟩
  rw [hh, mul_div_cancel_right₀ _ hd', ← sub_eq_add_neg, add_sub_cancel_right]

theorem exists_five : ∃ P : E.toAffine.Point, P ≠ 0 ∧ (5 : ℕ) • P = 0 := by
  obtain ⟨x, hd, hn, hd', he⟩ := cycle E
  obtain ⟨y, h⟩ := liftX E x
  obtain ⟨z, hz, htwo⟩ := double_x E h hd
  obtain ⟨w, hw, hfour⟩ := double_x E hz hd'
  let P := Affine.Point.some x y h
  have hp : P ≠ 0 := Affine.Point.some_ne_zero _
  refine ⟨P, hp, ?_⟩
  rw [← htwo] at hfour
  rcases (Affine.Point.X_eq_iff (h₁ := hw) (h₂ := h)).mp he with eq | eq
  · exfalso
    apply hn
    apply (Affine.Point.X_eq_iff (h₁ := hz) (h₂ := h)).mpr
    right
    rw [← htwo]
    apply eq_neg_of_add_eq_zero_left
    change P + P + P = 0
    change P + P + (P + P) = _ at hfour
    have h3 : P + P + P + P = 0 + P := by rw [add_assoc (P + P) P P, hfour, eq, zero_add]
    exact add_right_cancel h3
  · change (5 : ℕ) • P = 0
    calc
      _ = (P + P + (P + P)) + P := by abel
      _ = 0 := by rw [hfour, eq, neg_add_cancel]

end
end PeriodTwo

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro K f c a d E hE
  exact PeriodTwo.exists_five E
