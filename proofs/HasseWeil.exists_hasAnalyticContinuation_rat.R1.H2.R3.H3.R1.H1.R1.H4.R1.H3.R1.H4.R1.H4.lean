import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/57f6d79c4c609154c288d279430d6cdccc375602/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.lean#L36-L208
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H1.lean#L34-L228
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_Affine_Point_finite_and_ncard_torsion_le_of_isNode.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_torsion_not_inZeroComponentAt_of_ne_residueChar.lean
-- Adapted from Fermat's Last Theorem in Lean 4. Copyright 2026 Anthropic, PBC. Apache-2.0.
-- Uses explicit singular coordinates, a common product formula for the
-- two tangent lines and Mathlib's base change on affine points.

open scoped Classical

namespace NodeCard

open WeierstrassCurve

section
variable {K : Type} [Field K]

private lemma singular_coordinates (W : WeierstrassCurve K) (hd : W.Δ = 0) (hu : W.c₄ ≠ 0) :
    ∃ x y : K,
      y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0 ∧
      W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 0 ∧
      2 * y + W.a₁ * x + W.a₃ = 0 := by
  by_cases h2 : (2 : K) = 0
  · haveI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
    have ha : W.a₁ ≠ 0 := by
      intro h
      apply hu
      rw [c₄_of_char_two, h]
      norm_num
    let x := W.a₃ / W.a₁
    let y := (x ^ 2 + W.a₄) / W.a₁
    have hx : W.a₁ * x = W.a₃ := by unfold x; field_simp
    have hy : W.a₁ * y = x ^ 2 + W.a₄ := by unfold y; field_simp
    refine ⟨x, y, ?_, ?_, ?_⟩
    · rw [Δ_of_char_two, b₈_of_char_two, ← hx] at hd
      rw [← hx]
      apply mul_left_cancel₀ (pow_ne_zero 6 ha)
      rw [mul_zero]
      linear_combination -hd + W.a₁ ^ 4 * (W.a₁ * y + x ^ 2 + W.a₄) * hy +
        W.a₁ ^ 4 * (W.a₁ ^ 3 * x * y + x ^ 4 + x ^ 2 * W.a₄ + W.a₄ ^ 2) * h2
    · linear_combination hy + (-(x ^ 2) - W.a₂ * x) * h2
    · linear_combination hx + (y + W.a₃) * h2
  · have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    have hδ : -W.b₂ ^ 3 * W.b₆ + W.b₂ ^ 2 * W.b₄ ^ 2 - 32 * W.b₄ ^ 3 -
        108 * W.b₆ ^ 2 + 36 * W.b₂ * W.b₄ * W.b₆ = 0 := by
      rw [Δ] at hd
      linear_combination 4 * hd + W.b₂ ^ 2 * W.b_relation
    let x := (18 * W.b₆ - W.b₂ * W.b₄) / W.c₄
    let y := -(W.a₁ * x + W.a₃) / 2
    have hy : 2 * y + W.a₁ * x + W.a₃ = 0 := by unfold y; field_simp; ring
    have hf : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
      unfold x
      field_simp [hu]
      simp only [c₄]
      linear_combination (-W.b₂ ^ 3 + 36 * W.b₂ * W.b₄ - 216 * W.b₆) * hδ
    have hg : 6 * x ^ 2 + W.b₂ * x + W.b₄ = 0 := by
      unfold x
      field_simp [hu]
      simp only [c₄]
      linear_combination -18 * hδ
    refine ⟨x, y, ?_, ?_, hy⟩
    · apply mul_left_cancel₀ h4
      rw [mul_zero]
      simp only [b₂, b₄, b₆] at hf
      linear_combination (2 * y + W.a₁ * x + W.a₃) * hy - hf
    · apply mul_left_cancel₀ h2
      rw [mul_zero]
      simp only [b₂, b₄] at hg
      linear_combination W.a₁ * hy - hg

private structure Frame (W : WeierstrassCurve K) (x₀ y₀ α : K) : Prop where
  he : y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀ - (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆) = 0
  hFX : W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄) = 0
  hFY : 2 * y₀ + W.a₁ * x₀ + W.a₃ = 0
  hα : α ^ 2 + W.a₁ * α - (3 * x₀ + W.a₂) = 0

private lemma frame_at {k : Type} [Field k] [Algebra k K] [IsAlgClosed K]
    (W : WeierstrassCurve k) (hd : W.Δ = 0) (hu : W.c₄ ≠ 0) :
    let V := W.baseChange K
    let i := algebraMap k K
    ∃ x y : k, ∃ α : K, Frame V (i x) (i y) α ∧ α ≠ -V.a₁ - α ∧
      W.c₄ * x = 18 * W.b₆ - W.b₂ * W.b₄ := by
  intro V i
  obtain ⟨x, y, he, hx, hy⟩ := singular_coordinates W hd hu
  have hg : 6 * x ^ 2 + W.b₂ * x + W.b₄ = 0 := by
    simp only [b₂, b₄]
    linear_combination W.a₁ * hy - 2 * hx
  have hf : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
    simp only [b₂, b₄, b₆]
    linear_combination (2 * y + W.a₁ * x + W.a₃) * hy - 4 * he
  have hx' : W.c₄ * x = 18 * W.b₆ - W.b₂ * W.b₄ := by
    rw [c₄]
    linear_combination (W.b₂ + 12 * x) * hg - 18 * hf
  let q : Polynomial K := Polynomial.X ^ 2 + Polynomial.C V.a₁ * Polynomial.X -
    Polynomial.C (3 * i x + V.a₂)
  have hq : q.degree = 2 := by unfold q; compute_degree!
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root q (by rw [hq]; norm_num)
  have ha : α ^ 2 + V.a₁ * α - (3 * i x + V.a₂) = 0 := by simpa [q] using hα
  refine ⟨x, y, α, ⟨?_, ?_, ?_, ha⟩, ?_, hx'⟩
  · simpa [V, i, WeierstrassCurve.baseChange] using congrArg i he
  · simpa [V, i, WeierstrassCurve.baseChange, map_ofNat] using congrArg i hx
  · simpa [V, i, WeierstrassCurve.baseChange, map_ofNat] using congrArg i hy
  · intro h
    have hb : W.b₂ + 12 * x = 0 := by
      apply i.injective
      have hi : i W.b₂ = V.b₂ := (map_b₂ W i).symm
      rw [map_add, hi, map_mul, map_ofNat, map_zero, b₂]
      linear_combination (2 * α + V.a₁) * h - 4 * ha
    have hc : W.c₄ = (W.b₂ + 12 * x) ^ 2 := by
      rw [c₄]
      linear_combination -24 * hg
    exact hu (by rw [hc, hb]; norm_num)

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {W : WeierstrassCurve K} {x₀ y₀ α : K}

private noncomputable def tc (W : WeierstrassCurve K) (x₀ y₀ α : K) : W.toAffine.Point → K
  | .zero => 1
  | .some x y _ => (y - y₀ - α * (x - x₀)) / (y - y₀ - (-W.a₁ - α) * (x - x₀))

private lemma tc_zero : tc W x₀ y₀ α 0 = 1 := rfl

private lemma tc_some {x y : K} (h : W.toAffine.Nonsingular x y) :
    tc W x₀ y₀ α (.some x y h) =
      (y - y₀ - α * (x - x₀)) / (y - y₀ - (-W.a₁ - α) * (x - x₀)) := rfl

private lemma tc_swap (P : W.toAffine.Point) :
    tc W x₀ y₀ (-W.a₁ - α) P = (tc W x₀ y₀ α P)⁻¹ := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← zero_def, tc_zero, tc_zero, inv_one]
  · rw [tc_some, tc_some, inv_div, show -W.a₁ - (-W.a₁ - α) = α by ring]

variable (hd : Frame W x₀ y₀ α)
include hd

private lemma factor_eq {x y : K} (h : W.toAffine.Equation x y) :
    (y - y₀ - α * (x - x₀)) * (y - y₀ - (-W.a₁ - α) * (x - x₀)) = (x - x₀) ^ 3 := by
  simp only [equation_iff, toAffine] at h
  linear_combination h - hd.he - (x - x₀) * hd.hFX - (y - y₀) * hd.hFY -
    (x - x₀) ^ 2 * hd.hα

private lemma x_ne {x y : K} (h : W.toAffine.Nonsingular x y) : x ≠ x₀ := by
  intro hx
  have hf := factor_eq hd h.1
  simp only [hx, sub_self, mul_zero, sub_zero, zero_pow (by decide : 3 ≠ 0)] at hf
  have hy := sub_eq_zero.mp (mul_self_eq_zero.mp hf)
  rw [hx, hy, nonsingular_iff'] at h
  exact h.2.elim (fun e => e hd.hFX) (fun e => e hd.hFY)

private lemma factors_ne_zero {x y : K} (h : W.toAffine.Nonsingular x y) :
    y - y₀ - α * (x - x₀) ≠ 0 ∧ y - y₀ - (-W.a₁ - α) * (x - x₀) ≠ 0 := by
  rw [← mul_ne_zero_iff, factor_eq hd h.1]
  exact pow_ne_zero _ (sub_ne_zero.mpr (x_ne hd h))

private lemma tc_ne_zero (P : W.toAffine.Point) : tc W x₀ y₀ α P ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact one_ne_zero
  · obtain ⟨h₁, h₂⟩ := factors_ne_zero hd h
    exact div_ne_zero h₁ h₂

private lemma eq_zero_of_tc_eq_one (hαβ : α ≠ -W.a₁ - α) (P : W.toAffine.Point)
    (hP : tc W x₀ y₀ α P = 1) : P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [tc_some, div_eq_one_iff_eq (factors_ne_zero hd h).2] at hP
    exfalso
    apply mul_ne_zero (sub_ne_zero.mpr hαβ) (sub_ne_zero.mpr (x_ne hd h))
    linear_combination -hP

variable [DecidableEq K]

private lemma tc_neg (P : W.toAffine.Point) : tc W x₀ y₀ α (-P) = (tc W x₀ y₀ α P)⁻¹ := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← zero_def, _root_.neg_zero, tc_zero, inv_one]
  · rw [neg_some, tc_some, tc_some, negY, inv_div]
    have eA : -y - W.a₁ * x - W.a₃ - y₀ - α * (x - x₀) = -(y - y₀ - (-W.a₁ - α) * (x - x₀)) := by
      linear_combination -hd.hFY
    have eB : -y - W.a₁ * x - W.a₃ - y₀ - (-W.a₁ - α) * (x - x₀) = -(y - y₀ - α * (x - x₀)) := by
      linear_combination -hd.hFY
    rw [eA, eB, neg_div_neg_eq]

private lemma tc_add (P Q : W.toAffine.Point) :
    tc W x₀ y₀ α (P + Q) = tc W x₀ y₀ α P * tc W x₀ y₀ α Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rw [← zero_def, zero_add, tc_zero, one_mul]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rw [← zero_def, add_zero, tc_zero, mul_one]
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · have e := add_of_Y_eq (h₁ := h₁) (h₂ := h₂) hxy.1 hxy.2
    rw [e, tc_zero, eq_neg_of_add_eq_zero_left e, tc_neg hd, inv_mul_cancel₀ (tc_ne_zero hd _)]
  rw [add_some hxy]
  set L := W.toAffine.slope x₁ x₂ y₁ y₂ with hL
  set x₃ := W.toAffine.addX x₁ x₂ L with hx₃
  set μ := y₁ - L * x₁ with hμ
  have hcubic : Cubic.mk (1 : K) (-L ^ 2 - W.a₁ * L + W.a₂)
      (2 * x₁ * L ^ 2 + (W.a₁ * x₁ - 2 * y₁ - W.a₃) * L + (-W.a₁ * y₁ + W.a₄))
      (-x₁ ^ 2 * L ^ 2 + (2 * x₁ * y₁ + W.a₃ * x₁) * L - (y₁ ^ 2 + W.a₃ * y₁ - W.a₆)) =
      Cubic.mk 1 (-(x₁ + x₂ + x₃)) (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) (-(x₁ * x₂ * x₃)) := by
    have key := addPolynomial_slope h₁.left h₂.left hxy
    rw [addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at key
    exact key
  simp only [Cubic.mk.injEq, true_and] at hcubic
  obtain ⟨hv₁, hv₂, hv₃⟩ := hcubic
  set ν := L * x₀ + μ - y₀ with hν
  have hs₁ : -L ^ 2 - W.a₁ * L + (3 * x₀ + W.a₂) = -((x₁ - x₀) + (x₂ - x₀) + (x₃ - x₀)) := by
    linear_combination hv₁
  have hs₂ : -(2 * L + W.a₁) * ν =
      (x₁ - x₀) * (x₂ - x₀) + (x₁ - x₀) * (x₃ - x₀) + (x₂ - x₀) * (x₃ - x₀) := by
    linear_combination hv₂ + 2 * x₀ * hv₁ + L * hd.hFY + hd.hFX
  have hs₃ : -ν ^ 2 = -((x₁ - x₀) * (x₂ - x₀) * (x₃ - x₀)) := by
    linear_combination hv₃ + x₀ * hv₂ + x₀ ^ 2 * hv₁ + ν * hd.hFY + hd.he
  have hy₂ : y₂ = L * x₂ + μ := by
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      have := Y_eq_of_Y_ne h₁.left h₂.left hx hy
      rw [hμ, ← hx, this]; ring
    · have hL' : L * (x₁ - x₂) = y₁ - y₂ := by
        rw [hL, slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
      rw [hμ]
      linear_combination hL'
  have h₃ : W.toAffine.Nonsingular x₃ (W.toAffine.negAddY x₁ x₂ y₁ L) :=
    nonsingular_negAdd h₁ h₂ hxy
  have hneg : W.toAffine.negAddY x₁ x₂ y₁ L = L * x₃ + μ := by
    simp only [negAddY, hμ]; ring
  have hy₁ : y₁ = L * x₁ + μ := by rw [hμ]; ring
  have hprod (t : K) (ht : t ^ 2 + W.a₁ * t - (3 * x₀ + W.a₂) = 0) :
      (y₁ - y₀ - t * (x₁ - x₀)) * (y₂ - y₀ - t * (x₂ - x₀)) *
        (W.toAffine.negAddY x₁ x₂ y₁ L - y₀ - t * (x₃ - x₀)) = ν ^ 3 := by
    rw [hneg, hy₂, hy₁]
    linear_combination (L - t) ^ 3 * hs₃ - ((L - t) ^ 2 * ν) * hs₂ +
      ((L - t) * ν ^ 2) * hs₁ + (ν ^ 2 * (L - t)) * ht
  have hβ : (-W.a₁ - α) ^ 2 + W.a₁ * (-W.a₁ - α) - (3 * x₀ + W.a₂) = 0 := by
    linear_combination hd.hα
  change tc W x₀ y₀ α (-Affine.Point.some _ _ h₃) = _
  rw [tc_neg hd, tc_some, tc_some, tc_some, inv_div, div_mul_div_comm,
    div_eq_div_iff (factors_ne_zero hd h₃).1
      (mul_ne_zero (factors_ne_zero hd h₁).2 (factors_ne_zero hd h₂).2)]
  linear_combination hprod _ hβ - hprod _ hd.hα

private lemma tc_nsmul (P : W.toAffine.Point) (n : ℕ) :
    tc W x₀ y₀ α (n • P) = tc W x₀ y₀ α P ^ n := by
  induction n with
  | zero => rw [zero_smul, tc_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, tc_add hd, ih, pow_succ]

private lemma tc_injective (hαβ : α ≠ -W.a₁ - α) :
    Function.Injective (tc W x₀ y₀ α) := by
  intro P Q hPQ
  apply sub_eq_zero.mp
  apply eq_zero_of_tc_eq_one hd hαβ
  rw [sub_eq_add_neg, tc_add hd, tc_neg hd, hPQ, mul_inv_cancel₀ (tc_ne_zero hd Q)]

end

open scoped Classical

private lemma tc_map {k K : Type} [Field k] [Field K] [Algebra k K]
    (W : WeierstrassCurve k) (σ : K →ₐ[k] K) (x y : k) (α : K)
    (P : (W.baseChange K).toAffine.Point) :
    let V := W.baseChange K
    let i := algebraMap k K
    σ (tc V (i x) (i y) α P) =
      tc V (i x) (i y) (σ α) (Affine.Point.map (W' := W.toAffine) σ P) := by
  intro V i
  rcases P with _ | ⟨u, v, h⟩
  · exact map_one σ
  · have ha : σ V.a₁ = V.a₁ := σ.commutes W.a₁
    have hx : σ (i x) = i x := σ.commutes x
    have hy : σ (i y) = i y := σ.commutes y
    rw [Affine.Point.map_some, tc_some, tc_some, map_div₀]
    simp only [map_sub, map_mul, map_neg, ha, hx, hy]

private lemma fixed_iff_splits {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
    (t : Polynomial k) (ht : t.degree = 2) (α : K) (ha : Polynomial.aeval α t = 0) :
    FiniteField.frobeniusAlgHom k K α = α ↔ t.Splits := by
  have aux (p : Polynomial k) (hp : p.Splits) (hne : p ≠ 0) (he : Polynomial.aeval α p = 0) :
      α ∈ (algebraMap k K).range := by
    apply hp.mem_range_of_isRoot hne
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, he]
  constructor
  · intro h
    let p : Polynomial k := Polynomial.X ^ Fintype.card k - Polynomial.X
    have hp : p.Splits := by
      simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using
        (FiniteField.isSplittingField_sub k k).splits
    have he : Polynomial.aeval α p = 0 := by
      unfold p
      rw [map_sub, map_pow, Polynomial.aeval_X]
      exact sub_eq_zero.mpr h
    obtain ⟨x, rfl⟩ := aux p hp (FiniteField.X_pow_card_sub_X_ne_zero k Fintype.one_lt_card) he
    refine Polynomial.Splits.of_degree_eq_two (x := x) ht ?_
    apply (algebraMap k K).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    exact ha
  · intro hs
    have hn : t ≠ 0 := by intro h; rw [h, Polynomial.degree_zero] at ht; norm_num at ht
    obtain ⟨x, rfl⟩ := aux t hs hn ha
    exact (FiniteField.frobeniusAlgHom k K).commutes x

open Polynomial in
/-- Frobenius fixes or interchanges the branches of a node according as the
tangent polynomial splits or fails to split. This includes characteristics two and three. -/
theorem frobenius_sign (k : Type) [Field k] [Fintype k] (W : WeierstrassCurve k)
    (hd : W.Δ = 0) (hu : W.c₄ ≠ 0) :
    let K := AlgebraicClosure k
    let F := Affine.Point.map (W' := W.toAffine) (FiniteField.frobeniusAlgHom k K)
    let t := C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
      C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)
    ∀ P : (W.baseChange K).toAffine.Point,
      F P = if t.Splits then Nat.card k • P else -(Nat.card k • P) := by
  intro K F t P
  let V := W.baseChange K
  let i := algebraMap k K
  let σ := FiniteField.frobeniusAlgHom k K
  obtain ⟨x, y, α, hf, hne, hx⟩ := frame_at (K := K) W hd hu
  have he : α ^ 2 + i W.a₁ * α - (3 * i x + i W.a₂) = 0 := hf.hα
  have ht : t.degree = 2 := by unfold t; compute_degree!
  have ha : aeval α t = 0 := by
    have h := congrArg i hx
    simp only [_root_.map_sub, _root_.map_mul, map_ofNat] at h
    simp only [t, _root_.map_sub, _root_.map_add, _root_.map_mul, _root_.map_pow,
      aeval_X, aeval_C, map_ofNat]
    linear_combination i W.c₄ * he + 3 * h
  have hfix : σ α = α ↔ t.Splits := fixed_iff_splits t ht α ha
  apply tc_injective hf hne
  by_cases hs : t.Splits
  · rw [if_pos hs, tc_nsmul hf, Nat.card_eq_fintype_card]
    change tc V (i x) (i y) α (F P) = σ (tc V (i x) (i y) α P)
    rw [tc_map W σ x y α P, hfix.mpr hs]
  · have hσ : σ α ^ 2 + i W.a₁ * σ α - (3 * i x + i W.a₂) = 0 := by
      simpa only [i, _root_.map_pow, _root_.map_add, _root_.map_mul, _root_.map_sub, map_ofNat,
        _root_.map_zero, AlgHom.commutes] using congrArg σ he
    have hswap : σ α = -i W.a₁ - α := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (σ α - α) * (σ α - (-i W.a₁ - α)) = 0 by
        linear_combination hσ - he)).resolve_left
      exact sub_ne_zero.mpr (mt hfix.mp hs)
    rw [if_neg hs, tc_neg hf, tc_nsmul hf, Nat.card_eq_fintype_card]
    change tc V (i x) (i y) α (F P) = (σ (tc V (i x) (i y) α P))⁻¹
    have hswap' : σ α = -V.a₁ - α := hswap
    rw [tc_map W σ x y α P, hswap', tc_swap, inv_inv]

open IsLocalRing IsDedekindDomain.HeightOneSpectrum

open Polynomial in
/-- The sign is precisely the one used by Mathlib in the multiplicative Euler factor. -/
theorem reduction_sign (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {L : Type} [Field L] [Algebra R L] [IsFractionRing R L] [Fintype (ResidueField R)]
    (W : WeierstrassCurve L) [hm : W.HasMultiplicativeReduction R] :
    let k := ResidueField R
    let V := W.reduction R
    let K := AlgebraicClosure k
    let F := Affine.Point.map (W' := V.toAffine) (FiniteField.frobeniusAlgHom k K)
    ∀ P : (V.baseChange K).toAffine.Point,
      F P = if W.HasSplitMultiplicativeReduction R then Nat.card k • P else -(Nat.card k • P) := by
  intro k V K F P
  have hd : V.Δ = 0 := by
    by_contra hn
    exact HasMultiplicativeReduction.not_hasGoodReduction R hm ((hasGoodReduction_iff_isElliptic_reduction R).mpr
      (V.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hn)))
  have hu : V.c₄ ≠ 0 := by
    simp only [V, reduction, map_c₄, ne_eq, residue_eq_zero_iff]
    intro hx
    have hv : valuation L (IsDiscreteValuationRing.maximalIdeal R)
        (algebraMap R L (W.integralModel R).c₄) < 1 := (valuation_lt_one_iff_mem _ _).mpr hx
    rw [integralModel_c₄_eq R W, hm.multiplicativeReduction] at hv
    exact (lt_irrefl _ hv)
  let t := C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X -
    C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)
  have hs : t.Splits ↔ W.HasSplitMultiplicativeReduction R := by
    rw [hasSplitMultiplicativeReduction_iff]
    simp [hm, t, V, reduction, ResidueField.algebraMap_eq, _root_.map_ofNat]
  have h := frobenius_sign k V hd hu P
  change F P = if t.Splits then Nat.card k • P else -(Nat.card k • P) at h
  simpa only [hs] using h

end NodeCard

namespace LocalEuler

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup
open scoped Classical

private lemma coeff_invOfUnit_one_sub_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1) = 1 := by
  set g := PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 - PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hc
    linarith

private lemma coeff_invOfUnit_one_add_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1) =
      (-1 : ℤ) ^ k := by
  set g := PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 + PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, pow_zero]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hc
    rw [pow_succ']
    linarith

private lemma residueField_card_eq_prime (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

private lemma LFunction_place_pow_eq (E : WeierstrassCurve ℚ)
    (v₀ : HeightOneSpectrum (RingOfIntegers ℚ)) (k : ℕ) :
    E.LFunction ((Nat.card (IsLocalRing.ResidueField (v₀.adicCompletionIntegers ℚ))) ^ k) =
      PowerSeries.coeff k
        ((E.baseChange (v₀.adicCompletion ℚ)).localPowerSeries (v₀.adicCompletionIntegers ℚ)) := by
  let q : HeightOneSpectrum (RingOfIntegers ℚ) → ℕ :=
    fun v => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  let g : HeightOneSpectrum (RingOfIntegers ℚ) → PowerSeries ℤ := fun v =>
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let loc : HeightOneSpectrum (RingOfIntegers ℚ) → ArithmeticFunction ℤ := fun v =>
    ArithmeticFunction.ofPowerSeries (q v) (g v)
  have hloc_eq : ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) = loc v := by
    intro v
    unfold WeierstrassCurve.localEulerFactor
    rw [residueField_card_eq_prime v]
  have hL_eq : E.LFunction = ArithmeticFunction.eulerProduct loc := by
    unfold WeierstrassCurve.LFunction
    congr 1; funext v; exact hloc_eq v
  have hg_const : ∀ v, (g v).constantCoeff = 1 := fun v => by
    dsimp [g, WeierstrassCurve.localPowerSeries]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  have hq_inj : Function.Injective q :=
    Subtype.val_injective.comp (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).injective
  have hNorth : Northcott q := by
    refine ⟨fun B => ?_⟩
    exact Set.Finite.preimage hq_inj.injOn (Set.finite_Iic B)
  rw [residueField_card_eq_prime v₀]
  set p : ℕ := q v₀
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v₀).2
  have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q g hg_const (p ^ k)
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp htend
  let s : Finset (HeightOneSpectrum (RingOfIntegers ℚ)) := insert v₀ s₀
  have hs_eq : (∏ v ∈ s, loc v) (p ^ k) = E.LFunction (p ^ k) := by
    rw [hL_eq]
    exact hs₀ s (Finset.subset_insert v₀ s₀)
  rw [← hs_eq]
  have hsplit : ∏ v ∈ s, loc v = loc v₀ * ∏ v ∈ s.erase v₀, loc v := by
    rw [← Finset.mul_prod_erase s loc (Finset.mem_insert_self v₀ s₀)]
  have hother : ∀ (t : Finset (HeightOneSpectrum (RingOfIntegers ℚ))), v₀ ∉ t →
      ∀ m : ℕ, m ∣ p ^ k → (∏ v ∈ t, loc v) m = if m = 1 then 1 else 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      intro m _
      simp [ArithmeticFunction.one_apply]
    | insert v t' hvt' ih =>
      intro m hm
      have hv_ne : v ≠ v₀ := fun h => ht (h ▸ Finset.mem_insert_self v t')
      have hqv_ne : q v ≠ p := fun h => hv_ne (hq_inj h)
      have hqv_prime : (q v).Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
      have hv₀_not' : v₀ ∉ t' := fun h => ht (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hvt', ArithmeticFunction.mul_apply]
      have hterm : ∀ d ∈ m.divisorsAntidiagonal,
          loc v d.1 * (∏ w ∈ t', loc w) d.2 =
            if d = (1, 1) ∧ m = 1 then 1 else 0 := by
        intro d hd
        obtain ⟨hd_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hd
        have hd2_dvd : d.2 ∣ p ^ k := (Dvd.intro_left d.1 hd_mul).trans hm
        rw [ih hv₀_not' d.2 hd2_dvd]
        by_cases hd2 : d.2 = 1
        · rw [if_pos hd2, mul_one]
          have hd1_eq : d.1 = m := by rw [hd2, mul_one] at hd_mul; exact hd_mul
          by_cases hm1 : m = 1
          · subst hm1
            have hd1 : d.1 = 1 := hd1_eq
            have hd_pair : d = (1, 1) := Prod.ext hd1 hd2
            rw [if_pos ⟨hd_pair, rfl⟩, hd1, ArithmeticFunction.ofPowerSeries_apply_one, hg_const]
          · rw [if_neg (fun h => hm1 h.2)]
            rw [ArithmeticFunction.ofPowerSeries_apply hqv_prime.one_lt, Function.extend_apply']
            · rfl
            · rintro ⟨j, hj⟩
              have hj0 : j ≠ 0 := by
                intro hj0; subst hj0; rw [pow_zero] at hj; exact hm1 (hd1_eq.symm.trans hj.symm)
              have hqv_dvd_m : q v ∣ m := by
                rw [← hd1_eq, ← hj]
                exact dvd_pow_self (q v) hj0
              have hqv_dvd_pk : q v ∣ p ^ k := hqv_dvd_m.trans hm
              have hqv_dvd_p : q v ∣ p := hqv_prime.dvd_of_dvd_pow hqv_dvd_pk
              exact hqv_ne ((Nat.prime_dvd_prime_iff_eq hqv_prime hp).mp hqv_dvd_p)
        · rw [if_neg hd2, mul_zero, if_neg]
          rintro ⟨rfl, _⟩; exact hd2 rfl
      rw [Finset.sum_congr rfl hterm]
      by_cases hm1 : m = 1
      · subst hm1
        rw [if_pos rfl, Finset.sum_eq_single (1, 1)]
        · simp
        · intro d _ hd1; simp [hd1]
        · intro h; exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one 1, one_ne_zero⟩)).elim
      · rw [if_neg hm1]
        exact Finset.sum_eq_zero fun d _ => by simp [hm1]
  rw [hsplit, ArithmeticFunction.mul_apply]
  rw [Finset.sum_eq_single (p ^ k, 1)]
  · rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) 1 (one_dvd _), if_pos rfl, mul_one]
    dsimp [loc]
    rw [ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]
  · intro d hd hd_ne
    obtain ⟨hd_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hd
    have hd2_dvd : d.2 ∣ p ^ k := Dvd.intro_left d.1 hd_mul
    rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) d.2 hd2_dvd]
    by_cases hd2 : d.2 = 1
    · exfalso
      rw [hd2, mul_one] at hd_mul
      exact hd_ne (Prod.ext hd_mul hd2)
    · rw [if_neg hd2, mul_zero]
  · intro h
    exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _, pow_ne_zero k hp.ne_zero⟩)).elim

theorem coefficient (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ))
    (hmult : ((E.baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction (v.adicCompletionIntegers ℚ)) :
    let R := v.adicCompletionIntegers ℚ
    let M := (E.baseChange (v.adicCompletion ℚ)).minimal R
    E.LFunction (Nat.card (IsLocalRing.ResidueField R)) =
      if M.HasSplitMultiplicativeReduction R then 1 else -1 := by
  dsimp only
  have hval : E.LFunction (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) =
      PowerSeries.coeff 1
        ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) := by
    simpa using LFunction_place_pow_eq E v 1
  rw [hval]
  unfold WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
  have hngood := hmult.not_hasGoodReduction
  simp only [hngood, hmult, ↓reduceIte]
  split_ifs with hsplit
  · have hcast : ((1 - Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) = 1 - PowerSeries.X := by
      simp
    rw [hcast, coeff_invOfUnit_one_sub_X]
  · have hcast : ((1 + Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) = 1 + PowerSeries.X := by
      simp
    rw [hcast, coeff_invOfUnit_one_add_X]
    norm_num

end LocalEuler

open WeierstrassCurve

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H4 := by
  intro E v R M k p hm _
  have h : E.LFunction p = if M.HasSplitMultiplicativeReduction R then 1 else -1 :=
    LocalEuler.coefficient E v hm
  haveI : M.HasMultiplicativeReduction R := hm
  have act := NodeCard.reduction_sign R M
  rw [h]
  by_cases hs : M.HasSplitMultiplicativeReduction R
  · rw [if_pos hs]
    refine ⟨Or.inl rfl, ?_⟩
    intro P
    simpa [hs, p, k] using act P
  · rw [if_neg hs]
    refine ⟨Or.inr rfl, ?_⟩
    intro P
    simpa [hs, p, k] using act P
