import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_Affine_Point_finite_and_ncard_torsion_le_of_isNode.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_torsion_not_inZeroComponentAt_of_ne_residueChar.lean
-- Adapted from Fermat's Last Theorem in Lean 4. Copyright 2026 Anthropic, PBC. Apache-2.0.
-- Uses explicit singular coordinates, a common product formula for the
-- two tangent lines and Mathlib's base change on affine points.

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

private lemma exists_frame [IsAlgClosed K] (W : WeierstrassCurve K)
    (hd : W.Δ = 0) (hu : W.c₄ ≠ 0) :
    ∃ x y α : K, Frame W x y α ∧ α ≠ -W.a₁ - α := by
  obtain ⟨x, y, he, hx, hy⟩ := singular_coordinates W hd hu
  let q : Polynomial K := Polynomial.X ^ 2 + Polynomial.C W.a₁ * Polynomial.X -
    Polynomial.C (3 * x + W.a₂)
  have hq : q.degree = 2 := by unfold q; compute_degree!
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root q (by rw [hq]; norm_num)
  have ha : α ^ 2 + W.a₁ * α - (3 * x + W.a₂) = 0 := by simpa [q] using hα
  refine ⟨x, y, α, ⟨he, hx, hy, ha⟩, ?_⟩
  intro h
  have hb : W.b₂ + 12 * x = 0 := by
    rw [b₂]
    linear_combination (2 * α + W.a₁) * h - 4 * ha
  have hc : W.c₄ = (W.b₂ + 12 * x) ^ 2 := by
    simp only [c₄, b₂, b₄]
    linear_combination 48 * hx - 24 * W.a₁ * hy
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

private lemma bound_of_frame (hαβ : α ≠ -W.a₁ - α) {n : ℕ} (hn : 0 < n) :
    {P : W.toAffine.Point | n • P = 0}.Finite ∧ {P : W.toAffine.Point | n • P = 0}.ncard ≤ n := by
  let S := {P : W.toAffine.Point | n • P = 0}
  have hinj : Set.InjOn (tc W x₀ y₀ α) S := by
    intro P _ Q _ hPQ
    apply sub_eq_zero.mp
    apply eq_zero_of_tc_eq_one hd hαβ
    rw [sub_eq_add_neg, tc_add hd, tc_neg hd, hPQ, mul_inv_cancel₀ (tc_ne_zero hd Q)]
  let T := (Polynomial.nthRoots n (1 : K)).toFinset
  have himage : tc W x₀ y₀ α '' S ⊆ ↑T := by
    rintro _ ⟨P, hP, rfl⟩
    change n • P = 0 at hP
    unfold T
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn, ← tc_nsmul hd,
      hP, tc_zero]
  refine ⟨Set.Finite.of_finite_image (T.finite_toSet.subset himage) hinj, ?_⟩
  calc S.ncard = (tc W x₀ y₀ α '' S).ncard := (hinj.ncard_image).symm
    _ ≤ (↑T : Set K).ncard := Set.ncard_le_ncard himage T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ ≤ Multiset.card (Polynomial.nthRoots n (1 : K)) := Multiset.toFinset_card_le _
    _ ≤ n := Polynomial.card_nthRoots n 1

end

theorem bound (k : Type) [Field k] [DecidableEq k] (E : WeierstrassCurve k)
    (hd : E.Δ = 0) (hu : E.c₄ ≠ 0) (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) :
    {P : E.toAffine.Point | l • P = 0}.Finite ∧ {P : E.toAffine.Point | l • P = 0}.ncard ≤ l := by
  classical
  let K := AlgebraicClosure k
  let W := E.baseChange K
  have hΔ : W.Δ = 0 := by simp [W, WeierstrassCurve.baseChange, hd]
  have hc : W.c₄ ≠ 0 := by
    rw [show W = E.map (algebraMap k K) from rfl, map_c₄]
    exact fun h => hu ((algebraMap k K).injective (h.trans (map_zero _).symm))
  obtain ⟨x, y, α, hf, hα⟩ := exists_frame W hΔ hc
  have hpos : 0 < l := Nat.pos_of_ne_zero fun h => hl (by rw [h, Nat.cast_zero])
  obtain ⟨hfin, hcard⟩ := bound_of_frame hf hα hpos
  let g : E.toAffine.Point →+ W.toAffine.Point := Affine.Point.baseChange (W' := E.toAffine) k K
  have hg : Function.Injective g :=
    Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId k K)
  have himage : g '' {P : E.toAffine.Point | l • P = 0} ⊆ {P | l • P = 0} := by
    rintro _ ⟨P, hP, rfl⟩
    rw [Set.mem_setOf_eq] at hP ⊢
    rw [← map_nsmul, hP, map_zero]
  have hinj : Set.InjOn g {P : E.toAffine.Point | l • P = 0} := hg.injOn
  refine ⟨Set.Finite.of_finite_image (hfin.subset himage) hinj, ?_⟩
  rw [← hinj.ncard_image]
  exact (Set.ncard_le_ncard himage hfin).trans hcard

end NodeCard

namespace NodeCusp

open WeierstrassCurve

private def cusp (k : Type) [Field k] : Affine k := ⟨0, 0, 0, 0, 0⟩

section
variable {k : Type} [Field k]

private lemma parametrise {x y : k} (h : (cusp k).Nonsingular x y) :
    ∃ r : k, r ≠ 0 ∧ x = r ^ 2 ∧ y = r ^ 3 := by
  have he : y ^ 2 = x ^ 3 := by
    simpa [cusp] using (Affine.equation_iff x y).mp h.1
  have hx : x ≠ 0 := by
    rintro rfl
    have hy : y = 0 := by simpa using he
    subst y
    simp [cusp] at h
  have hr : (y / x) ^ 2 = x := by
    rw [div_pow, he, show x ^ 3 = x * x ^ 2 by ring,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hx)]
  refine ⟨y / x, ?_, hr.symm, ?_⟩
  · intro e
    apply hx
    rw [← hr, e, zero_pow (by decide)]
  · rw [pow_succ, hr, mul_div_cancel₀ y hx]

private lemma power_ratio {r : k} (hr : r ≠ 0) : r ^ 2 / r ^ 3 = 1 / r := by
  rw [div_eq_div_iff (pow_ne_zero 3 hr) hr, one_mul, ← pow_succ]

-- If the line has slope m, its third intersection has parameter m - r - s.
private lemma sum_parameter {r s m : k} (hr : r ≠ 0) (hs : s ≠ 0)
    (hm : m * (r + s) = r ^ 2 + r * s + s ^ 2) :
    (cusp k).addX (r ^ 2) (s ^ 2) m / (cusp k).addY (r ^ 2) (s ^ 2) (r ^ 3) m =
      r ^ 2 / r ^ 3 + s ^ 2 / s ^ 3 := by
  let p := r + s - m
  have hps : p * (r + s) = r * s := by
    unfold p
    linear_combination -hm
  have hp : p ≠ 0 := by
    intro e
    rw [e, zero_mul] at hps
    exact mul_ne_zero hr hs hps.symm
  have hx : (cusp k).addX (r ^ 2) (s ^ 2) m = p ^ 2 := by
    simp only [p, cusp, Affine.addX]
    linear_combination 2 * hm
  have hy : (cusp k).addY (r ^ 2) (s ^ 2) (r ^ 3) m = p ^ 3 := by
    simp only [p, cusp, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX]
    linear_combination (2 * r + s - 3 * m) * hm
  rw [hx, hy, power_ratio hp, power_ratio hr, power_ratio hs, one_div_add_one_div hr hs,
    div_eq_div_iff hp (mul_ne_zero hr hs), one_mul, mul_comm (r + s), hps]

variable [DecidableEq k]

private lemma slope_relation {r s : k} (hr : r ≠ 0)
    (h : ¬ (r ^ 2 = s ^ 2 ∧ r ^ 3 = (cusp k).negY (s ^ 2) (s ^ 3))) :
    (cusp k).slope (r ^ 2) (s ^ 2) (r ^ 3) (s ^ 3) * (r + s) =
      r ^ 2 + r * s + s ^ 2 := by
  by_cases hx : r ^ 2 = s ^ 2
  · have hy : r ^ 3 ≠ (cusp k).negY (s ^ 2) (s ^ 3) := fun e => h ⟨hx, e⟩
    have hrs : r = s := by
      apply (sq_eq_sq_iff_eq_or_eq_neg.mp hx).resolve_right
      intro e
      apply hy
      rw [e]
      simp only [Affine.negY, cusp]
      ring
    subst s
    have ht : (cusp k).slope (r ^ 2) (r ^ 2) (r ^ 3) (r ^ 3) *
        (r ^ 3 - (cusp k).negY (r ^ 2) (r ^ 3)) = 3 * (r ^ 2) ^ 2 := by
      rw [Affine.slope_of_Y_ne rfl hy, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
      simp [cusp]
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    simp only [Affine.negY, cusp] at ht ⊢
    linear_combination ht
  · have hc : (cusp k).slope (r ^ 2) (s ^ 2) (r ^ 3) (s ^ 3) *
        (r ^ 2 - s ^ 2) = r ^ 3 - s ^ 3 := by
      rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    have hne : r ≠ s := fun e => hx (congrArg (· ^ 2) e)
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hc

private def coordinate : (cusp k).Point → k
  | .zero => 0
  | .some x y _ => x / y

end

private noncomputable def chart (k : Type) [Field k] [DecidableEq k] : (cusp k).Point →+ k where
  toFun := coordinate
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x, y, a⟩) (_ | ⟨z, w, b⟩)
    · exact (zero_add (0 : k)).symm
    · exact (zero_add (z / w)).symm
    · exact (add_zero (x / y)).symm
    · by_cases h : x = z ∧ y = (cusp k).negY z w
      · rw [Affine.Point.add_of_Y_eq h.1 h.2]
        change 0 = x / y + z / w
        rw [h.1, h.2]
        simp [cusp, div_neg]
      · obtain ⟨r, hr, rfl, rfl⟩ := parametrise a
        obtain ⟨s, hs, rfl, rfl⟩ := parametrise b
        rw [Affine.Point.add_some h]
        exact sum_parameter hr hs (slope_relation hr h)

theorem trivial_torsion (k : Type) [Field k] [DecidableEq k] (l : ℕ) (hl : (l : k) ≠ 0) :
    let E : WeierstrassCurve k := ⟨0, 0, 0, 0, 0⟩
    ∀ P : E.toAffine.Point, l • P = 0 → P = 0 := by
  change ∀ P : (cusp k).Point, l • P = 0 → P = 0
  intro P h
  have hm := congrArg (chart k) h
  rw [map_nsmul, map_zero, nsmul_eq_mul] at hm
  have hz := (mul_eq_zero.mp hm).resolve_left hl
  cases P with
  | zero => rfl
  | some x y a =>
    change x / y = 0 at hz
    obtain ⟨r, hr, rfl, rfl⟩ := parametrise a
    exact (div_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 3 hr) hz).elim

end NodeCusp

namespace IntegralSubgroup

open Polynomial WeierstrassCurve

private def Chord {F : Type} [CommRing F] (E : Affine F) (x z y w m : F) : Prop :=
  m * (x - z) = y - w ∧
  m * (y + w + E.a₁ * z + E.a₃) =
    x ^ 2 + x * z + z ^ 2 + E.a₂ * (x + z) + E.a₄ - E.a₁ * y

section Field
variable {F : Type} [Field F] [DecidableEq F] {E : Affine F} {x z y w : F}

private lemma chord_of_slope (a : E.Nonsingular x y) (b : E.Nonsingular z w)
    (h : ¬ (x = z ∧ y = E.negY z w)) : Chord E x z y w (E.slope x z y w) := by
  by_cases hx : x = z
  · have hy : y ≠ E.negY z w := fun e => h ⟨hx,e⟩
    have he := Affine.Y_eq_of_Y_ne a.1 b.1 hx hy
    subst z w
    rw [Affine.slope_of_Y_ne rfl hy]
    refine ⟨by ring, ?_⟩
    rw [show y + y + E.a₁ * x + E.a₃ = y - E.negY x y by rw [Affine.negY]; ring,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
    ring
  · have hm : E.slope x z y w * (x - z) = y - w := by
      rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    refine ⟨hm, mul_left_cancel₀ (sub_ne_zero.mpr hx) ?_⟩
    have ha := (Affine.equation_iff ..).mp a.1
    have hb := (Affine.equation_iff ..).mp b.1
    linear_combination (y + w + E.a₁ * z + E.a₃) * hm + ha - hb

private lemma slope_of_chord (a : E.Nonsingular x y) {m : F} (h : Chord E x z y w m) :
    ¬ (x = z ∧ y = E.negY z w) ∧ E.slope x z y w = m := by
  obtain ⟨h₁,h₂⟩ := h
  by_cases hx : x = z
  · subst z
    rw [sub_self, mul_zero, eq_comm, sub_eq_zero] at h₁
    subst w
    have hy : y ≠ E.negY x y := by
      intro e
      have hx' := ((Affine.nonsingular_iff ..).mp a).2.resolve_right (not_not.mpr e)
      apply hx'
      rw [Affine.negY] at e
      linear_combination h₂ - m * e
    refine ⟨fun k => hy k.2, ?_⟩
    rw [Affine.slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.mpr hy), Affine.negY]
    linear_combination -h₂
  · exact ⟨fun k => hx k.1, by
      rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
      exact h₁.symm⟩

end Field

variable {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable {R : Subring K} {φ : R →+* L} {W : Affine R}

private lemma chord_specialises {x z y w m : R}
    (h : Chord (W.map R.subtype) x z y w m) :
    Chord (W.map φ) (φ x) (φ z) (φ y) (φ w) (φ m) := by
  have hr : Chord W x z y w m := by
    constructor
    · apply R.subtype_injective
      simp only [map_mul, map_sub]
      exact h.1
    · apply R.subtype_injective
      simp only [map_mul, map_add, map_sub, map_pow]
      exact h.2
  constructor
  · simpa only [map_mul, map_sub] using congrArg φ hr.1
  · have hφ := congrArg φ hr.2
    simp only [map_mul, map_sub, map_add, map_pow] at hφ
    exact hφ

private lemma slope_mem (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    (x z : R) (m : K) (hs : (W.map R.subtype).addX x z m ∈ R) : m ∈ R := by
  let b : R := W.a₂ + x + z + ⟨_, hs⟩
  apply hi
  refine ⟨X ^ 2 + C W.a₁ * X - C b, by monicity!, ?_⟩
  change aeval m (X ^ 2 + C W.a₁ * X - C b) = 0
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
  change m ^ 2 + (W.a₁ : K) * m - ((W.a₂ : K) + x + z +
    (m ^ 2 + (W.a₁ : K) * m - (W.a₂ : K) - x - z)) = 0
  ring

private def Red (W : Affine R) (φ : R →+* L)
    (P : (W.map R.subtype).Point) (Q : (W.map φ).Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨
    ∃ (x y : R) (a : (W.map R.subtype).Nonsingular x y) (b : (W.map φ).Nonsingular (φ x) (φ y)),
      P = Affine.Point.some _ _ a ∧ Q = Affine.Point.some _ _ b

private lemma red_unique {P : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P Q') : Q = Q' := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩ <;>
    rcases h' with ⟨e,rfl⟩ | ⟨x',y',a',b',e,rfl⟩
  · rfl
  · cases e
  · cases e
  · rw [Affine.Point.some.injEq] at e
    have hx : x = x' := Subtype.ext e.1
    have hy : y = y' := Subtype.ext e.2
    subst x' y'
    rfl

private lemma red_of_values {x y : K} {z w : L}
    {a : (W.map R.subtype).Nonsingular x y} {b : (W.map φ).Nonsingular z w}
    (r s : R) (hx : x = r) (hy : y = s) (hz : z = φ r) (hw : w = φ s) :
    Red W φ (Affine.Point.some _ _ a) (Affine.Point.some _ _ b) := by
  subst x y z w
  exact Or.inr ⟨r,s,a,b,rfl,rfl⟩

set_option maxHeartbeats 380000 in
private lemma red_add (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    {P P' : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P' Q')
    (hc : ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      P + P' = Affine.Point.some _ _ a → x ∈ R) :
    Red W φ (P + P') (Q + Q') := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩
  · simpa only [zero_add] using h'
  rcases h' with ⟨rfl,rfl⟩ | ⟨z,w,c,d,rfl,rfl⟩
  · rw [add_zero, add_zero]
    exact Or.inr ⟨x,y,a,b,rfl,rfl⟩
  by_cases hv : (x : K) = z ∧ (y : K) = (W.map R.subtype).negY z w
  · have hx : x = z := Subtype.ext hv.1
    have hy : y = W.negY z w := by
      apply R.subtype_injective
      rw [← Affine.map_negY]
      exact hv.2
    exact Or.inl ⟨Affine.Point.add_of_Y_eq hv.1 hv.2,
      Affine.Point.add_of_Y_eq (congrArg φ hx) (by rw [hy, Affine.map_negY])⟩
  let m : K := (W.map R.subtype).slope x z y w
  have hm : m ∈ R := slope_mem hi x z m (W := W) (hc _ _ _ (Affine.Point.add_some hv))
  let r : R := ⟨m,hm⟩
  have ht : Chord (W.map R.subtype) x z y w r := chord_of_slope a c hv
  obtain ⟨hv',he⟩ := slope_of_chord b (chord_specialises (φ := φ) (m := r) ht)
  rw [Affine.Point.add_some hv, Affine.Point.add_some hv']
  apply red_of_values (W.addX x z r) (W.addY x z y r)
  · exact Affine.map_addX (W' := W) R.subtype x z r
  · exact Affine.map_addY (W' := W) R.subtype x y z r
  · rw [he, Affine.map_addX]
  · rw [he, Affine.map_addY]

private lemma red_neg {P : (W.map R.subtype).Point} {Q : (W.map φ).Point}
    (h : Red W φ P Q) : Red W φ (-P) (-Q) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, y, a, b, rfl, rfl⟩
  · exact Or.inl ⟨neg_zero, neg_zero⟩
  rw [Affine.Point.neg_some, Affine.Point.neg_some]
  exact red_of_values x (W.negY x y) rfl (Affine.map_negY (W' := W) R.subtype x y)
    rfl (Affine.map_negY (W' := W) φ x y)

private theorem smooth_group {V : Type} [AddCommGroup V]
    (W : Affine R) (φ : R →+* L)
    (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    (T : V →+ (W.map R.subtype).Point) (ht : Function.Injective T)
    (hc : ∀ i : V, ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      T i = Affine.Point.some _ _ a → x ∈ R ∧ y ∈ R) :
    ∃ (U : AddSubgroup V) (r : U →+ (W.map φ).Point), Function.Injective r ∧
      ∀ i ∉ U, ∀ (x y : R) (a : (W.map R.subtype).Nonsingular x y),
        T i = Affine.Point.some _ _ a → ¬ (W.map φ).Nonsingular (φ x) (φ y) := by
  have hsum {i j : V} {P Q : (W.map φ).Point}
      (hp : Red W φ (T i) P) (hq : Red W φ (T j) Q) :
      Red W φ (T (i + j)) (P + Q) := by
    rw [map_add]
    refine red_add hi hp hq ?_
    intro x y a he
    exact (hc (i+j) x y a (by rw [map_add, he])).1
  let U : AddSubgroup V :=
    { carrier := {i | ∃ Q, Red W φ (T i) Q}
      zero_mem' := ⟨0,Or.inl ⟨map_zero T,rfl⟩⟩
      add_mem' := by
        rintro i j ⟨P,hp⟩ ⟨Q,hq⟩
        exact ⟨P+Q, hsum hp hq⟩
      neg_mem' := by
        rintro i ⟨P,hp⟩
        exact ⟨-P, by rw [map_neg]; exact red_neg hp⟩ }
  have hred (i : U) : ∃ Q, Red W φ (T i.val) Q := i.property
  choose f hf using hred
  let r : U →+ (W.map φ).Point :=
    { toFun := f
      map_zero' := red_unique (hf 0) (Or.inl ⟨map_zero T,rfl⟩)
      map_add' := fun i j => red_unique (hf (i+j)) (hsum (hf i) (hf j)) }
  refine ⟨U, r, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero r).mpr
    intro i e
    rcases hf i with ⟨h,_⟩ | ⟨_,_,_,_,_,h⟩
    · exact Subtype.ext (ht (h.trans (map_zero T).symm))
    · change f i = 0 at e
      rw [h] at e
      cases e
  · intro i hi x y a he b
    exact hi ⟨Affine.Point.some _ _ b, Or.inr ⟨x,y,a,b,he,rfl⟩⟩

end IntegralSubgroup

namespace TorsionReduction

open WeierstrassCurve
open scoped WithZero

private lemma killed {k : Type} [Field k] [DecidableEq k] {l : ℕ}
    {U : AddSubgroup (Fin 2 → ZMod l)} {D : WeierstrassCurve k}
    (r : U →+ D.toAffine.Point) (i : U) : l • r i = 0 := by
  have hi : l • i = 0 := Subtype.ext (ZModModule.char_nsmul_eq_zero l i.val)
  rw [← map_nsmul, hi, map_zero]

/-- On the cuspidal equation a singular affine point has zero abscissa. -/
private lemma cusp_zero {k : Type} [Field k] (x y : k)
    (he : (⟨0,0,0,0,0⟩ : WeierstrassCurve k).toAffine.Equation x y)
    (hs : ¬ (⟨0,0,0,0,0⟩ : WeierstrassCurve k).toAffine.Nonsingular x y) :
    x = 0 := by
  have hy : 2*y = 0 := by
    by_contra h
    apply hs
    apply (Affine.nonsingular_iff' ..).mpr
    exact ⟨he, Or.inr (by simpa using h)⟩
  have hx : 3*x^2 = 0 := by
    by_contra h
    apply hs
    apply (Affine.nonsingular_iff' ..).mpr
    exact ⟨he, Or.inl (by simpa using h)⟩
  have h := (Affine.equation_iff ..).mp he
  simp at h
  apply (pow_eq_zero_iff three_ne_zero).mp
  linear_combination x * hx - y * hy + 2 * h

end TorsionReduction

open WeierstrassCurve IntegralSubgroup TorsionReduction
open scoped WithZero

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro K _ _ _ v E hE
  let O := v.valuationSubring
  let R := O.toSubring
  let k := IsLocalRing.ResidueField O
  let φ : R →+* k := IsLocalRing.residue O
  letI : DecidableEq k := Classical.decEq k
  have hz (x : R) : φ x = 0 ↔ v x < 1 :=
    (IsLocalRing.residue_eq_zero_iff (R := O) x).trans (Valuation.mem_maximalIdeal_iff (v := v))
  have hi (t : K) (ht : _root_.IsIntegral R t) : t ∈ R := by
    have h : _root_.IsIntegral O t := ht
    obtain ⟨x, he⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    rw [← he]
    exact x.property
  let W : WeierstrassCurve R :=
    ⟨⟨E.a₁, hE _ (by simp)⟩, ⟨E.a₂, hE _ (by simp)⟩, ⟨E.a₃, hE _ (by simp)⟩,
      ⟨E.a₄, hE _ (by simp)⟩, ⟨E.a₆, hE _ (by simp)⟩⟩
  have e : E = W.map R.subtype := rfl
  rw [e]
  intro l _ _ hl T ht hc
  have hl' : (l : k) ≠ 0 := by
    rw [← map_natCast φ, ne_eq, hz, Subring.coe_natCast]
    exact hl.not_lt
  let D := W.map φ
  obtain ⟨U,r,hr,ho⟩ := smooth_group W.toAffine φ hi T ht hc
  have eqn (x y : R) (h : (W.map R.subtype).toAffine.Nonsingular x y) :
      D.toAffine.Equation (φ x) (φ y) := by
    have hg : W.toAffine.Equation x y :=
      (W.toAffine.map_equation R.subtype_injective x y).mp h.1
    exact hg.map φ
  constructor
  · intro hsmall i x y h he hx
    have heD : D = (⟨0,0,0,0,0⟩ : WeierstrassCurve k) := by
      ext <;> apply (hz _).mpr <;> apply hsmall <;> simp
    have hnot : i ∉ U := by
      intro hmem
      let j : U := ⟨i,hmem⟩
      have htriv : ∀ P : D.toAffine.Point, l • P = 0 → P = 0 := by
        rw [heD]
        exact NodeCusp.trivial_torsion k l hl'
      have hj : j = 0 := hr ((htriv _ (killed r j)).trans (map_zero r).symm)
      have h0 : i = 0 := congrArg Subtype.val hj
      rw [h0, map_zero] at he
      cases he
    obtain ⟨a,b⟩ := hc i x y h he
    let X : R := ⟨x,a⟩
    let Y : R := ⟨y,b⟩
    have hn : ¬ D.toAffine.Nonsingular (φ X) (φ Y) := ho i hnot X Y h he
    have hEq := eqn X Y h
    rw [heD] at hn hEq
    exact hx.not_lt ((hz X).mp (cusp_zero _ _ hEq hn))
  · intro hd hu
    have hd' : D.Δ = 0 := by
      rw [show D = W.map φ from rfl, map_Δ, hz]
      rwa [map_Δ] at hd
    have hu' : D.c₄ ≠ 0 := by
      rw [show D = W.map φ from rfl, map_c₄, ne_eq, hz]
      rw [map_c₄] at hu
      exact hu.not_lt
    obtain ⟨hf,hb⟩ := NodeCard.bound k D hd' hu' l hl'
    have hsize : Nat.card U ≤ l := by
      have ht' := Set.ncard_le_ncard_of_injOn (s := Set.univ) r
        (fun i _ => killed r i) hr.injOn hf
      rw [Set.ncard_univ] at ht'
      exact ht'.trans hb
    refine ⟨U,hsize,?_⟩
    intro i hi x y h he
    obtain ⟨a,b⟩ := hc i x y h he
    let X : R := ⟨x,a⟩
    let Y : R := ⟨y,b⟩
    have hn : ¬ D.toAffine.Nonsingular (φ X) (φ Y) := ho i hi X Y h he
    have hs := eqn X Y h
    constructor
    · apply (hz (2*Y + W.a₁*X + W.a₃)).mp
      by_contra h'
      simp only [map_add, map_mul, map_ofNat] at h'
      exact hn ((Affine.nonsingular_iff' ..).mpr ⟨hs, Or.inr h'⟩)
    · have eq : φ (3*X^2 + 2*W.a₂*X + W.a₄ - W.a₁*Y) = 0 := by
        by_contra h'
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at h'
        exact hn ((Affine.nonsingular_iff' ..).mpr ⟨hs, Or.inl (sub_ne_zero.mpr
          (sub_ne_zero.mp h').symm)⟩)
      have small (z : R) (h : φ z = 0) : v (R.subtype z) < 1 := (hz z).mp h
      have hh := small _ eq
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hh
      exact hh
