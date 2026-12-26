import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_addEquiv_point_variableChange.lean
-- Point addition argument adapted from Fermat's Last Theorem in Lean 4,
-- copyright 2026 Anthropic, PBC. Apache-2.0.
-- Specialised to dilations with zero translation and shear.

open WeierstrassCurve
open scoped WithZero

namespace NodeScale

section
variable {K : Type} [Field K]

private def model (E : WeierstrassCurve K) (a : K) : WeierstrassCurve K :=
  ⟨a * E.a₁, a ^ 2 * E.a₂, a ^ 3 * E.a₃, a ^ 4 * E.a₄, a ^ 6 * E.a₆⟩

private lemma on_model {E : WeierstrassCurve K} {a x y : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0)
    (h : E.toAffine.Nonsingular x y) :
    (model E a).toAffine.Nonsingular (a ^ 2 * x) (a ^ 3 * y) := by
  have hc : model E a = (⟨(Units.mk0 a ha)⁻¹, 0, 0, 0⟩ : VariableChange K) • E := by
    simp [model, variableChange_def]
  have hd' : (model E a).Δ ≠ 0 := by
    rw [hc, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hd
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd').mp
  have he := (Affine.equation_iff x y).mp h.1
  simp only [Affine.equation_iff, model, toAffine]
  linear_combination a ^ 6 * he

private lemma neg_y (E : WeierstrassCurve K) (a x y : K) :
    (model E a).toAffine.negY (a ^ 2 * x) (a ^ 3 * y) = a ^ 3 * E.toAffine.negY x y := by
  simp only [Affine.negY, model, toAffine]
  ring

private lemma ratio {u : K} (hu : u ≠ 0) (a x y : K) :
    u * (a * x) / (u * y) = a * (x / y) := by
  rw [mul_div_mul_left _ _ hu, mul_div_assoc]

variable [DecidableEq K]

private lemma slope (E : WeierstrassCurve K) {a : K} (ha : a ≠ 0) (x z y w : K) :
    (model E a).toAffine.slope (a ^ 2 * x) (a ^ 2 * z) (a ^ 3 * y) (a ^ 3 * w) =
      a * E.toAffine.slope x z y w := by
  simp only [Affine.slope, neg_y, mul_right_inj' (pow_ne_zero 2 ha),
    mul_right_inj' (pow_ne_zero 3 ha)]
  split_ifs
  · rw [mul_zero]
  · rw [← mul_sub, ← ratio (pow_ne_zero 3 ha) a]
    congr 1
    simp only [model, toAffine]
    ring
  · rw [← mul_sub, ← mul_sub, ← ratio (pow_ne_zero 2 ha) a]
    congr 1
    ring

private def liftPoint {E : WeierstrassCurve K} {a : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0) :
    E.toAffine.Point → (model E a).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ (on_model hd ha h)

private noncomputable def liftHom {E : WeierstrassCurve K} {a : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0) :
    E.toAffine.Point →+ (model E a).toAffine.Point where
  toFun := liftPoint hd ha
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x, y, h⟩) (_ | ⟨z, w, g⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x = z ∧ y = E.toAffine.negY z w
      · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        simp only [liftPoint, Affine.Point.zero_def]
        exact (Affine.Point.add_of_Y_eq (congrArg (a ^ 2 * ·) hxy.1)
          (by rw [neg_y, hxy.2])).symm
      · have hxy' : ¬(a ^ 2 * x = a ^ 2 * z ∧ a ^ 3 * y =
            (model E a).toAffine.negY (a ^ 2 * z) (a ^ 3 * w)) := by
          simpa only [neg_y, mul_right_inj' (pow_ne_zero 2 ha),
            mul_right_inj' (pow_ne_zero 3 ha)] using hxy
        rw [Affine.Point.add_some hxy]
        simp only [liftPoint]
        rw [Affine.Point.add_some hxy', Affine.Point.some.injEq, slope E ha]
        simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, model, toAffine]
        constructor <;> ring

private lemma injective {E : WeierstrassCurve K} {a : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0) :
    Function.Injective (liftHom hd ha) := by
  change Function.Injective (liftPoint hd ha)
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨z, w, g⟩) he
  · rfl
  · cases he
  · cases he
  · simpa only [liftPoint, Affine.Point.some.injEq, mul_right_inj' (pow_ne_zero 2 ha),
      mul_right_inj' (pow_ne_zero 3 ha)] using he
end

section
variable {K : Type} [Field K]

-- Outside the integral chart the leading monomials must have equal value.
private lemma bounds (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K)
    (hl : ∀ t ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v t ≤ 1)
    {x y : K} (h : E.toAffine.Nonsingular x y) :
    (v x ≤ 1 ∧ v y ≤ 1) ∨ (1 < v x ∧ v x < v y ∧ v y ^ 2 = v x ^ 3) := by
  have h₁ : v (E.a₁ * x) ≤ v x := by
    rw [v.map_mul]
    exact mul_le_of_le_one_left zero_le (hl _ (by simp))
  have h₂ : v (E.a₂ * x ^ 2) ≤ v x ^ 2 := by
    rw [v.map_mul, v.map_pow]
    exact mul_le_of_le_one_left zero_le (hl _ (by simp))
  have h₄ : v (E.a₄ * x) ≤ v x := by
    rw [v.map_mul]
    exact mul_le_of_le_one_left zero_le (hl _ (by simp))
  have h₆ : v E.a₆ ≤ 1 := hl _ (by simp)
  let m := E.a₁ * x + E.a₃
  let r := E.a₂ * x ^ 2 + E.a₄ * x + E.a₆
  have he : y ^ 2 + m * y = x ^ 3 + r := by
    unfold m r
    rw [add_mul, ← add_assoc, ← add_assoc (x ^ 3), ← add_assoc (x ^ 3)]
    exact (Affine.equation_iff x y).mp h.1
  have hm : v m ≤ max (v x) 1 :=
    v.map_add_le (h₁.trans (le_max_left _ _)) ((hl E.a₃ (by simp)).trans (le_max_right _ _))
  have hbig (hy : max (v x) 1 < v y) : v (x ^ 3 + r) = v y ^ 2 := by
    have ht : v (m * y) < v (y ^ 2) := by
      rw [v.map_mul, v.map_pow, pow_two]
      exact mul_lt_mul_of_pos_right (hm.trans_lt hy) (lt_of_le_of_lt zero_le hy)
    rw [← he, v.map_add_eq_of_lt_left ht, v.map_pow]
  rcases le_or_gt (v x) 1 with hx | hx
  · left
    refine ⟨hx, le_of_not_gt fun hy => ?_⟩
    have hr : v (x ^ 3 + r) ≤ 1 := by
      refine v.map_add_le ?_ (v.map_add_le
        (v.map_add_le (h₂.trans (pow_le_one₀ zero_le hx)) (h₄.trans hx)) h₆)
      rw [v.map_pow]
      exact pow_le_one₀ zero_le hx
    rw [hbig (by rwa [max_eq_right hx])] at hr
    exact (one_lt_pow₀ hy (by decide : (2 : ℕ) ≠ 0)).not_ge hr
  · have h2 : v x < v x ^ 2 := lt_self_pow₀ hx (by decide)
    have h3 : v x ^ 2 < v x ^ 3 := pow_lt_pow_right₀ hx (by decide)
    have hr : v (x ^ 3 + r) = v x ^ 3 := by
      have ht : v r < v (x ^ 3) := by
        rw [v.map_pow]
        exact v.map_add_lt (v.map_add_lt (h₂.trans_lt h3) (h₄.trans_lt (h2.trans h3)))
          (h₆.trans_lt (hx.trans (h2.trans h3)))
      rw [v.map_add_eq_of_lt_left ht, v.map_pow]
    rw [max_eq_left hx.le] at hm hbig
    have hy : v x < v y := by
      by_contra! hy
      have hw : v (y ^ 2 + m * y) ≤ v x ^ 2 := by
        apply v.map_add_le
        · rw [v.map_pow]
          exact pow_le_pow_left₀ zero_le hy _
        · rw [v.map_mul, pow_two]
          exact mul_le_mul hm hy zero_le zero_le
      rw [he, hr] at hw
      exact h3.not_ge hw
    exact .inr ⟨hx, hy, (hbig hy).symm.trans hr⟩

private def size (v : Valuation K ℤᵐ⁰) {E : Affine K} : E.Point → ℤᵐ⁰
  | .zero => 0
  | .some x _ _ => v x

private lemma small (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K)
    (hl : ∀ t ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v t ≤ 1)
    {a : K} (ha : v a < 1) :
    ∀ t ∈ ({(model E a).a₁, (model E a).a₂, (model E a).a₃,
             (model E a).a₄, (model E a).a₆} : Set K), v t < 1 := by
  intro t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · simp only [model, v.map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le ha (hl _ (by simp))
  all_goals
    simp only [model, v.map_mul, v.map_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (pow_lt_one₀ zero_le ha (by decide))
      (hl _ (by simp))
end

theorem scale (K : Type) [Field K] [CharZero K] [DecidableEq K] (v : Valuation K ℤᵐ⁰)
    (E : WeierstrassCurve K)
    (hl : ∀ x ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v x ≤ 1)
    (hd : E.Δ ≠ 0) (l : ℕ) [Fact l.Prime]
    (T : (Fin 2 → ZMod l) →+ E.toAffine.Point) (ht : Function.Injective T)
    (hb : ¬ ∀ (i : Fin 2 → ZMod l) (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1) :
    ∃ (D : WeierstrassCurve K) (U : (Fin 2 → ZMod l) →+ D.toAffine.Point),
      Function.Injective U ∧
      (∀ x ∈ ({D.a₁, D.a₂, D.a₃, D.a₄, D.a₆} : Set K), v x < 1) ∧
      (∀ (i : Fin 2 → ZMod l) (x y : K) (h : D.toAffine.Nonsingular x y),
        U i = .some x y h → v x ≤ 1 ∧ v y ≤ 1) ∧
      ∃ (i : Fin 2 → ZMod l) (x y : K) (h : D.toAffine.Nonsingular x y),
        U i = .some x y h ∧ v x = 1 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => size v (T j)) Finset.univ_nonempty
  have hmax : 1 < size v (T i) := by
    by_contra! hle
    apply hb
    intro j x y h he
    have hx := (hi j (Finset.mem_univ j)).trans hle
    rw [he] at hx
    exact (bounds v E hl h).resolve_right fun hh => hh.1.not_ge hx
  cases he : T i with
  | zero =>
    rw [he] at hmax
    exact False.elim (hmax.not_ge zero_le_one)
  | some x y h =>
    rw [he] at hmax
    change 1 < v x at hmax
    obtain ⟨_, hxy, hy⟩ := (bounds v E hl h).resolve_left fun hh => hmax.not_ge hh.1
    have hx0 := zero_lt_one.trans hmax
    have hy0 := hx0.trans hxy
    let a := x / y
    have ha : a ≠ 0 := div_ne_zero (v.ne_zero_iff.mp hx0.ne') (v.ne_zero_iff.mp hy0.ne')
    have hva : v a < 1 := by
      rw [show a = x / y from rfl, v.map_div]
      exact (div_lt_one₀ hy0).mpr hxy
    have hu : v a ^ 2 * v x = 1 := by
      rw [show a = x / y from rfl, v.map_div, div_pow, hy, div_mul_eq_mul_div₀, ← pow_succ]
      exact div_self_eq_one₀.mpr (pow_ne_zero 3 hx0.ne')
    have hs := small v E hl hva
    refine ⟨model E a, (liftHom hd ha).comp T, (injective hd ha).comp ht, hs, ?_, ?_⟩
    · intro j z w g hj
      apply (bounds v (model E a) (fun t ht' => (hs t ht').le) g).resolve_right
      intro hz
      apply hz.1.not_ge
      change liftPoint hd ha (T j) = .some z w g at hj
      have hj' := hi j (Finset.mem_univ j)
      rw [he] at hj'
      cases hp : T j with
      | zero =>
        rw [hp] at hj
        cases hj
      | some r s f =>
        rw [hp] at hj hj'
        simp only [liftPoint, Affine.Point.some.injEq] at hj
        rw [← hj.1, v.map_mul, v.map_pow]
        exact (mul_le_mul_of_nonneg_left hj' zero_le).trans hu.le
    · refine ⟨i, a ^ 2 * x, a ^ 3 * y, on_model hd ha h, ?_, ?_⟩
      · change liftPoint hd ha (T i) = _
        simp only [he, liftPoint]
      · rw [v.map_mul, v.map_pow, hu]

end NodeScale

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 :=
  NodeScale.scale
