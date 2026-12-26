import OMAStatements.S_mo_480963
import Mathlib

namespace OMA_H_S
open WeierstrassCurve Affine

lemma key {K F : Type} [Field K] [Field F] [DecidableEq F] {φ : K →+* F} (s : F) {a b d A B : K}
    (hd : d ≠ 0) (hs : s ^ 2 = φ d) (hA : A = d^2*a) (hB : B = d^3*b) :
    (∃ C : VariableChange F, C • (⟨0,0,0,A,B⟩ : WeierstrassCurve K).map φ =
      (⟨0,0,0,a,b⟩ : WeierstrassCurve K).map φ) ∧
    Nonempty (((⟨0,0,0,A,B⟩ : WeierstrassCurve K).map φ).toAffine.Point ≃+
      ((⟨0,0,0,a,b⟩ : WeierstrassCurve K).map φ).toAffine.Point) := by
  have hs0 : s ≠ 0 := fun h => hd (φ.injective (by simp [← hs, h]))
  have m (x y : K) : (⟨0,0,0,x,y⟩ : WeierstrassCurve K).map φ = ⟨0,0,0,φ x,φ y⟩ := by ext <;> simp
  subst hA hB
  rw [m, m, map_mul, map_mul, map_pow, map_pow, ← hs]
  refine ⟨⟨⟨.mk0 s hs0, 0, 0, 0⟩, by ext <;> simp [variableChange_def] <;> field_simp⟩, ?_⟩
  have ns : ∀ x y, Nonsingular ⟨0,0,0,(s^2)^2*φ a,(s^2)^3*φ b⟩ x y ↔
      Nonsingular ⟨0,0,0,φ a,φ b⟩ (x/s^2) (y/s^3) := by
    intro x y
    simp [nonsingular_iff, equation_iff]
    field_simp
    simp
  refine ⟨⟨fun | .zero => .zero | .some x y p => .some _ _ ((ns x y).1 p),
    fun | .zero => .zero | .some x y p => .some (x*s^2) (y*s^3) ((ns _ _).2 (by simpa [hs0])),
    ?_, ?_⟩, ?_⟩
  iterate 2 (rintro (_ | _) <;> simp [hs0])
  rintro (_ | ⟨x, y, p⟩) (_ | ⟨x', y', p'⟩)
  iterate 3 rfl
  dsimp only
  by_cases hc : x = x' ∧ y = -y'
  · rw [Point.add_of_Y_eq hc.1 (by simp [hc.2]),
      Point.add_of_Y_eq (by rw [hc.1]) (by simp [hc.2, neg_div])]
    rfl
  rw [Point.add_some (by simpa using hc), Point.add_some (by simpa [hs0, ← neg_div] using hc)]
  simp only [Point.some.injEq]
  by_cases hx : x = x'
  · subst hx
    obtain rfl := Y_eq_of_Y_ne p.1 p'.1 rfl (by simpa using hc)
    simp at hc
    have : y + y ≠ 0 := fun h => hc (by linear_combination h)
    simp [Affine.slope, addY, hs0, ← neg_div, hc]
    constructor <;> field_simp <;> ring
  have : x - x' ≠ 0 := sub_ne_zero.2 hx
  simp [Affine.slope, addY, hs0, hx]
  constructor <;> field_simp

lemma nov {K : Type} [Field K] (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) {a b a' b' : K}
    {C : VariableChange K} (h : C • (⟨0,0,0,a,b⟩ : WeierstrassCurve K) = ⟨0,0,0,a',b'⟩) :
    ∃ v : K, v ^ 6 * b = b' := by
  obtain ⟨u, r, s, t⟩ := C
  simp [WeierstrassCurve.ext_iff, variableChange_def, h2] at h
  obtain ⟨rfl, h, rfl, -, h'⟩ := h
  obtain rfl : r = 0 := by simpa [h3] using h
  exact ⟨↑u⁻¹, by simpa using h'⟩

end OMA_H_S

open WeierstrassCurve Affine OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_480963.main := by
  refine ⟨?_, ?_⟩
  · intro K _ h2 h3 a b d _ hb hd hsq E Ed _
    have hΔ : Ed.Δ = d^6 * E.Δ := by simp [E, Ed, Δ, b₂, b₄, b₆, b₈]; ring
    refine ⟨⟨hΔ ▸ (IsUnit.mk0 _ (pow_ne_zero 6 hd)).mul E.isUnit_Δ⟩, ?_,
      fun F _ _ φ s hs => key s hd hs rfl rfl, fun C h => let ⟨v, hv⟩ := nov h2 h3 h;
        hsq ⟨v^3/d, by field_simp; linear_combination -mul_right_cancel₀ hb hv⟩⟩
    intro
    have := E.isUnit_Δ.ne_zero
    simp only [j, Units.val_inv_eq_inv_val, coe_Δ', hΔ,
      (show Ed.c₄ = d^2 * E.c₄ by simp [E, Ed, c₄, b₂, b₄]; ring)]
    field_simp
  intro E E'
  have n8 : ¬IsSquare (8:ℚ) := by norm_num
  have hP : E.toAffine.Nonsingular 0 1 := by norm_num [E, nonsingular_iff, equation_iff]
  have hy : (1:ℚ) ≠ E.toAffine.negY 0 1 := by norm_num [E]
  have h3P : ∃ P : E.toAffine.Point, P ≠ 0 ∧ (3 : ℕ) • P = 0 := by
    refine ⟨_, Point.some_ne_zero hP, ?_⟩
    rw [succ_nsmul, two_nsmul, Point.add_self_of_Y_ne hy, add_eq_zero_iff_eq_neg, Point.neg_some,
      Point.some.injEq, slope_of_Y_ne rfl hy]
    norm_num [E, addY]
  have h3Q : ∀ Q : E'.toAffine.Point, Q ≠ 0 → (3 : ℕ) • Q ≠ 0 := by
    rintro (_ | ⟨x, y, p⟩) hQ h
    · exact hQ rfl
    have eq : y ^ 2 = x ^ 3 + 8 := by simpa [E', equation_iff] using p.1
    rw [succ_nsmul, two_nsmul, add_eq_zero_iff_eq_neg] at h
    by_cases hy : y = E'.toAffine.negY x y
    · simp [Point.add_self_of_Y_eq hy] at h
    rw [Point.add_self_of_Y_ne hy, Point.neg_some, Point.some.injEq] at h
    have hX := h.1
    rw [slope_of_Y_ne rfl hy] at hX
    have hy0 : y ≠ 0 := by rintro rfl; simp [E'] at hy
    simp [E'] at hX
    field_simp at hX
    rcases mul_eq_zero.1 (by linear_combination (-1/3 : ℚ) * hX + (-4 * x) * eq :
      x * (x^3 + 32) = 0) with rfl | h0
    · exact n8 ⟨y, by linear_combination -eq⟩
    · linarith [sq_nonneg y]
  exact ⟨⟨.mk0 _ (by simp [E, Δ, b₂, b₄, b₆, b₈])⟩, ⟨.mk0 _ (by simp [E', Δ, b₂, b₄, b₆, b₈])⟩,
    by simp [j, E, E', c₄, b₂, b₄],
    fun F _ _ φ s hs => key s two_ne_zero (by simp [hs]) (by norm_num) (by norm_num),
    fun C h => let ⟨v, hv⟩ := nov two_ne_zero three_ne_zero h; n8 ⟨v^3, by linear_combination -hv⟩,
    h3P, h3Q, ⟨fun e => let ⟨P, h0, h3⟩ := h3P;
      h3Q (e P) (by simpa using h0) (by rw [← map_nsmul, h3, map_zero])⟩, by decide, by decide⟩
