import OMAStatements.S_mo_306099
import Mathlib

namespace OMA_Helpers
open WeierstrassCurve OMA.S_mo_306099

lemma two_tors {k : Type} [Field k] [DecidableEq k] (W : WeierstrassCurve k) (x y : k)
    (h : W.toAffine.Nonsingular x y) :
    (2 : ℕ) • Affine.Point.some x y h = 0 ↔ 2 * y + W.a₁ * x + W.a₃ = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq]
  simp only [true_and, Affine.negY]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

lemma leg_disc {k : Type} [Field k] (l : k) : (legendre l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp only [legendre, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

lemma part1 {k : Type} [Field k] [DecidableEq k] (h2 : (2 : k) ≠ 0) (l : k) (h0 : l ≠ 0)
    (h1 : l ≠ 1) : (legendre l).Δ ≠ 0 ∧
        ∃ (h0 : (legendre l).toAffine.Nonsingular 0 0)
          (h1 : (legendre l).toAffine.Nonsingular 1 0),
          (2 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h0 = 0 ∧
          (2 : ℕ) • WeierstrassCurve.Affine.Point.some 1 0 h1 = 0 := by
  have hD : (legendre l).Δ ≠ 0 := by
    rw [leg_disc]
    have h16 : (16 : k) ≠ 0 := by
      have := pow_ne_zero 4 h2
      norm_num at this
      exact this
    exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero _ h0)) (pow_ne_zero _ (sub_ne_zero.2 h1))
  refine ⟨hD, (Affine.equation_iff_nonsingular_of_Δ_ne_zero hD).1 ?_,
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero hD).1 ?_, ?_, ?_⟩
  · rw [Affine.equation_iff]; simp [legendre]
  · rw [Affine.equation_iff]; simp [legendre]
  · rw [two_tors]; simp [legendre]
  · rw [two_tors]; simp [legendre]

lemma part2 {k : Type} [Field k] [DecidableEq k] [IsAlgClosed k]
    (W : WeierstrassCurve k) (P Q : W.toAffine.Point) (hD : W.Δ ≠ 0)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : P ≠ Q) (h2 : (2 : k) ≠ 0)
    (tP : (2 : ℕ) • P = 0) (tQ : (2 : ℕ) • Q = 0) :
    ∃! l : k, l ≠ 0 ∧ l ≠ 1 ∧ IsoToLegendre W P Q l := by
  rcases P with _ | ⟨x₁, y₁, n₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, n₂⟩
  · exact absurd rfl hQ
  rw [two_tors] at tP tQ
  have hx : x₂ - x₁ ≠ 0 := by
    intro h
    have hx : x₂ = x₁ := sub_eq_zero.1 h
    subst hx
    apply hPQ
    have : y₁ = y₂ := mul_left_cancel₀ h2 (by linear_combination tP - tQ)
    subst this
    rfl
  have e₁ := (Affine.equation_iff _ _).1 n₁.1
  have e₂ := (Affine.equation_iff _ _).1 n₂.1
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (x₂ - x₁) (n := 2) (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hx (by rw [← hu]; ring)
  obtain ⟨s, hs⟩ : ∃ s, s * u ^ 2 = y₂ - y₁ := ⟨(y₂ - y₁) / u ^ 2, by field_simp⟩
  have ex : x₂ = u ^ 2 + x₁ := by linear_combination -hu
  have ey : y₂ = u ^ 2 * s + y₁ := by linear_combination -hs
  subst ex ey
  have hs1 : W.a₁ + 2 * s = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu0)
    linear_combination tQ - tP
  set C : VariableChange k := ⟨Units.mk0 u hu0, x₁, s, y₁⟩ with hC
  have key : C • W = legendre (C • W).a₄ := by
    ext
    · simp [legendre, variableChange_a₁, hC, hs1]
    · simp only [legendre, variableChange_a₂, variableChange_a₄, hC, Units.val_inv_eq_inv_val,
        Units.val_mk0]
      field_simp
      apply mul_left_cancel₀ (pow_ne_zero 2 hu0)
      linear_combination e₁ - e₂
    · simp only [legendre, variableChange_a₃, hC]
      rw [mul_eq_zero]; right
      linear_combination tP
    · rfl
    · simp only [legendre, variableChange_a₆, hC]
      rw [mul_eq_zero]; right
      linear_combination -e₁
  have hD' : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hD
  rw [key, leg_disc] at hD'
  refine ⟨(C • W).a₄, ⟨?_, ?_, C, key, n₁, n₂, rfl, rfl⟩, ?_⟩
  · intro h; apply hD'; rw [h]; ring
  · intro h; apply hD'; rw [h]; ring
  · rintro m ⟨-, -, C', hC', hP', hQ', eP, eQ⟩
    rw [Affine.Point.some.injEq] at eP eQ
    obtain ⟨p1, p2⟩ := eP
    obtain ⟨q1, q2⟩ := eQ
    have hr : C'.r = x₁ := p1.symm
    have ht : C'.t = y₁ := p2.symm
    have huu : (C'.u : k) ^ 2 = u ^ 2 := by linear_combination -q1 + p1
    have hss : C'.s = s := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hu0)
      linear_combination -q2 + p2 - C'.s * huu
    have h4 : m = (C' • W).a₄ := by rw [hC']; rfl
    rw [h4, variableChange_a₄, variableChange_a₄, hr, ht, hss]
    simp only [hC, Units.val_inv_eq_inv_val, Units.val_mk0]
    have : ((C'.u : k)⁻¹) ^ 4 = (u⁻¹) ^ 4 := by
      rw [inv_pow, inv_pow, show (C'.u : k) ^ 4 = ((C'.u : k) ^ 2) ^ 2 by ring, huu]
      ring
    rw [this]

lemma part3 {k : Type} [Field k] (l m : k)
    (h : ∃ C : WeierstrassCurve.VariableChange k, C • legendre m = legendre l ∧ C.r = 0 ∧
          C.t = 0 ∧ (C.u : k) ^ 2 + C.r = 1 ∧ (C.u : k) ^ 2 * C.s + C.t = 0) : l = m := by
  obtain ⟨C, hC, hr, ht, hu, hs⟩ := h
  rw [hr, add_zero] at hu
  rw [hu, ht, one_mul, add_zero] at hs
  have h4 : l = (C • legendre m).a₄ := by rw [hC]; rfl
  rw [h4, variableChange_a₄, hr, ht, hs]
  have : ((C.u⁻¹ : kˣ) : k) ^ 4 = 1 := by
    rw [Units.val_inv_eq_inv_val, inv_pow, show (C.u : k) ^ 4 = ((C.u : k) ^ 2) ^ 2 by ring, hu]
    simp
  rw [this]
  simp [legendre]

lemma part4 {k : Type} [Field k] (l : k) [(legendre l).IsElliptic] :
    (legendre l).j = 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) := by
  have hD : (legendre l).Δ ≠ 0 := (legendre l).isUnit_Δ.ne_zero
  have hc : (legendre l).c₄ = 16 * (l ^ 2 - l + 1) := by
    simp only [legendre, c₄, b₂, b₄]; ring
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ', hc]
  rw [leg_disc] at hD ⊢
  have h16 : (16 : k) ≠ 0 := by rintro h; apply hD; rw [h]; ring
  have h0 : l ≠ 0 := by rintro h; apply hD; rw [h]; ring
  have h1 : l - 1 ≠ 0 := by rintro h; apply hD; rw [h]; ring
  field_simp
  ring

lemma part5 {k : Type} [Field k] (W : WeierstrassCurve k) [W.IsElliptic] (j0 : W.j ≠ 0)
    (j1 : W.j ≠ 1728) (C : VariableChange k) (hC : C • W = W) :
        (∀ x y : k, (C.u : k) ^ 2 * x + C.r = x ∧
          (C.u : k) ^ 3 * y + (C.u : k) ^ 2 * C.s * x + C.t = y) ∨
        (∀ x y : k, (C.u : k) ^ 2 * x + C.r = x ∧
          (C.u : k) ^ 3 * y + (C.u : k) ^ 2 * C.s * x + C.t = W.toAffine.negY x y) := by
  have hD : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have c4 : W.c₄ ≠ 0 := fun h => j0 (W.j_eq_zero h)
  have c6 : W.c₆ ≠ 0 := by
    intro h
    apply j1
    have := W.c_relation
    rw [h] at this
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ']
    field_simp
    linear_combination -this
  have hc4 := W.variableChange_c₄ C
  have hc6 := W.variableChange_c₆ C
  have h1 := W.variableChange_a₁ C
  have h2 := W.variableChange_a₂ C
  have h3 := W.variableChange_a₃ C
  have h4 := W.variableChange_a₄ C
  have h6 := W.variableChange_a₆ C
  rw [hC] at hc4 hc6 h1 h2 h3 h4 h6
  have huv : (C.u : k) * ((C.u⁻¹ : kˣ) : k) = 1 := C.u.mul_inv
  generalize ((C.u⁻¹ : kˣ) : k) = v at *
  generalize (C.u : k) = u at *
  generalize C.r = r at *
  generalize C.s = s at *
  generalize C.t = t at *
  have v4 : v ^ 4 = 1 := mul_right_cancel₀ c4 (by linear_combination -hc4)
  have v6 : v ^ 6 = 1 := mul_right_cancel₀ c6 (by linear_combination -hc6)
  have v2 : v ^ 2 = 1 := by linear_combination v6 - v ^ 2 * v4
  have u2 : u ^ 2 = 1 := by linear_combination (u * v + 1) * huv - u ^ 2 * v2
  have huv' : u = v := by linear_combination v * u2 - u * huv
  subst huv'
  simp only [Affine.negY]
  have hc4d : W.c₄ = (W.a₁ ^ 2 + 4 * W.a₂) ^ 2 - 24 * (2 * W.a₄ + W.a₁ * W.a₃) := by
    simp only [c₄, b₂, b₄]
  have e2 : 3 * r = s * W.a₁ + s ^ 2 := by
    linear_combination -h2 - (W.a₂ - s * W.a₁ + 3 * r - s ^ 2) * u2
  have e1 : u * W.a₁ = W.a₁ + 2 * s := by
    linear_combination u * h1 + (W.a₁ + 2 * s) * u2
  have e3 : u * W.a₃ = W.a₃ + r * W.a₁ + 2 * t := by
    linear_combination u * h3 + (W.a₃ + r * W.a₁ + 2 * t) * v4
  have e4 : - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t = 0 := by
    linear_combination -h4 - (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t) * v4
  have e6 : r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ = 0 := by
    linear_combination -h6 - (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁) * v6
  have f2 : 12 * r = 0 := by
    linear_combination 4 * e2 - (W.a₁ + 2 * s + u * W.a₁) * e1 + W.a₁ ^ 2 * u2
  have f4 : r * (W.a₁ ^ 2 + 4 * W.a₂) + 6 * r ^ 2 = 0 := by
    linear_combination 2 * e4 - (W.a₃ + r * W.a₁ + 2 * t) * e1 - u * W.a₁ * e3 + W.a₁ * W.a₃ * u2
  have hr : r = 0 := by
    have : W.c₄ * r = 0 := by
      rw [hc4d]
      linear_combination (W.a₁ ^ 2 + 4 * W.a₂ - 6 * r) * f4 + (3 * r ^ 2 - 2 * (2 * W.a₄ + W.a₁ * W.a₃)) * f2
    exact (mul_eq_zero.1 this).resolve_left c4
  subst hr
  have hu : (u - 1) * (u + 1) = 0 := by linear_combination u2
  by_cases ch : (2 : k) = 0
  · have a1 : W.a₁ ≠ 0 := by
      intro h
      apply c4
      rw [hc4d, h]
      linear_combination (8 * W.a₂ ^ 2 - 24 * W.a₄) * ch
    have hu1 : u = 1 := by
      rcases mul_eq_zero.1 hu with h | h
      · linear_combination h
      · linear_combination h - ch
    subst hu1
    have hs : s * (W.a₁ + s) = 0 := by linear_combination -e2
    rcases mul_eq_zero.1 hs with h | h
    · subst h
      have ht : t = 0 := by
        have : t * W.a₁ = 0 := by linear_combination -e4
        exact (mul_eq_zero.1 this).resolve_right a1
      subst ht
      left; intro x y; constructor <;> ring
    · have h' : s = -W.a₁ := by linear_combination h
      subst h'
      have ht : t = -W.a₃ := by
        have : (t + W.a₃) * W.a₁ = 0 := by linear_combination e4
        linear_combination (mul_eq_zero.1 this).resolve_right a1
      subst ht
      right; intro x y; constructor
      · ring
      · linear_combination y * ch
  · rcases mul_eq_zero.1 hu with h | h
    · have hu1 : u = 1 := by linear_combination h
      subst hu1
      have hs : s = 0 := (mul_eq_zero.1 (show 2 * s = 0 by linear_combination -e1)).resolve_left ch
      have ht : t = 0 := (mul_eq_zero.1 (show 2 * t = 0 by linear_combination -e3)).resolve_left ch
      subst hs ht
      left; intro x y; constructor <;> ring
    · have hu1 : u = -1 := by linear_combination h
      subst hu1
      have hs : s = -W.a₁ := mul_left_cancel₀ ch (by linear_combination -e1)
      have ht : t = -W.a₃ := mul_left_cancel₀ ch (by linear_combination -e3)
      subst hs ht
      right; intro x y; constructor <;> ring

lemma part6 {k : Type} [Field k] (W : WeierstrassCurve k) :
    (WeierstrassCurve.VariableChange.mk (-1) 0 (-W.a₁) (-W.a₃)) • W = W := by
  have h : (((-1 : kˣ)⁻¹ : kˣ) : k) = -1 := by simp
  ext
  · rw [variableChange_a₁, h]; ring
  · rw [variableChange_a₂, h]; ring
  · rw [variableChange_a₃, h]; ring
  · rw [variableChange_a₄, h]; ring
  · rw [variableChange_a₆, h]; ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_306099.main := by
  intro k _ _ _
  refine ⟨fun h2 => ⟨fun l h0 h1 => OMA_Helpers.part1 h2 l h0 h1, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro W P Q hD hP hQ hPQ tP tQ
    exact OMA_Helpers.part2 W P Q hD hP hQ hPQ h2 tP tQ
  · intro l m h
    exact OMA_Helpers.part3 l m h
  · intro l _
    exact OMA_Helpers.part4 l
  · intro W _ j0 j1 C hC
    exact OMA_Helpers.part5 W j0 j1 C hC
  · intro W
    exact OMA_Helpers.part6 W
