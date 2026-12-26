import OMAStatements.S_mo_312490
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312490.main := by
  refine ⟨fun g n _ ↦ by omega, fun m ↦ MonoidHom.normal_ker _, ?_, ?_⟩
  · intro p hp
    have hpr : p.Prime := hp.out
    let e : {q : ZMod p × ZMod p × ZMod p × ZMod p // q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 1} ≃
        ((ZMod p)ˣ × ZMod p) ⊕ ((ZMod p)ˣ × ZMod p × ZMod p) :=
      { toFun := fun ⟨⟨a, b, c, d⟩, h⟩ ↦
          if ha : a = 0 then
            have hb : b ≠ 0 := fun hb0 ↦ by
              dsimp only at h
              rw [ha, hb0, zero_mul, zero_mul, sub_self] at h
              exact zero_ne_one h
            Sum.inl (Units.mk0 b hb, d)
          else
            Sum.inr (Units.mk0 a ha, b, c)
        invFun := fun s ↦ match s with
          | Sum.inl (b, d) =>
            ⟨(0, b.val, -(↑b⁻¹ : ZMod p), d), by
              dsimp only; rw [zero_mul, zero_sub, mul_neg, neg_neg]; exact b.mul_inv⟩
          | Sum.inr (a, b, c) =>
            ⟨(a.val, b, c, (1 + b * c) * (↑a⁻¹ : ZMod p)), by
              have ha : (a : ZMod p) * (↑a⁻¹ : ZMod p) = 1 := a.mul_inv
              calc (a : ZMod p) * ((1 + b * c) * (↑a⁻¹ : ZMod p)) - b * c
                  = ((a : ZMod p) * (↑a⁻¹ : ZMod p)) * (1 + b * c) - b * c := by ring
                _ = 1 := by rw [ha]; ring⟩
        left_inv := fun ⟨⟨a, b, c, d⟩, h⟩ ↦ by
          by_cases ha : a = 0
          · simp only [dif_pos ha]
            apply Subtype.ext
            have hbc : b * c = -1 := by
              rw [ha, zero_mul, zero_sub] at h
              exact neg_eq_iff_eq_neg.mp h
            have hb : b ≠ 0 := fun hb0 ↦ by
              rw [hb0, zero_mul] at hbc
              exact zero_ne_one (neg_eq_zero.mp hbc.symm).symm
            have hc : c = -(b⁻¹) := by
              have : b * c = b * (-b⁻¹) := by rw [hbc, mul_neg, mul_inv_cancel₀ hb]
              exact mul_left_cancel₀ hb this
            simp [ha, hc]
          · simp only [dif_neg ha]
            apply Subtype.ext
            have hd : d = (1 + b * c) * a⁻¹ := by
              have h1 : a * d = 1 + b * c := by linear_combination h
              calc d = a⁻¹ * (a * d) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
                _ = (1 + b * c) * a⁻¹ := by rw [h1, mul_comm]
            simp [hd]
        right_inv := fun s ↦ by
          cases s with
          | inl bd =>
            rcases bd with ⟨b, d⟩
            simp
          | inr abc =>
            rcases abc with ⟨a, b, c⟩
            have ha : (a : ZMod p) ≠ 0 := a.ne_zero
            simp [ha] }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, ZMod.card_units, ZMod.card]
    have hp1 : 1 ≤ p := hpr.one_le
    have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hpr.pos
    zify [hp1, hp2]
    ring
  · intro R _ g
    dsimp only
    constructor
    · rw [Matrix.fromBlocks_transpose]
      ext i j
      cases i <;> cases j <;> simp [Matrix.fromBlocks]
    · rw [Matrix.fromBlocks_multiply]
      ext i j; cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
