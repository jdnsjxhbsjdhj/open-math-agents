import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Excluding the two exceptional invariants

If c₄ vanishes then the discriminant is a unit, contradicting the square
classes modulo five. For c₆ the obstruction is at two. The fourth power of
a₁ determines c₄ modulo eight, so an even c₄ contributes at least nine
factors of two to c₄³. Only six of these can be cancelled by 1728.
-/

open WeierstrassCurve

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro W _ hcop
  have rel := W.c_relation
  constructor
  · intro h
    rw [h, isCoprime_zero_left] at hcop
    rw [h, zero_pow (by decide : 3 ≠ 0), zero_sub] at rel
    have hz := congrArg (Int.castRingHom (ZMod 5)) rel
    have bad : ∀ z : ZMod 5, (1728 : ZMod 5) ≠ -z ^ 2 ∧
        (1728 : ZMod 5) * (-1) ≠ -z ^ 2 := by decide
    rcases Int.isUnit_iff.mp hcop with hΔ | hΔ
    · rw [hΔ, mul_one] at hz
      exact (bad W.c₆).1 (by simpa only [Int.coe_castRingHom, Int.cast_ofNat, Int.cast_neg, Int.cast_pow] using hz)
    · rw [hΔ] at hz
      exact (bad W.c₆).2 (by
        simpa only [Int.coe_castRingHom, Int.cast_ofNat, Int.cast_one, Int.cast_mul, Int.cast_neg, Int.cast_pow] using hz)
  · intro h
    rw [h, zero_pow two_ne_zero, sub_zero] at rel
    have hc : (W.c₄ : ZMod 8) = (W.a₁ : ZMod 8) ^ 4 := by
      simp only [c₄, b₂, Int.cast_sub, Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      have e : (8 : ZMod 8) = 0 := by decide
      linear_combination ((W.a₁ : ZMod 8) ^ 2 * W.a₂ + 2 * (W.a₂ : ZMod 8) ^ 2 -
        3 * (W.b₄ : ZMod 8)) * e
    have hc3 : (W.c₄ : ZMod 8) ^ 3 = 0 := by
      rw [← Int.cast_pow, ← rel, Int.cast_mul, Int.cast_ofNat, show (1728 : ZMod 8) = 0 by decide,
        zero_mul]
    have h8 : (8 : ℤ) ∣ W.c₄ := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
      rw [hc] at hc3 ⊢
      exact (show ∀ z : ZMod 8, (z ^ 4) ^ 3 = 0 → z ^ 4 = 0 by decide) _ hc3
    obtain ⟨k, hk⟩ := h8
    rw [hk] at rel
    obtain ⟨u, v, hu⟩ := hcop
    rw [hk] at hu
    have he : 27 * W.Δ = 8 * k ^ 3 := by linarith only [rel]
    have hd : (2 : ℤ) ∣ W.Δ := ⟨4 * k ^ 3 - 13 * W.Δ, by linarith only [he]⟩
    have h1 : (2 : ℤ) ∣ 1 := by
      rw [← hu]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : (2 : ℤ) ∣ 8) _) _)
        (dvd_mul_of_dvd_right hd _)
    norm_num at h1
