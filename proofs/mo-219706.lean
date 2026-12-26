import OMAStatements.S_mo_219706
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219706.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Fin.sum_univ_four] at hx
    refine ⟨?_, ?_, ?_⟩
    · intro a
      fin_cases a <;> simp [OMA.S_mo_219706.frame, Fin.sum_univ_four] <;> ring
    · intro a b
      fin_cases a <;> fin_cases b <;>
        simp [OMA.S_mo_219706.frame, Fin.sum_univ_four] <;> linarith
    · intro a
      funext i
      fin_cases a <;> fin_cases i <;> simp [OMA.S_mo_219706.frame]
  · intro p hp G _
    refine ⟨fun e => ?_⟩
    haveI : NeZero p := ⟨by omega⟩
    have hc : Nat.card G * Nat.card G = p := by
      rw [← Nat.card_prod, ← Nat.card_congr e.toEquiv, Nat.card_zmod]
    have h0 : Nat.card G • (1 : ZMod p) = 0 := by
      apply e.injective
      rw [map_nsmul, map_zero]
      ext
      · exact card_nsmul_eq_zero'
      · exact card_nsmul_eq_zero'
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h0
    have hpos : 0 < Nat.card G := by
      rcases Nat.eq_zero_or_pos (Nat.card G) with h | h
      · rw [h] at hc; omega
      · exact h
    have hle := Nat.le_of_dvd hpos h0
    nlinarith
  · rintro m ⟨⟨u, r, c, s⟩, hr, h1⟩ ⟨⟨v, t, d, w⟩, ht, h2⟩ h
    simp only [Prod.mk.injEq] at h hr h1 ht h2
    obtain ⟨huv, hc, hs⟩ := h
    have hsq : r ^ 2 = t ^ 2 := by
      calc r ^ 2 = (r * c) ^ 2 + (r * s) ^ 2 := by linear_combination -r ^ 2 * h1
        _ = (t * d) ^ 2 + (t * w) ^ 2 := by rw [hc, hs]
        _ = t ^ 2 := by linear_combination t ^ 2 * h2
    have hrt : r = t := by nlinarith
    subst hrt
    have h3 := mul_left_cancel₀ hr.ne' hc
    have h4 := mul_left_cancel₀ hr.ne' hs
    subst huv h3 h4
    rfl
