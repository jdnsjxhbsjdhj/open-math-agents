import OMAStatements.S_mo_290311
import Mathlib

open OMA.S_mo_290311 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290311.main) := by
  intro h
  obtain ⟨C,hC⟩ := h 1 1 one_ne_zero
  simp at hC
  obtain ⟨p,hpN,hp⟩ := Nat.exists_infinite_primes (⌈(C+1)^2⌉₊ + 1)
  have : Fact p.Prime := ⟨hp⟩
  let χ := ZMod.stdAddChar (N := p)
  let S := fun b : ZMod p => ∑ r, χ (r + b * r⁻¹)
  have key (r : ZMod p) : ∑ b, ∑ s, χ (r + b * r⁻¹) * χ (-(s + b * s⁻¹)) = p := by
    rw [Finset.sum_comm]
    calc _ = ∑ s, χ (r - s) * ∑ b, χ (b * (r⁻¹ - s⁻¹)) := by
          simp only [Finset.mul_sum, ← AddChar.map_add_eq_mul]
          congr 1; ext s; congr 1; ext b; ring_nf
      _ = p := by simp [χ, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), mul_ite, sub_eq_zero]
  have moment : ∑ b, ‖S b‖ ^ 2 = p * (p : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    simp only [← Complex.mul_conj', S, map_sum, ← AddChar.map_neg_eq_conj, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp only [key]
    simp
  have bound (b : ZMod p) : ‖S b‖ ^ 2 < p := by
    by_cases hb : b = 0
    · have := AddChar.sum_mulShift 1 (ZMod.isPrimitive_stdAddChar p)
      simp at this
      simp [S, hb, χ, this, hp.pos]
    have hs : S b - kloosterman p 1 b = 1 := by
      simp [S, χ, kloosterman, ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← Finset.sum_sub_distrib, sub_ite]
    have h1 := norm_sub_norm_le (S b) (kloosterman p 1 b)
    rw [hs, norm_one] at h1
    have h2 : ‖kloosterman p 1 b‖ ≤ C := by nlinarith [hC p b hb, (Nat.cast_pos.2 hp.pos : (0:ℝ) < p)]
    nlinarith [norm_nonneg (S b), Nat.lt_of_ceil_lt hpN]
  have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b (_ : b ∈ Finset.univ) => bound b
  simp [moment] at this
