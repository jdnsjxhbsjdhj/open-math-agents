import OMAStatements.S_mo_436580
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_436580

lemma zp (x : ℝ) (g : ℕ) : x ^ ((2:ℤ) - 2 * (g:ℤ)) = (x ^ 2) ^ ((1:ℤ) - g) := by
  rw [show (2:ℤ) - 2 * (g:ℤ) = 2 * (1 - g) by ring, zpow_mul]
  norm_cast

lemma ver (l g : ℕ) : verlindeSL2 l g = (2 * ((l + 2 : ℕ) : ℝ)) ^ ((g : ℤ) - 1) *
    ∑ j ∈ Finset.Icc 1 (l + 1),
      ((2 * Real.sin (Real.pi * (j : ℝ) / ((l + 2 : ℕ) : ℝ))) ^ 2) ^ ((1 : ℤ) - g) := by
  simp only [verlindeSL2, zp]
  rfl

lemma refl (x y : ℝ) (h : x = Real.pi - y) : Real.sin x = Real.sin y := by
  rw [h, Real.sin_pi_sub]

lemma lev1 (g : ℕ) : verlindeSL2 1 g = (6:ℝ) ^ ((g:ℤ) - 1) * (2 * 3 ^ ((1:ℤ) - g)) := by
  have h3 : (√3:ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (2 * Real.sin (Real.pi * ((1:ℕ):ℝ) / ((1 + 2 : ℕ):ℝ))) ^ 2 = 3 := by
    rw [show Real.pi * ((1:ℕ):ℝ) / ((1 + 2 : ℕ):ℝ) = Real.pi / 3 by push_cast; ring,
      Real.sin_pi_div_three]
    linarith
  have h2 : (2 * Real.sin (Real.pi * ((2:ℕ):ℝ) / ((1 + 2 : ℕ):ℝ))) ^ 2 = 3 := by
    rw [refl _ (Real.pi / 3) (by push_cast; ring), Real.sin_pi_div_three]
    linarith
  rw [ver, show Finset.Icc 1 (1 + 1) = {1, 2} by decide, Finset.sum_pair (by decide), h1, h2]
  norm_num
  left
  ring

lemma lev2 (g : ℕ) : verlindeSL2 2 g =
    (8:ℝ) ^ ((g:ℤ) - 1) * (2 * 2 ^ ((1:ℤ) - g) + 4 ^ ((1:ℤ) - g)) := by
  have h3 : (√2:ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (2 * Real.sin (Real.pi * ((1:ℕ):ℝ) / ((2 + 2 : ℕ):ℝ))) ^ 2 = 2 := by
    rw [show Real.pi * ((1:ℕ):ℝ) / ((2 + 2 : ℕ):ℝ) = Real.pi / 4 by push_cast; ring,
      Real.sin_pi_div_four]
    linarith
  have h2 : (2 * Real.sin (Real.pi * ((2:ℕ):ℝ) / ((2 + 2 : ℕ):ℝ))) ^ 2 = 4 := by
    rw [show Real.pi * ((2:ℕ):ℝ) / ((2 + 2 : ℕ):ℝ) = Real.pi / 2 by push_cast; ring,
      Real.sin_pi_div_two]
    norm_num
  have h4 : (2 * Real.sin (Real.pi * ((3:ℕ):ℝ) / ((2 + 2 : ℕ):ℝ))) ^ 2 = 2 := by
    rw [refl _ (Real.pi / 4) (by push_cast; ring), Real.sin_pi_div_four]
    linarith
  rw [ver, show Finset.Icc 1 (2 + 1) = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), h1, h2, h4]
  norm_num
  left
  ring

lemma lev3 (g : ℕ) : verlindeSL2 3 g = (10:ℝ) ^ ((g:ℤ) - 1) *
    (2 * ((5 - √5) / 2) ^ ((1:ℤ) - g) + 2 * ((5 + √5) / 2) ^ ((1:ℤ) - g)) := by
  have h5 : (√5:ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : Real.sin (Real.pi / 5) ^ 2 = (5 - √5) / 8 := by
    rw [Real.sin_sq, Real.cos_pi_div_five]
    linarith
  have ht : Real.sin (2 * (Real.pi / 5)) ^ 2 = (5 + √5) / 8 := by
    rw [Real.sin_two_mul, mul_pow, mul_pow, hs, Real.cos_pi_div_five]
    ring_nf
    rw [show √5 ^ 3 = √5 ^ 2 * √5 by ring, h5]
    ring
  have h1 : (2 * Real.sin (Real.pi * ((1:ℕ):ℝ) / ((3 + 2 : ℕ):ℝ))) ^ 2 = (5 - √5) / 2 := by
    rw [show Real.pi * ((1:ℕ):ℝ) / ((3 + 2 : ℕ):ℝ) = Real.pi / 5 by push_cast; ring, mul_pow, hs]
    ring
  have h2 : (2 * Real.sin (Real.pi * ((2:ℕ):ℝ) / ((3 + 2 : ℕ):ℝ))) ^ 2 = (5 + √5) / 2 := by
    rw [show Real.pi * ((2:ℕ):ℝ) / ((3 + 2 : ℕ):ℝ) = 2 * (Real.pi / 5) by push_cast; ring,
      mul_pow, ht]
    ring
  have h3 : (2 * Real.sin (Real.pi * ((3:ℕ):ℝ) / ((3 + 2 : ℕ):ℝ))) ^ 2 = (5 + √5) / 2 := by
    rw [refl _ (2 * (Real.pi / 5)) (by push_cast; ring), mul_pow, ht]
    ring
  have h4 : (2 * Real.sin (Real.pi * ((4:ℕ):ℝ) / ((3 + 2 : ℕ):ℝ))) ^ 2 = (5 - √5) / 2 := by
    rw [refl _ (Real.pi / 5) (by push_cast; ring), mul_pow, hs]
    ring
  rw [ver, show Finset.Icc 1 (3 + 1) = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), h1, h2, h3, h4]
  norm_num
  left
  ring

end OMA_Helpers

open OMA.S_mo_436580 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_436580.main := by
  intro l g a b c
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [lev1]
    cases g with
    | zero => norm_num
    | succ n =>
      rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring,
        show (1:ℤ) - ((n + 1 : ℕ) : ℤ) = -n by push_cast; ring, zpow_neg, zpow_natCast,
        zpow_natCast, show (6:ℝ) = 2 * 3 by norm_num, mul_pow]
      field_simp
      ring
  · intro hg
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hg
    rw [lev2, show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring,
      show (1:ℤ) - ((n + 1 : ℕ) : ℤ) = -n by push_cast; ring, zpow_neg, zpow_neg, zpow_natCast,
      zpow_natCast, zpow_natCast, show (8:ℝ) = 2 * 2 * 2 by norm_num,
      show (4:ℝ) = 2 * 2 by norm_num, mul_pow, mul_pow, Nat.add_sub_cancel]
    field_simp
    ring
  · rw [lev2]; norm_num
  · rw [ver]; simp
  · rw [ver]; norm_num
  · rw [lev3]
    norm_num
    ring
  · have h5 : (√5:ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h0 : (0:ℝ) ≤ √5 := Real.sqrt_nonneg 5
    have h6 : (5 - √5 : ℝ) ≠ 0 := by intro h; nlinarith
    have h7 : (5 + √5 : ℝ) ≠ 0 := by positivity
    rw [lev3, show ((2:ℕ):ℤ) - 1 = 1 by norm_num, show (1:ℤ) - ((2:ℕ):ℤ) = -1 by norm_num,
      zpow_neg_one, zpow_neg_one, zpow_one]
    field_simp
    nlinarith
  · unfold fusionSL2; congr 1; apply propext; omega
  · unfold fusionSL2; congr 1; apply propext; omega
  · unfold fusionSL2; split_ifs <;> omega
  · intro ha hc
    unfold fusionSL2; split_ifs <;> omega
