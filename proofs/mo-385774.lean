import OMAStatements.S_mo_385774
import Mathlib

open OMA.S_mo_385774

theorem OMA.solution : type_of% @OMA.S_mo_385774.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Cross-ratio invariance under real Mobius maps
    intro a b c d z1 z2 z3 z4 hdet hd1 hd2 hd3 hd4 h14 h23
    have hdiff : ∀ x y : ℝ, c * x + d ≠ 0 → c * y + d ≠ 0 →
        rMob a b c d x - rMob a b c d y =
          (a * d - b * c) * (x - y) / ((c * x + d) * (c * y + d)) := fun x y hx hy => by
      unfold rMob; rw [div_sub_div _ _ hx hy]; congr 1; ring
    unfold crossRatio
    rw [hdiff z1 z3 hd1 hd3, hdiff z2 z4 hd2 hd4, hdiff z1 z4 hd1 hd4, hdiff z2 z3 hd2 hd3]
    have h14' : z1 - z4 ≠ 0 := sub_ne_zero.mpr h14
    have h23' : z2 - z3 ≠ 0 := sub_ne_zero.mpr h23
    field_simp [hdet, hd1, hd2, hd3, hd4, h14', h23']
  · -- (2) Anharmonic symmetries
    intro z1 z2 z3 z4 h12 h13 h14 h23 h24 h34
    have h13' : z1 - z3 ≠ 0 := sub_ne_zero.mpr h13
    have h14' : z1 - z4 ≠ 0 := sub_ne_zero.mpr h14
    have h23' : z2 - z3 ≠ 0 := sub_ne_zero.mpr h23
    have h24' : z2 - z4 ≠ 0 := sub_ne_zero.mpr h24
    have h32' : z3 - z2 ≠ 0 := sub_ne_zero.mpr h23.symm
    refine ⟨?_, ?_⟩
    · unfold crossRatio; field_simp [h13', h14', h23', h24']
    · unfold crossRatio; field_simp [h14', h23', h32']; ring
  · -- (3) Cyclic order z1 < z2 < z3 < z4 => crossRatio > 1
    intro z1 z2 z3 z4 h12 h23 h34
    unfold crossRatio
    have hden_pos : 0 < (z1 - z4) * (z2 - z3) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    rw [one_lt_div hden_pos]
    have hsub : (z1 - z3) * (z2 - z4) - (z1 - z4) * (z2 - z3) = (z2 - z1) * (z4 - z3) := by ring
    nlinarith
  · -- (4) Explicit 3-point gauge fixing (z1, z2, z3) -> (0, 1, infty)
    intro z1 z2 z3 z4 h12 h23
    dsimp only
    have hdet : (z3 - z2) * (z3 * (z2 - z1)) - (-z1 * (z3 - z2)) * (-(z2 - z1)) =
        (z3 - z2) * (z3 - z1) * (z2 - z1) := by ring
    refine ⟨by rw [hdet]; positivity [sub_pos.mpr h23, sub_pos.mpr (h12.trans h23), sub_pos.mpr h12],
      ?_, ?_, by ring, fun h34 => ?_⟩
    · unfold rMob
      have hnum : (z3 - z2) * z1 + -z1 * (z3 - z2) = 0 := by ring
      rw [hnum, zero_div]
    · unfold rMob
      have hden_pos : 0 < -(z2 - z1) * z2 + z3 * (z2 - z1) := by
        have : -(z2 - z1) * z2 + z3 * (z2 - z1) = (z3 - z2) * (z2 - z1) := by ring
        rw [this]; exact mul_pos (sub_pos.mpr h23) (sub_pos.mpr h12)
      rw [div_eq_one_iff_eq hden_pos.ne']; ring
    · unfold rMob
      have hnum : 0 < (z3 - z2) * z4 + -z1 * (z3 - z2) := by
        have : (z3 - z2) * z4 + -z1 * (z3 - z2) = (z3 - z2) * (z4 - z1) := by ring
        rw [this]; exact mul_pos (sub_pos.mpr h23) (by linarith)
      have hden : -(z2 - z1) * z4 + z3 * (z2 - z1) < 0 := by
        have : -(z2 - z1) * z4 + z3 * (z2 - z1) = -(z4 - z3) * (z2 - z1) := by ring
        rw [this]; nlinarith
      exact div_neg_of_pos_of_neg hnum hden
  · -- (5) Bijection (1, infty) ~= R via log(t - 1)
    intro y
    refine ⟨1 + Real.exp y, ⟨by linarith [Real.exp_pos y], by simp⟩, ?_⟩
    rintro t ⟨ht, hlog⟩
    have := congr_arg Real.exp hlog
    rw [Real.exp_log (by linarith)] at this
    linarith
