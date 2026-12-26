import OMAStatements.S_mo_406433
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_406433

lemma sf (n : ℕ) (a b : Fin n → ℝ) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    specFlow n a b = ((Finset.univ.filter fun i : Fin n => 0 < a i ∧ b i < 0).card : ℤ)
      - ((Finset.univ.filter fun i : Fin n => a i < 0 ∧ 0 < b i).card : ℤ) := by
  unfold specFlow negCount
  simp only [Finset.card_filter, Nat.cast_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_or_gt_of_ne (ha i) with h | h <;> rcases lt_or_gt_of_ne (hb i) with h' | h' <;>
    simp [h, h', h.le, h'.le, not_lt.mpr h.le, not_lt.mpr h'.le]

lemma one (T : ℝ) (hT : 0 < T) (t : ℝ) (h : T ≤ t) : clampT T t = 1 := by
  unfold clampT
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma zero (T : ℝ) (hT : 0 < T) (t : ℝ) (h : t ≤ -T) : clampT T t = 0 := by
  unfold clampT
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_406433.main := by
  refine ⟨OMA_Helpers.sf, ?_, ?_, ?_⟩
  · intro n a b c
    unfold OMA.S_mo_406433.specFlow
    refine ⟨by ring, by ring, by ring⟩
  · intro T hT
    refine ⟨?_, OMA_Helpers.one T hT, OMA_Helpers.zero T hT, fun t =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).div_const (2 * T))
  · intro T α Ψ hT
    refine ⟨fun t h => ?_, fun t h => ?_⟩
    · rw [OMA_Helpers.one T hT t h]
      congr 1
      ring
    · rw [OMA_Helpers.zero T hT t h]
      congr 1
      ring
