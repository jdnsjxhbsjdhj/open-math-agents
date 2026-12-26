import OMAReductions.R_oeis_a282463_R2_H2_R1
import Mathlib

open OMA.S_oeis_a282463 OMA.R_oeis_a282463_R2

private lemma rep_zero_left (k z w : ℕ) :
    P (4 * k ^ 2 + z ^ 2 + w ^ 2) 0 (2 * k) (min z w) (max z w) := by
  refine ⟨by omega, min_le_max, ⟨0, rfl⟩, ⟨2 * k, by ring⟩, ?_⟩
  rcases le_total z w with h | h
  · rw [min_eq_left h, max_eq_right h]; ring
  · rw [min_eq_right h, max_eq_left h]; ring

private lemma rep_sq_right_zero (m z w : ℕ) :
    P (16 * m ^ 4 + z ^ 2 + w ^ 2) (4 * m ^ 2) 0 (min z w) (max z w) := by
  refine ⟨by omega, min_le_max, ⟨2 * m, by ring⟩, ⟨4 * m ^ 2, by ring⟩, ?_⟩
  rcases le_total z w with h | h
  · rw [min_eq_left h, max_eq_right h]; ring
  · rw [min_eq_right h, max_eq_left h]; ring

theorem OMA.solution : OMA.R_oeis_a282463_R2_H2_R1.H1 := by
  intro n hfam
  rcases hfam with ⟨m, z, w, hm, rfl⟩ | ⟨k, l, w, hkl, rfl⟩
  · apply (Set.one_lt_ncard_iff (finite_reps _)).mpr
    have h2 : P (16 * m ^ 4 + z ^ 2 + w ^ 2) 0 (4 * m ^ 2) (min z w) (max z w) := by
      have := rep_zero_left (2 * m ^ 2) z w
      simpa [show 4 * (2 * m ^ 2) ^ 2 = 16 * m ^ 4 by ring,
        show 2 * (2 * m ^ 2) = 4 * m ^ 2 by ring] using this
    refine ⟨(4 * m ^ 2, 0, min z w, max z w), (0, 4 * m ^ 2, min z w, max z w),
      rep_sq_right_zero m z w, h2, ?_⟩
    intro heq
    simp only [Prod.mk.injEq] at heq
    nlinarith [heq.1]
  · apply (Set.one_lt_ncard_iff (finite_reps _)).mpr
    have h1 : P (4 * k ^ 2 + 4 * l ^ 2 + w ^ 2) 0 (2 * k) (min (2 * l) w) (max (2 * l) w) := by
      simpa [show (2 * l) ^ 2 = 4 * l ^ 2 by ring] using rep_zero_left k (2 * l) w
    have h2 : P (4 * k ^ 2 + 4 * l ^ 2 + w ^ 2) 0 (2 * l) (min (2 * k) w) (max (2 * k) w) := by
      have := rep_zero_left l (2 * k) w
      simpa [show 4 * l ^ 2 + (2 * k) ^ 2 + w ^ 2 = 4 * k ^ 2 + 4 * l ^ 2 + w ^ 2 by ring] using this
    refine ⟨(0, 2 * k, min (2 * l) w, max (2 * l) w), (0, 2 * l, min (2 * k) w, max (2 * k) w),
      h1, h2, ?_⟩
    intro heq
    simp only [Prod.mk.injEq] at heq
    omega
