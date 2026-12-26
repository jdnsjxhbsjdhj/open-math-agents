import OMAReductions.R_oeis_a291191_R2_H2_R1
import Mathlib

open OMA.S_oeis_a291191

private lemma a_eq_one {n x0 y0 z0 w0 : ℕ}
    (hmem : x0 < 2 * n + 2 ∧ y0 < 2 * n + 2 ∧ z0 < 2 * n + 2 ∧ w0 < 2 * n + 2 ∧
      x0 ^ 2 + y0 ^ 2 + z0 ^ 2 + w0 ^ 2 = 2 * n + 1 ∧ x0 ≤ y0 ∧ z0 ≤ w0 ∧ x0 + y0 < z0 + w0 ∧
      (2 ^ (x0 + y0) + 2 ^ (z0 + w0) + 1).Prime)
    (huniq : ∀ x y z w : ℕ,
      x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 2 * n + 1 → x ≤ y → z ≤ w → x + y < z + w →
      (2 ^ (x + y) + 2 ^ (z + w) + 1).Prime → x = x0 ∧ y = y0 ∧ z = z0 ∧ w = w0) :
    a n = 1 := by
  unfold a
  suffices hset :
      ((Finset.range (2 * n + 2) ×ˢ Finset.range (2 * n + 2) ×ˢ Finset.range (2 * n + 2) ×ˢ
          Finset.range (2 * n + 2)).filter fun q =>
        q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = 2 * n + 1 ∧ q.1 ≤ q.2.1 ∧
          q.2.2.1 ≤ q.2.2.2 ∧ q.1 + q.2.1 < q.2.2.1 + q.2.2.2 ∧
          (2 ^ (q.1 + q.2.1) + 2 ^ (q.2.2.1 + q.2.2.2) + 1).Prime) = {(x0, y0, z0, w0)} by
    rw [hset, Finset.card_singleton]
  ext ⟨x, y, z, w⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, hsq, hxy, hzw, hlt, hp⟩
    exact huniq x y z w hsq hxy hzw hlt hp
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1⟩, hmem.2.2.2.2⟩

private lemma a1 : a 1 = 1 := by
  refine a_eq_one (x0 := 0) (y0 := 1) (z0 := 1) (w0 := 1) (by norm_num) ?_
  intro x y z w hsq hxy hzw hlt _
  have hw : w ≤ 1 := by nlinarith
  have hy : y ≤ 1 := by nlinarith
  interval_cases w <;> interval_cases z <;> interval_cases y <;> interval_cases x <;> omega

private lemma a2 : a 2 = 1 := by
  refine a_eq_one (x0 := 0) (y0 := 1) (z0 := 0) (w0 := 2) (by norm_num) ?_
  intro x y z w hsq hxy hzw hlt hp
  have hw : w ≤ 2 := by nlinarith
  have hy : y ≤ 2 := by nlinarith
  interval_cases w <;> interval_cases z <;> interval_cases y <;> interval_cases x <;>
    first | omega | (exfalso; revert hp; norm_num)

private lemma a3 : a 3 = 1 := by
  refine a_eq_one (x0 := 1) (y0 := 1) (z0 := 1) (w0 := 2) (by norm_num) ?_
  intro x y z w hsq hxy hzw hlt _
  have hw : w ≤ 2 := by nlinarith
  have hy : y ≤ 2 := by nlinarith
  interval_cases w <;> interval_cases z <;> interval_cases y <;> interval_cases x <;> omega

theorem OMA.solution : OMA.R_oeis_a291191_R2_H2_R1.H1 := by
  refine ⟨fun n hlo hhi => ?_, fun n hlo hhi => ?_⟩
  · interval_cases n <;> simp [a1, a2, a3]
  · interval_cases n <;> simp [a1, a2, a3]
