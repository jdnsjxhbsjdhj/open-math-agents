import OMAReductions.R_Erdos359_erdos_359_parts_ii_R1_H2_R2
import Mathlib

/-!
# Coverage of the greedy sequence for Erdős problem 359

Each term represents itself. Every integer in the gap before the next term must already
be a sum of consecutive terms by the minimality in `IsGoodFor`.
-/

-- Step Erdos359.erdos_359.parts.ii.R1.H2.R2.H1: hypothesis H1 of reduction Erdos359.erdos_359.parts.ii.R1.H2.R2
-- Credit: @mattdax
-- H1 := ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ k m : ℕ, 1 ≤ m → m ≤ A k →     ∃ a d : ℕ, a ≤ k ∧ m = ∑ i ∈ Icc a (a + d), A i

namespace Erdos359GreedyCoverage

open Finset

/-- A missing integer inside a gap would contradict the least choice of its upper endpoint. -/
private theorem gap (A : ℕ → ℕ) (h : Erdos359.IsGoodFor A 1) (k m : ℕ)
    (hlo : A k < m) (hhi : m < A (k + 1)) :
    ∃ a d : ℕ, a ≤ k ∧ m = ∑ i ∈ Icc a (a + d), A i := by
  by_contra hmiss
  apply hhi.not_ge
  apply (h.2.2 k).2
  refine ⟨hlo, ?_⟩
  intro a b hsub hsum
  have hab : a ≤ b := by
    by_contra hrev
    rw [Icc_eq_empty_of_lt (lt_of_not_ge hrev), sum_empty] at hsum
    omega
  have hak : a ≤ k := mem_Iic.mp (hsub (mem_Icc.mpr ⟨le_rfl, hab⟩))
  exact hmiss ⟨a, b - a, hak, by rw [Nat.add_sub_of_le hab]; exact hsum⟩

private theorem cover (A : ℕ → ℕ) (h : Erdos359.IsGoodFor A 1) (k m : ℕ)
    (hpos : 1 ≤ m) (hle : m ≤ A k) :
    ∃ a d : ℕ, a ≤ k ∧ m = ∑ i ∈ Icc a (a + d), A i := by
  induction k with
  | zero =>
    exact ⟨0, 0, le_rfl, by simpa using le_antisymm hle (h.1.trans_le hpos)⟩
  | succ k ih =>
    rcases le_or_gt m (A k) with hprev | hlo
    · obtain ⟨a, d, ha, hs⟩ := ih hprev
      exact ⟨a, d, Nat.le_succ_of_le ha, hs⟩
    rcases hle.eq_or_lt with he | hhi
    · exact ⟨k + 1, 0, le_rfl, by simpa using he⟩
    obtain ⟨a, d, ha, hs⟩ := gap A h k m hlo hhi
    exact ⟨a, d, Nat.le_succ_of_le ha, hs⟩

end Erdos359GreedyCoverage

theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_ii_R1_H2_R2.H1 := by
  exact Erdos359GreedyCoverage.cover
