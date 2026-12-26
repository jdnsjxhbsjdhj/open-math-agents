import OMAReductions.R_oeis_a399743_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R2_H3

open Finset

private theorem pascal_half (N M : ℕ) (a u : ℕ → ℤ) (h : ∀ k < M, a k + a (k + 1) = u k) :
    ∑ k ∈ range (M + 1), u k * (N.choose k : ℤ) =
      ∑ k ∈ range (M + 1), a k * ((N + 1).choose k : ℤ) + (u M - a M) * N.choose M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih fun k hk => h k (by omega), sum_range_succ _ (M + 1),
      Nat.choose_succ_succ', ← h M (by omega)]
    push_cast
    ring

theorem prove_h3 : OMA.R_oeis_a399743_R1_H1_R2.H3 := by
  intro m hm u c hum z
  have hadj : ∀ k < m, z k + (if k + 1 = m then 2 * z m else z (k + 1)) = u k := by
    intro k hk
    split_ifs with h
    · simp [z, ← h]
    have e : ∀ j ∈ Ico (k + 1) m, (-1 : ℤ) ^ (j - k) * u j = -((-1) ^ (j - (k + 1)) * u j) :=
      fun j hj => by rw [show j - k = j - (k + 1) + 1 by simp at hj; omega, pow_succ]; ring
    simp only [z, if_pos hk, if_pos (show k + 1 < m by omega)]
    rw [sum_eq_sum_Ico_succ_bot hk, sum_congr rfl e, sum_neg_distrib, Nat.sub_self,
      show m - k = m - (k + 1) + 1 by omega, pow_succ]
    ring
  refine ⟨by simp [z], hadj, ?_⟩
  obtain _ | n := m
  · omega
  rw [Nat.add_sub_cancel, ← Fib743.adjacent_exchange n u hum,
    pascal_half (2 * n + 1) n z u (fun k hk => by simpa [hk.ne] using hadj k (by omega)),
    sum_range_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.choose_succ_succ',
    Nat.choose_symm_half, ← hadj n (by omega), if_pos rfl]
  push_cast
  ring

end OMA.P_oeis_a399743_R1_H1_R2_H3

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R2.H3 :=
  OMA.P_oeis_a399743_R1_H1_R2_H3.prove_h3
