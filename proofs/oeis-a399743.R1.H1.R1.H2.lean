import OMAReductions.R_oeis_a399743_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R1_H2

open Finset

-- Top-down decoding of a representation with digits in [-2, 2]: the greedy digit at the top index
-- is the true digit, since twice the lower part is smaller than the top weight (first conjunct,
-- from 5 * C(n, k) ≤ C(n, k + 1) below the cut).
private theorem decode_of_representation (n len : ℕ) (d : ℕ → ℤ) (h : len ≤ (n + 1) / 6 + 1)
    (hd : ∀ k < len, (d k).natAbs ≤ 2) :
    (6 * len ≤ n + 1 → |2 * ∑ k ∈ range len, d k * n.choose k| < n.choose len) ∧
    ∀ tail, (List.range len).foldr (fun k s =>
      let w : ℤ := n.choose k
      let q := (2 * s.1 + w) / (2 * w)
      (s.1 - q * w, q :: s.2)) (∑ k ∈ range len, d k * n.choose k, tail) =
        (0, (List.range len).map d ++ tail) := by
  induction len with
  | zero => simp
  | succ k ih =>
    have ⟨hb, ih⟩ := ih (by omega) fun i h => hd i (by omega)
    have ⟨lo, hi⟩ := abs_lt.1 (hb (by omega))
    have hq : (2 * (∑ i ∈ range k, d i * n.choose i + d k * n.choose k) + n.choose k) /
        (2 * n.choose k) = d k := by
      rw [Int.ediv_eq_iff_of_pos (by omega)]
      constructor <;> linarith
    refine ⟨fun _ => ?_, by simp [List.range_succ, sum_range_succ, hq, ih]⟩
    have := hd k (by omega)
    have : 5 * n.choose k ≤ n.choose (k + 1) := by
      nlinarith [Nat.choose_succ_right_eq n k, show 5 * (k + 1) ≤ n - k by omega]
    rw [sum_range_succ, abs_lt]
    rcases (by omega : d k = -2 ∨ d k = -1 ∨ d k = 0 ∨ d k = 1 ∨ d k = 2) with h | h | h | h | h <;>
      rw [h] <;> omega

-- The decoder for arbitrary weights c, by induction from the bottom index (the weights shift to
-- c (· + 1)): it emits n digits whose weighted sum is T minus the residual, and the residual
-- vanishes when the bottom weight is 1.
private theorem decode_conserves (c : ℕ → ℤ) (n : ℕ) (T : ℤ) :
    let s := (List.range n).foldr (fun k s =>
      let q := (2 * s.1 + c k) / (2 * c k)
      (s.1 - q * c k, q :: s.2)) (T, [])
    s.2.length = n ∧ (c 0 = 1 → n ≠ 0 → s.1 = 0) ∧
      ∑ k ∈ range n, s.2[k]?.getD 0 * c k = T - s.1 := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    have ⟨h1, _, h2⟩ := ih (c ·.succ)
    simp [List.range_succ_eq_map, List.foldr_map, sum_range_succ'] at h1 h2 ⊢
    refine ⟨h1, fun h => ?_, by linarith⟩
    rw [h]
    omega

end OMA.P_oeis_a399743_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1.H2 :=
  fun m => ⟨fun T => by
    have := OMA.P_oeis_a399743_R1_H1_R1_H2.decode_conserves
      ((2 * m).choose · |>.cast) ((2 * m + 1) / 6 + 1) T
    simp_all,
    fun d hd => by
      simpa using
        (OMA.P_oeis_a399743_R1_H1_R1_H2.decode_of_representation (2 * m) _ d le_rfl hd).2 []⟩
