import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

open scoped BigOperators

private lemma abel_sum_eq (f : ℕ → ℝ) (Y : ℕ) (hY : 1 ≤ Y) :
    (∑ k ∈ Finset.Icc 1 Y, f k) =
      (Y : ℝ) * (∑ k ∈ Finset.Icc 1 Y, f k / (k : ℝ)) -
        ∑ j ∈ Finset.Icc 1 (Y - 1), ∑ k ∈ Finset.Icc 1 j, f k / (k : ℝ) := by
  induction Y, hY using Nat.le_induction with
  | base =>
    have h1 : Finset.Icc 1 1 = {1} := by decide
    have h0 : Finset.Icc 1 (1 - 1) = ∅ := by decide
    rw [h1, h0]
    simp
  | succ n hn ih =>
    have hIcc1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsub : n + 1 - 1 = n := by omega
    have hIcc2 : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn_not_mem1 : n + 1 ∉ Finset.Icc 1 n := by simp
    have hn_not_mem2 : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
    have hsum_j : ∑ j ∈ Finset.Icc 1 (n + 1 - 1), ∑ k ∈ Finset.Icc 1 j, f k / (k : ℝ) =
        (∑ k ∈ Finset.Icc 1 n, f k / (k : ℝ)) +
          ∑ j ∈ Finset.Icc 1 (n - 1), ∑ k ∈ Finset.Icc 1 j, f k / (k : ℝ) := by
      conv_lhs => rw [hsub, hIcc2, Finset.sum_insert hn_not_mem2]
    rw [hIcc1, Finset.sum_insert hn_not_mem1, Finset.sum_insert hn_not_mem1, ih, hsum_j]
    push_cast
    field_simp [hn1_ne]
    ring

end OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro Y hY
  exact OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2.abel_sum_eq
    (fun k => ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k)) Y hY
