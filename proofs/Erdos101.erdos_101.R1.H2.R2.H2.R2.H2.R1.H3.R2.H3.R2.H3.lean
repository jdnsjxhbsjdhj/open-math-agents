import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2_H3_R2

/-!
# Proof of Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R2.H3.R2.H3

Heavy-vertex extraction from incidence counting: given `4 * |A| = ∑ p ∈ S, deg(p)` and
`∀ p ∈ S, deg(p) ≤ |S|` with `|S| ≤ n` and `δ * n^2 ≤ |A|`, the set `H` of vertices with
degree at least `2 * δ * n` satisfies `2 * δ * n ≤ |H|` and `2 * δ * n^2 ≤ ∑ p ∈ H, deg(p)`.
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2_H3_R2.H3 := by
  intro δ hδ n S A hSn hsum hcap hA
  let deg : ℝ² → ℕ := fun p => (A.filter (fun L => p ∈ L)).card
  let H := S.filter (fun p => 2 * δ * (n : ℝ) ≤ (deg p : ℝ))
  let L := S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ (deg p : ℝ))
  have hs : ∑ p ∈ H, deg p + ∑ p ∈ L, deg p = ∑ p ∈ S, deg p :=
    Finset.sum_filter_add_sum_filter_not S (fun p => 2 * δ * (n : ℝ) ≤ (deg p : ℝ)) deg
  have hsum' : (∑ p ∈ H, (deg p : ℝ)) + ∑ p ∈ L, (deg p : ℝ) = 4 * (A.card : ℝ) := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) (hs.trans hsum)
    push_cast at h
    exact h
  have hL : ∑ p ∈ L, (deg p : ℝ) ≤ 2 * δ * (n : ℝ) ^ 2 := by
    calc
      ∑ p ∈ L, (deg p : ℝ) ≤ ∑ _p ∈ L, 2 * δ * (n : ℝ) :=
        Finset.sum_le_sum fun p hp => by
          have := (Finset.mem_filter.mp hp).2
          linarith
      _ = (L.card : ℝ) * (2 * δ * (n : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2 * δ * (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Nat.cast_le.mpr (le_trans (Finset.card_le_card (Finset.filter_subset _ S)) hSn)
      _ = 2 * δ * (n : ℝ) ^ 2 := by ring
  have hH : 2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ H, (deg p : ℝ) := by linarith
  have hHu : ∑ p ∈ H, (deg p : ℝ) ≤ (H.card : ℝ) * (n : ℝ) := by
    calc
      ∑ p ∈ H, (deg p : ℝ) ≤ ∑ _p ∈ H, (n : ℝ) :=
        Finset.sum_le_sum fun p hp => by
          exact le_trans (Nat.cast_le.mpr (hcap p (Finset.mem_filter.mp hp).1))
            (Nat.cast_le.mpr hSn)
      _ = (H.card : ℝ) * (n : ℝ) := by simp [nsmul_eq_mul]
  refine ⟨?_, hH⟩
  by_cases hn0 : n = 0
  · subst n
    simp
  · have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    apply le_of_mul_le_mul_left ?_ hn
    nlinarith [hH, hHu]
