import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1_H3_R2

/-!
# Proof of Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R1.H3.R2.H3

Heavy-vertex extraction from incidence counting: given `4 * |A| = ∑ p ∈ S, deg(p)` and
`∀ p ∈ S, deg(p) ≤ |S|` with `|S| ≤ n` and `δ * n^2 ≤ |A|`, the set `H` of vertices with
degree at least `2 * δ * n` satisfies `2 * δ * n ≤ |H|` and `2 * δ * n^2 ≤ ∑ p ∈ H, deg(p)`.
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1_H3_R2.H3 := by
  intro δ hδ n S A hSn hsum hcap hA
  let deg : ℝ² → ℕ := fun p => (A.filter (fun L => p ∈ L)).card
  let H := S.filter (fun p => 2 * δ * (n : ℝ) ≤ (deg p : ℝ))
  let L := S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ (deg p : ℝ))
  have hsplit :
      (∑ p ∈ H, (deg p : ℝ)) + ∑ p ∈ L, (deg p : ℝ) = 4 * (A.card : ℝ) := by
    have h := Finset.sum_filter_add_sum_filter_not S
      (fun p => 2 * δ * (n : ℝ) ≤ (deg p : ℝ)) deg
    have h' : ((∑ p ∈ H, deg p + ∑ p ∈ L, deg p : ℕ) : ℝ) =
        ((4 * A.card : ℕ) : ℝ) := by rw [h, hsum]
    push_cast at h'
    exact h'
  have hL : ∑ p ∈ L, (deg p : ℝ) ≤ 2 * δ * (n : ℝ) ^ 2 := by
    calc
      _ ≤ (L.card : ℝ) * (2 * δ * (n : ℝ)) := by
        calc
          _ ≤ ∑ _p ∈ L, 2 * δ * (n : ℝ) := Finset.sum_le_sum fun p hp => by
            have := (Finset.mem_filter.mp hp).2
            linarith
          _ = _ := by simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2 * δ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast le_trans (Finset.card_le_card (Finset.filter_subset _ S)) hSn)
          (by positivity)
      _ = _ := by ring
  have hH : 2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ H, (deg p : ℝ) := by linarith
  have hHu : ∑ p ∈ H, (deg p : ℝ) ≤ (H.card : ℝ) * (n : ℝ) := by
    calc
      _ ≤ ∑ _p ∈ H, (n : ℝ) := Finset.sum_le_sum fun p hp => by
        have hc : (deg p : ℝ) ≤ (S.card : ℝ) :=
          by exact_mod_cast hcap p (Finset.mem_filter.mp hp).1
        exact hc.trans (by exact_mod_cast hSn)
      _ = _ := by simp [nsmul_eq_mul]
  refine ⟨?_, hH⟩
  by_cases hn : n = 0
  · subst n
    simp
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply le_of_mul_le_mul_left ?_ hnpos
    nlinarith [hH, hHu]
