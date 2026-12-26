import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2

/-!
# Proof of Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R1.H3.R1.H3.R2.H3

Heavy-vertex extraction from incidence counting: given `4 * |A| = ∑ p ∈ S, deg(p)` and
`∀ p ∈ S, deg(p) ≤ |S|` with `|S| ≤ n` and `δ * n^2 ≤ |A|`, the set `H` of vertices with
degree at least `2 * δ * n` satisfies `2 * δ * n ≤ |H|` and `2 * δ * n^2 ≤ ∑ p ∈ H, deg(p)`.
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2.H3 := by
  intro δ hδ n S A hSn hsum hcap hA
  let deg : ℝ² → ℕ := fun p => (A.filter (fun L => p ∈ L)).card
  let H := S.filter (fun p => 2 * δ * (n : ℝ) ≤ (deg p : ℝ))
  let L := S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ (deg p : ℝ))
  have hsplit_nat : ∑ p ∈ H, deg p + ∑ p ∈ L, deg p = ∑ p ∈ S, deg p :=
    Finset.sum_filter_add_sum_filter_not S (fun p => 2 * δ * (n : ℝ) ≤ (deg p : ℝ)) deg
  have hsplit : (∑ p ∈ H, (deg p : ℝ)) + ∑ p ∈ L, (deg p : ℝ) = 4 * (A.card : ℝ) := by
    have h : ((∑ p ∈ H, deg p + ∑ p ∈ L, deg p : ℕ) : ℝ) = ((4 * A.card : ℕ) : ℝ) := by
      rw [hsplit_nat, hsum]
    push_cast at h
    exact h
  have hL : ∑ p ∈ L, (deg p : ℝ) ≤ 2 * δ * (n : ℝ) ^ 2 := by
    have hc : (L.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card (Finset.filter_subset _ S)) hSn
    have ht : 0 ≤ 2 * δ * (n : ℝ) := by positivity
    calc
      (∑ p ∈ L, (deg p : ℝ)) ≤ ∑ _p ∈ L, 2 * δ * (n : ℝ) :=
        Finset.sum_le_sum fun p hp => le_of_not_ge (Finset.mem_filter.mp hp).2
      _ = (L.card : ℝ) * (2 * δ * (n : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ 2 * δ * (n : ℝ) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hc ht]
  have hH : 2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ H, (deg p : ℝ) := by linarith
  have hHub : ∑ p ∈ H, (deg p : ℝ) ≤ (H.card : ℝ) * (n : ℝ) := by
    have hn : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
    calc
      (∑ p ∈ H, (deg p : ℝ)) ≤ ∑ _p ∈ H, (n : ℝ) :=
        Finset.sum_le_sum fun p hp => by
          exact le_trans (by exact_mod_cast hcap p (Finset.mem_filter.mp hp).1) hn
      _ = (H.card : ℝ) * (n : ℝ) := by simp [nsmul_eq_mul]
  constructor
  · by_cases hn : n = 0
    · subst n
      simp [H, deg]
    · have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      nlinarith [hH, hHub]
  · exact hH
