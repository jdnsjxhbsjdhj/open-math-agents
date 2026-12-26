import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4_H2_R3

/-!
# Proof of Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R4.H2.R3.H3

Heavy-vertex extraction from incidence counting: given `4 * |A| = ∑ p ∈ S, deg(p)` and
`∀ p ∈ S, deg(p) ≤ |S|` with `|S| ≤ n` and `δ * n^2 ≤ |A|`, the set `H` of vertices with
degree at least `2 * δ * n` satisfies `2 * δ * n ≤ |H|` and `2 * δ * n^2 ≤ ∑ p ∈ H, deg(p)`.
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4_H2_R3.H3 := by
  intro δ hδ n S A hSn hsum hcap hA
  let deg : ℝ² → ℕ := fun p => (A.filter (fun L => p ∈ L)).card
  let H := S.filter (fun p => 2 * δ * (n : ℝ) ≤ (deg p : ℝ))
  let L := S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ (deg p : ℝ))
  have hsplit : (∑ p ∈ H, (deg p : ℝ)) + ∑ p ∈ L, (deg p : ℝ) = 4 * (A.card : ℝ) := by
    have h : ((∑ p ∈ H, deg p + ∑ p ∈ L, deg p : ℕ) : ℝ) = ((4 * A.card : ℕ) : ℝ) := by
      rw [Finset.sum_filter_add_sum_filter_not S (fun p => 2 * δ * (n : ℝ) ≤ (deg p : ℝ)) deg, hsum]
    push_cast at h
    exact h
  have hL : ∑ p ∈ L, (deg p : ℝ) ≤ 2 * δ * (n : ℝ) ^ 2 := by
    have h := calc
      ∑ p ∈ L, (deg p : ℝ) ≤ ∑ _p ∈ L, (2 * δ * (n : ℝ)) := Finset.sum_le_sum fun p hp => by
        have := (Finset.mem_filter.mp hp).2
        linarith
      _ = (L.card : ℝ) * (2 * δ * (n : ℝ)) := by simp [nsmul_eq_mul]
    have hn : (L.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card (Finset.filter_subset _ S)) hSn
    have := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2 * δ * (n : ℝ))
    have : (n : ℝ) * (2 * δ * (n : ℝ)) = 2 * δ * (n : ℝ) ^ 2 := by ring
    linarith
  have hH : 2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ H, (deg p : ℝ) := by linarith
  have hHub : ∑ p ∈ H, (deg p : ℝ) ≤ (H.card : ℝ) * (n : ℝ) := by
    have hn : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
    calc
      ∑ p ∈ H, (deg p : ℝ) ≤ ∑ _p ∈ H, (n : ℝ) := Finset.sum_le_sum fun p hp => by
        have hc : (deg p : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast hcap p (Finset.mem_filter.mp hp).1
        exact le_trans hc hn
      _ = (H.card : ℝ) * (n : ℝ) := by simp [nsmul_eq_mul]
  refine ⟨?_, hH⟩
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hm : (n : ℝ) * (2 * δ * (n : ℝ)) ≤ (n : ℝ) * (H.card : ℝ) := by
      have h₁ : (n : ℝ) * (2 * δ * (n : ℝ)) = 2 * δ * (n : ℝ) ^ 2 := by ring
      have h₂ : (n : ℝ) * (H.card : ℝ) = (H.card : ℝ) * (n : ℝ) := by ring
      linarith
    exact le_of_mul_le_mul_left hm hn
