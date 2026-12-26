import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R2

/-!
# Proof of Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R3.H2.R2.H3

Heavy-vertex extraction from incidence counting: given `4 * |A| = ∑ p ∈ S, deg(p)` and
`∀ p ∈ S, deg(p) ≤ |S|` with `|S| ≤ n` and `δ * n^2 ≤ |A|`, the set `H` of vertices with
degree at least `2 * δ * n` satisfies `2 * δ * n ≤ |H|` and `2 * δ * n^2 ≤ ∑ p ∈ H, deg(p)`.
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R2.H3 := by
  intro δ hδ n S A hSn hsum hcap hA
  let deg : ℝ² → ℕ := fun p => (A.filter (fun L => p ∈ L)).card
  let H := S.filter (fun p => 2 * δ * (n : ℝ) ≤ (deg p : ℝ))
  let L := S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ (deg p : ℝ))
  have hs : (∑ p ∈ H, deg p) + ∑ p ∈ L, deg p = ∑ p ∈ S, deg p := by
    simpa [H, L] using
      (Finset.sum_filter_add_sum_filter_not S
        (fun p => 2 * δ * (n : ℝ) ≤ (deg p : ℝ)) deg)
  have hsum' : (∑ p ∈ H, (deg p : ℝ)) + ∑ p ∈ L, (deg p : ℝ) = 4 * (A.card : ℝ) := by
    exact_mod_cast hs.trans hsum
  have hL : ∑ p ∈ L, (deg p : ℝ) ≤ 2 * δ * (n : ℝ) ^ 2 := by
    have h1 : ∑ p ∈ L, (deg p : ℝ) ≤ (L.card : ℝ) * (2 * δ * (n : ℝ)) :=
      calc
        _ ≤ ∑ _p ∈ L, (2 * δ * (n : ℝ)) :=
          Finset.sum_le_sum fun p hp => by
            exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hp).2)
        _ = (L.card : ℝ) * (2 * δ * (n : ℝ)) := by simp [nsmul_eq_mul]
    have h2 : (L.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card (Finset.filter_subset _ S)) hSn
    have h3 : 0 ≤ 2 * δ * (n : ℝ) := by positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    have h5 : (n : ℝ) * (2 * δ * (n : ℝ)) = 2 * δ * (n : ℝ) ^ 2 := by ring
    linarith
  have hH : 2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ H, (deg p : ℝ) := by
    linarith [hsum', hL, hA]
  have hupper : ∑ p ∈ H, (deg p : ℝ) ≤ (H.card : ℝ) * (n : ℝ) := by
    have hSn' : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
    calc
      _ ≤ ∑ _p ∈ H, (n : ℝ) :=
        Finset.sum_le_sum fun p hp => by
          have hc : (deg p : ℝ) ≤ (S.card : ℝ) := by
            exact_mod_cast hcap p (Finset.mem_filter.mp hp).1
          exact le_trans hc hSn'
      _ = (H.card : ℝ) * (n : ℝ) := by simp [nsmul_eq_mul]
  refine ⟨?_, hH⟩
  by_cases hn : n = 0
  · subst n
    simp
  · have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hm : (n : ℝ) * (2 * δ * (n : ℝ)) ≤ (n : ℝ) * (H.card : ℝ) := by
      have h1 : (n : ℝ) * (2 * δ * (n : ℝ)) = 2 * δ * (n : ℝ) ^ 2 := by ring
      have h2 : (n : ℝ) * (H.card : ℝ) = (H.card : ℝ) * (n : ℝ) := by ring
      linarith [hH, hupper]
    exact le_of_mul_le_mul_left hm hn'
