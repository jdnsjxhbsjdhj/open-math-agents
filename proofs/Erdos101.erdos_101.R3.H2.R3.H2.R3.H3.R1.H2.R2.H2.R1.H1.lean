import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Small-coefficient second-moment bound (`c ≤ 6`)

Take `K = 0` and `N = 5`. Whenever `T \ B` is nonempty, the anchor hypothesis forces `B` to be
nonempty, hence `r = (T \ B).card < T.card`. For each `v ∈ T \ B`, erasing `v` injects the good
triangles containing `v` into the 2-subsets of `(T \ B).erase v`, giving
`2 * d(v) ≤ (r - 1) * (r - 2) ≤ T.card ^ 2`, hence `4 * d(v) ^ 2 ≤ T.card ^ 4`. Summing over
`v ∈ T \ B` yields `4 * ∑ d(v) ^ 2 ≤ r * T.card ^ 4 < T.card ^ 5`, and `c ^ 2 ≤ 36 = 9 * 4`
completes the strict bound.
-/

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.H1 := by
  intro c _ _ hc6
  refine ⟨0, 5, ?_⟩
  intro T B hT _ _ hBT _ _ W hW _ Δ
  by_cases hemp : T \ B = ∅
  · rw [hemp, Finset.sum_empty, mul_zero]
    exact Nat.mul_pos (by decide) (pow_pos (by omega) 5)
  obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  obtain ⟨_, a, ha, _⟩ := hW p hp
  have hr : (T \ B).card < T.card := by
    have := Finset.card_pos.mpr (show B.Nonempty from ⟨a, ha⟩)
    rw [Finset.card_sdiff_of_subset hBT]
    omega
  have hdeg : ∀ v ∈ T \ B, 4 * (Δ.filter (fun s => v ∈ s)).card ^ 2 ≤ T.card ^ 4 := by
    intro v hv
    have hd : (Δ.filter (fun s => v ∈ s)).card ≤ (((T \ B).erase v).powersetCard 2).card := by
      refine Finset.card_le_card_of_injOn (fun s => s.erase v) ?_ ?_
      · intro s hs
        rw [Finset.mem_coe, Finset.mem_filter] at hs
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs.1).1
        exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v hsub,
          by rw [Finset.card_erase_of_mem hs.2, hcard]⟩
      · intro s hs t ht heq
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_filter] at hs ht
        rw [← Finset.insert_erase hs.2, ← Finset.insert_erase ht.2, heq]
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hv, Nat.choose_two_right] at hd
    have h2 : 2 * (Δ.filter (fun s => v ∈ s)).card ≤ T.card ^ 2 := by
      rw [sq]
      exact (Nat.mul_le_mul_left 2 hd).trans ((Nat.mul_div_le _ 2).trans
        (Nat.mul_le_mul (by omega) (by omega)))
    have h := Nat.pow_le_pow_left h2 2
    rw [mul_pow, ← pow_mul] at h
    exact h
  have hc : c ^ 2 ≤ 9 * 4 := Nat.pow_le_pow_left hc6 2
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) ?_
  rw [mul_assoc]
  refine Nat.mul_lt_mul_of_pos_left ?_ (by decide)
  rw [Finset.mul_sum]
  refine lt_of_le_of_lt (Finset.sum_le_sum hdeg) ?_
  rw [Finset.sum_const, smul_eq_mul, pow_succ' T.card 4]
  exact Nat.mul_lt_mul_of_pos_right hr (pow_pos (by omega) 4)
