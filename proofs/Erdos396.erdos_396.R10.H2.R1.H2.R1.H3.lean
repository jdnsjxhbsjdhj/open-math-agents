import OMAReductions.R_Erdos396_erdos_396_R10_H2_R1_H2_R1

open Finset

private lemma squareTail (N B : ℕ) (hB : 0 < B) (m : ℕ) :
    (∑ i ∈ range m, N / (B + i + 1) ^ 2) + N / (B + m) ≤ N / B := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.add_assoc, ← Nat.add_assoc B m 1]
    refine le_trans (Nat.add_le_add_left ?_ _) ih
    have ha : 0 < B + m := by omega
    generalize B + m = a at ha ⊢
    rw [pow_two, ← Nat.div_div_eq_div_mul]
    apply (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr
    have h := Nat.div_mul_le_self (N / (a + 1)) (a + 1)
    have g := Nat.div_mul_le_self N (a + 1)
    rw [Nat.mul_add, Nat.mul_one] at h g
    rw [Nat.add_mul]
    exact (Nat.add_le_add_right (show N / (a + 1) / (a + 1) * a ≤ N / (a + 1) from (Nat.le_add_right _ _).trans h) _).trans (by rw [Nat.add_comm]; exact g)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R1_H2_R1.H3 := by
  intro k D hD
  let B := 2 * k + D * (k + 1)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, by unfold B; omega, ?_⟩
  intro N
  let block := fun (j i : ℕ) =>
    (range (N / (B + i + 1) ^ 2)).image (fun q => (B + i + 1) ^ 2 * (q + 1) + j)
  let bad := fun j => (range N).biUnion (block j)
  refine ⟨(range (k + 1)).biUnion bad, ?_, ?_⟩
  · have bound : ∀ j, (bad j).card ≤ N / B := by
      intro j
      apply card_biUnion_le.trans
      apply le_trans _ ((Nat.le_add_right _ _).trans (squareTail N B hB N))
      exact sum_le_sum fun i _ => card_image_le.trans (card_range _).le
    have hc := card_biUnion_le_card_mul (range (k + 1)) bad (N / B) (fun j _ => bound j)
    rw [card_range] at hc
    apply (Nat.mul_le_mul_left D hc).trans
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (show D * (k + 1) ≤ B by unfold B; omega)).trans
      (Nat.mul_div_le N B)
  · intro n hn hkn hout p hp j hj hd
    apply hout
    have hn' := mem_range.mp hn
    have hpos : 0 < n - j := by omega
    have hs := Nat.le_of_dvd hpos hd
    have hpn : p ≤ p ^ 2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p) (by decide : 1 ≤ 2)
    refine mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), ?_⟩
    unfold bad
    refine mem_biUnion.mpr ⟨p - B - 1, mem_range.mpr (by omega), ?_⟩
    unfold block
    rw [show B + (p - B - 1) + 1 = p by omega]
    obtain ⟨q, hq⟩ := hd
    cases q with
    | zero => simp at hq; omega
    | succ q =>
      refine mem_image.mpr ⟨q, mem_range.mpr ?_, by omega⟩
      change q + 1 ≤ N / p ^ 2
      apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < p) 2)).mpr
      rw [Nat.mul_comm, ← hq]
      omega
