import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R2_H1_R1
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R4.H2.R2.H1.R1.H2: double count pairs (a, p) with a in W p: some anchor a lies in at least 4|Z|/|B| of the four-point sets; square this and combine with the two size bounds
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R2_H1_R1.H2 := by
  classical
  intro c C N hN B Z W hB hZ hW
  have hZpos : 0 < Z.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hZ
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hZpos
  have hBne : B.Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_le_card (hW p hp).1
    rw [(hW p hp).2] at this
    omega
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image B
    (fun b => (Z.filter fun p => b ∈ W p).card) hBne
  have hsum : (∑ b ∈ B, (Z.filter fun p => b ∈ W p).card)
      = ∑ p ∈ Z, (B.filter fun b => b ∈ W p).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hfil : ∀ p ∈ Z, (B.filter fun b => b ∈ W p).card = 4 := by
    intro p hp
    have he : (B.filter fun b => b ∈ W p) = W p := by
      ext x
      exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨(hW p hp).1 h, h⟩⟩
    rw [he, (hW p hp).2]
  have h4 := Finset.sum_le_card_nsmul B
    (fun b => (Z.filter fun p => b ∈ W p).card)
    (Z.filter fun p => a ∈ W p).card hm
  rw [hsum, Finset.sum_congr rfl hfil, Finset.sum_const, smul_eq_mul,
    smul_eq_mul, Nat.mul_comm Z.card] at h4
  refine ⟨a, ha, Z.filter fun p => a ∈ W p, Finset.filter_subset _ _, ?_,
    fun y hy => (Finset.mem_filter.mp hy).2⟩
  generalize (Z.filter fun p => a ∈ W p).card = y at h4 ⊢
  generalize Z.card = z at h4 hZ
  generalize B.card = b at h4 hB
  have e : z ^ 2 ≤ C * N * y ^ 2 := by
    calc
      _ ≤ (b * y) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ _ := by
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul_right _ hB
  apply Nat.le_of_mul_le_mul_left _ hN
  calc
    N * N = N ^ 2 := by ring
    _ ≤ (c ^ 2 * z) ^ 2 := Nat.pow_le_pow_left hZ 2
    _ = c ^ 4 * z ^ 2 := by ring
    _ ≤ c ^ 4 * (C * N * y ^ 2) := Nat.mul_le_mul_left _ e
    _ = N * (c ^ 4 * C * y ^ 2) := by ring
