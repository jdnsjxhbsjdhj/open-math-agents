import OMAReductions.R_Erdos141_erdos_141_R1_H2_R2_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos141_erdos_141_R1_H2_R2_H1_R1.H1 := by
  intro X S hS
  let pairs := Icc 1 (Nat.sqrt X) ×ˢ Icc 1 (Nat.log 2 X)
  have cover : S ⊆ pairs.image (fun z => z.1 ^ z.2) := by
    intro n hn
    obtain ⟨hle, hpow, hnp⟩ := hS n hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    have hk2 : 2 ≤ k := by
      have hne : k ≠ 1 := by
        intro he
        exact hnp (by simpa [he] using hp)
      omega
    have hb : p ≤ Nat.sqrt X := by
      apply Nat.le_sqrt.mpr
      rw [← pow_two]
      exact (Nat.pow_le_pow_right hp.pos hk2).trans hle
    have he : k ≤ Nat.log 2 X :=
      Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le k).trans hle)
    exact mem_image.mpr ⟨(p, k), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp.pos, hb⟩, mem_Icc.mpr ⟨hk, he⟩⟩, rfl⟩
  exact (card_le_card cover).trans (card_image_le.trans (by simp [pairs]))
