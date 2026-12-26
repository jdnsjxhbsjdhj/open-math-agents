import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1_H1_R1.H2 := by
  intro k N hk A hfree
  refine le_trans (Finset.card_le_card (t := A.image (fun a => (a, 0))) ?_) Finset.card_image_le
  intro p hp
  obtain ⟨a, d⟩ := p
  rw [Finset.mem_filter] at hp
  obtain ⟨_, hall⟩ := hp
  have hd : d = 0 := by
    by_contra hd0
    have hinj : Function.Injective (fun n : ℕ => a + n * d) := fun n m h =>
      Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd0) (Nat.add_left_cancel h)
    have hcard : ∀ S : Set ℕ, S = ↑((Finset.range k).image (fun n => a + n * d)) →
        ENat.card S = (k : ℕ∞) := by
      rintro S rfl
      rw [ENat.card_coe_set_eq]
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj, Finset.card_range]
    refine absurd (hfree _ ?_ ⟨a, d, hcard _ ?_, rfl⟩) ?_
    · rintro x ⟨n, hn, rfl⟩
      simpa [smul_eq_mul] using hall n (Finset.mem_range.mpr (by exact_mod_cast hn))
    · ext x; simp [smul_eq_mul]
    · intro h1
      have h2 : k ≤ 1 := by exact_mod_cast h1
      omega
  have ha : a ∈ A := by simpa using hall 0 (Finset.mem_range.mpr (by omega))
  exact Finset.mem_image.mpr ⟨a, ha, by subst hd; rfl⟩
