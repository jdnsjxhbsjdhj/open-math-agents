import OMAReductions.R_oeis_a084562_R1_H3_R1

/-!
# Proof of `oeis-a084562.R1.H3.R1.H1`

We exhibit three explicit odd primes `5`, `11`, and `23` whose complements `19997`, `19991`,
and `19979` in `20002` are also odd primes, proving `3 ≤ OMA.S_oeis_a084562.numPartitions 20002`.
-/

theorem OMA.solution : OMA.R_oeis_a084562_R1_H3_R1.H1 := by
  rintro n _ _ rfl
  unfold OMA.S_oeis_a084562.numPartitions
  have hsub : ({5, 11, 23} : Finset ℕ) ⊆
      (Finset.range (20002 + 1)).filter
        (fun p => p.Prime ∧ Odd p ∧ (20002 - p).Prime ∧ Odd (20002 - p) ∧ p ≤ 20002 - p) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hp with rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, ⟨2, by norm_num⟩, by norm_num, ⟨9998, by norm_num⟩, by norm_num⟩
    · exact ⟨by norm_num, by norm_num, ⟨5, by norm_num⟩, by norm_num, ⟨9995, by norm_num⟩, by norm_num⟩
    · exact ⟨by norm_num, by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨9989, by norm_num⟩, by norm_num⟩
  calc
    3 = ({5, 11, 23} : Finset ℕ).card := by decide
    _ ≤ _ := Finset.card_le_card hsub
